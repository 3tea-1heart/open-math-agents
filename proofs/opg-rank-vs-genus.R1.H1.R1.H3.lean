import OMAReductions.R_opg_rank_vs_genus_R1_H1_R1
import Mathlib

-- Proof of opg-rank-vs-genus.R1.H1.R1.H3:
-- The closed boundary surface `handlebodyBoundary g` determines the genus `g`.
-- We compute `card (FundamentalGroup (handlebodyBoundary g) base →* Multiplicative (ZMod 2)) = 2 ^ (2 * g)`
-- by exhibiting:
-- (1) 2g explicit piecewise-linear maps into `AddCircle (1 : ℝ)` detecting 2g explicit loops `α_i, β_i`
--     (proving surjectivity onto `(Fin g → ZMod 2) × (Fin g → ZMod 2)`), and
-- (2) a 3-step open cover decomposition using 4 contractible open quadrants
--     (`T_front, T_back, B_front, B_back`) and a general Lebesgue-number Van Kampen lemma
--     (proving injectivity of evaluation on `α_i, β_i`).

namespace OMA.HandlebodyGenus

noncomputable section

open OMA.S_opg_rank_vs_genus
open Set Topology Filter
open scoped unitInterval

abbrev Surf (g : ℕ) := ↥(handlebodyBoundary g)
abbrev G2 := Multiplicative (ZMod 2)
abbrev Circle1 := AddCircle (1 : ℝ)

/-! ### Part 1: Explicit Characterization of `handlebodyBoundary g` -/

private def OnBoundary (g : ℕ) (x : Fin 3 → ℝ) : Prop :=
  x 2 = 0 ∨ x 2 = 1 ∨ x 0 = 0 ∨ x 0 = 3 * (g : ℝ) + 1 ∨ x 1 = 0 ∨ x 1 = 3 ∨
    ∃ i : Fin g, x 0 ∈ Icc (3 * (i.val : ℝ) + 1) (3 * (i.val : ℝ) + 2) ∧ x 1 ∈ Icc (1 : ℝ) 2

private lemma isClosed_handlebody (g : ℕ) : IsClosed (handlebody g) := by
  have heq : handlebody g =
      ({x : Fin 3 → ℝ | x 0 ∈ Icc 0 (3 * (g : ℝ) + 1)} ∩
       {x : Fin 3 → ℝ | x 1 ∈ Icc 0 3} ∩
       {x : Fin 3 → ℝ | x 2 ∈ Icc 0 1}) ∩
      ⋂ i : Fin g, ({x : Fin 3 → ℝ | x 0 ∈ Ioo (3 * (i.val : ℝ) + 1) (3 * (i.val : ℝ) + 2)} ∩
        {x : Fin 3 → ℝ | x 1 ∈ Ioo (1 : ℝ) 2})ᶜ := by
    ext x
    simp only [handlebody, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_compl_iff]
    tauto
  rw [heq]
  refine ((isClosed_Icc.preimage (continuous_apply 0)).inter
    (isClosed_Icc.preimage (continuous_apply 1)) |>.inter
    (isClosed_Icc.preimage (continuous_apply 2))).inter ?_
  refine isClosed_iInter fun i => ?_
  exact ((isOpen_Ioo.preimage (continuous_apply 0)).inter
    (isOpen_Ioo.preimage (continuous_apply 1))).isClosed_compl

private lemma mem_closure_compl_of_tendsto {S : Set (Fin 3 → ℝ)} {x : Fin 3 → ℝ}
    (y : ℕ → Fin 3 → ℝ) (hy_out : ∀ n, y n ∉ S)
    (hlim : Tendsto y atTop (𝓝 x)) : x ∈ closure Sᶜ :=
  mem_closure_of_tendsto hlim (Eventually.of_forall hy_out)

private lemma tendsto_pert {x v : Fin 3 → ℝ} :
    Tendsto (fun n : ℕ => fun j : Fin 3 => x j + (1 / ((n : ℝ) + 2)) * v j) atTop (𝓝 x) := by
  rw [tendsto_pi_nhds]
  intro j
  have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h2 : Tendsto (fun n : ℕ => n + 1) atTop atTop := tendsto_add_atTop_nat 1
    refine (h0.comp h2).congr fun n => ?_
    simp [Nat.cast_add, add_assoc]
    norm_num
  have h2 := (tendsto_const_nhds (x := x j)).add (h1.mul (tendsto_const_nhds (x := v j)))
  simpa using h2

private lemma mem_handlebodyBoundary_iff (g : ℕ) (x : ↥(handlebody g)) :
    x ∈ handlebodyBoundary g ↔ OnBoundary g x.val := by
  have hcl : closure (handlebody g) = handlebody g := (isClosed_handlebody g).closure_eq
  rw [handlebodyBoundary, mem_ofPred_eq, frontier, hcl]
  constructor
  · intro hfront
    by_contra hnb
    have hnot : x.val ∈ interior (handlebody g) := by
      let U : Set (Fin 3 → ℝ) :=
        {y | y 0 ∈ Ioo 0 (3 * (g : ℝ) + 1) ∧ y 1 ∈ Ioo 0 3 ∧ y 2 ∈ Ioo 0 1 ∧
          ∀ i : Fin g, ¬ (y 0 ∈ Icc (3 * (i.val : ℝ) + 1) (3 * (i.val : ℝ) + 2) ∧ y 1 ∈ Icc 1 2)}
      have hU_open : IsOpen U := by
        have h1 : U = ({y : Fin 3 → ℝ | y 0 ∈ Ioo 0 (3 * (g : ℝ) + 1)} ∩
            {y | y 1 ∈ Ioo 0 3} ∩ {y | y 2 ∈ Ioo 0 1}) ∩
            ⋂ i : Fin g, ({y : Fin 3 → ℝ | y 0 ∈ Icc (3 * (i.val : ℝ) + 1) (3 * (i.val : ℝ) + 2)} ∩
              {y | y 1 ∈ Icc (1 : ℝ) 2})ᶜ := by
          ext y; simp [U]; tauto
        rw [h1]
        refine ((isOpen_Ioo.preimage (continuous_apply 0)).inter
          (isOpen_Ioo.preimage (continuous_apply 1)) |>.inter
          (isOpen_Ioo.preimage (continuous_apply 2))).inter ?_
        exact isOpen_iInter_of_finite fun i =>
          ((isClosed_Icc.preimage (continuous_apply 0)).inter
            (isClosed_Icc.preimage (continuous_apply 1))).isOpen_compl
      have hU_sub : U ⊆ handlebody g := by
        intro y hy
        refine ⟨Ioo_subset_Icc_self hy.1, Ioo_subset_Icc_self hy.2.1,
          Ioo_subset_Icc_self hy.2.2.1, fun i hbad =>
          hy.2.2.2 i ⟨Ioo_subset_Icc_self hbad.1, Ioo_subset_Icc_self hbad.2⟩⟩
      have hxU : x.val ∈ U := by
        rcases x.property with ⟨⟨hx0a, hx0b⟩, ⟨hx1a, hx1b⟩, ⟨hx2a, hx2b⟩, hxholes⟩
        unfold OnBoundary at hnb
        push Not at hnb
        rcases hnb with ⟨h20, h21, h00, h0g, h10, h13, hnh⟩
        refine ⟨⟨lt_of_le_of_ne hx0a (Ne.symm h00), lt_of_le_of_ne hx0b h0g⟩,
          ⟨lt_of_le_of_ne hx1a (Ne.symm h10), lt_of_le_of_ne hx1b h13⟩,
          ⟨lt_of_le_of_ne hx2a (Ne.symm h20), lt_of_le_of_ne hx2b h21⟩,
          fun i hi => hnh i hi.1 hi.2⟩
      exact mem_interior.mpr ⟨U, hU_sub, hU_open, hxU⟩
    exact hfront.2 hnot
  · intro hob
    refine ⟨x.property, ?_⟩
    change x.val ∈ (interior (handlebody g))ᶜ
    rw [← closure_compl]
    rcases hob with h | h | h | h | h | h | ⟨i, h0, h1⟩
    · refine mem_closure_compl_of_tendsto (fun n j => x.val j + (1 / ((n : ℝ) + 2)) * (if j = 2 then -1 else 0))
        (fun n hm => ?_) tendsto_pert
      have h2 := hm.2.2.1.1
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      simp [h] at h2; linarith
    · refine mem_closure_compl_of_tendsto (fun n j => x.val j + (1 / ((n : ℝ) + 2)) * (if j = 2 then 1 else 0))
        (fun n hm => ?_) tendsto_pert
      have h2 := hm.2.2.1.2
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      simp [h] at h2; linarith
    · refine mem_closure_compl_of_tendsto (fun n j => x.val j + (1 / ((n : ℝ) + 2)) * (if j = 0 then -1 else 0))
        (fun n hm => ?_) tendsto_pert
      have h0' := hm.1.1
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      simp [h] at h0'; linarith
    · refine mem_closure_compl_of_tendsto (fun n j => x.val j + (1 / ((n : ℝ) + 2)) * (if j = 0 then 1 else 0))
        (fun n hm => ?_) tendsto_pert
      have h0' := hm.1.2
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      simp [h] at h0'; linarith
    · refine mem_closure_compl_of_tendsto (fun n j => x.val j + (1 / ((n : ℝ) + 2)) * (if j = 1 then -1 else 0))
        (fun n hm => ?_) tendsto_pert
      have h1' := hm.2.1.1
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      simp [h] at h1'; linarith
    · refine mem_closure_compl_of_tendsto (fun n j => x.val j + (1 / ((n : ℝ) + 2)) * (if j = 1 then 1 else 0))
        (fun n hm => ?_) tendsto_pert
      have h1' := hm.2.1.2
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      simp [h] at h1'; linarith
    · let c : Fin 3 → ℝ := fun j => match j.val with
        | 0 => 3 * (i.val : ℝ) + 3 / 2
        | 1 => 3 / 2
        | _ => x.val 2
      refine mem_closure_compl_of_tendsto (fun n j => x.val j + (1 / ((n : ℝ) + 2)) * (c j - x.val j))
        (fun n hm => ?_) tendsto_pert
      have hε_pos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      have hε_lt : (1 : ℝ) / ((n : ℝ) + 2) < 1 := by
        rw [div_lt_one (by positivity)]; linarith
      have hx0a := h0.1; have hx0b := h0.2
      have hx1a := h1.1; have hx1b := h1.2
      apply hm.2.2.2 i
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · change 3 * (i.val : ℝ) + 1 < x.val 0 + 1 / ((n : ℝ) + 2) * (3 * (i.val : ℝ) + 3 / 2 - x.val 0); nlinarith
      · change x.val 0 + 1 / ((n : ℝ) + 2) * (3 * (i.val : ℝ) + 3 / 2 - x.val 0) < 3 * (i.val : ℝ) + 2; nlinarith
      · change 1 < x.val 1 + 1 / ((n : ℝ) + 2) * (3 / 2 - x.val 1); nlinarith
      · change x.val 1 + 1 / ((n : ℝ) + 2) * (3 / 2 - x.val 1) < 2; nlinarith

private abbrev v3 (a b c : ℝ) : Fin 3 → ℝ :=
  fun j => match j.val with
  | 0 => a
  | 1 => b
  | _ => c

private lemma v3_0 (a b c : ℝ) : v3 a b c 0 = a := rfl
private lemma v3_1 (a b c : ℝ) : v3 a b c 1 = b := rfl
private lemma v3_2 (a b c : ℝ) : v3 a b c 2 = c := rfl

private lemma mem_handlebody_v3 {g : ℕ} {a b c : ℝ} :
    v3 a b c ∈ handlebody g ↔
      a ∈ Icc 0 (3 * (g : ℝ) + 1) ∧ b ∈ Icc (0 : ℝ) 3 ∧ c ∈ Icc (0 : ℝ) 1 ∧
      ∀ i : Fin g, ¬ (a ∈ Ioo (3 * (i.val : ℝ) + 1) (3 * (i.val : ℝ) + 2) ∧ b ∈ Ioo (1 : ℝ) 2) :=
  Iff.rfl

private lemma onBoundary_v3 {g : ℕ} {a b c : ℝ} :
    OnBoundary g (v3 a b c) ↔
      c = 0 ∨ c = 1 ∨ a = 0 ∨ a = 3 * (g : ℝ) + 1 ∨ b = 0 ∨ b = 3 ∨
      ∃ i : Fin g, a ∈ Icc (3 * (i.val : ℝ) + 1) (3 * (i.val : ℝ) + 2) ∧ b ∈ Icc (1 : ℝ) 2 :=
  Iff.rfl

private def mkSurf {g : ℕ} (a b c : ℝ) (hh : v3 a b c ∈ handlebody g)
    (hb : OnBoundary g (v3 a b c)) : Surf g :=
  ⟨⟨v3 a b c, hh⟩, (mem_handlebodyBoundary_iff g ⟨v3 a b c, hh⟩).mpr hb⟩

private lemma mkSurf_0 {g : ℕ} {a b c : ℝ} {hh hb} : (mkSurf (g := g) a b c hh hb).1.1 0 = a := rfl
private lemma mkSurf_1 {g : ℕ} {a b c : ℝ} {hh hb} : (mkSurf (g := g) a b c hh hb).1.1 1 = b := rfl
private lemma mkSurf_2 {g : ℕ} {a b c : ℝ} {hh hb} : (mkSurf (g := g) a b c hh hb).1.1 2 = c := rfl

private lemma surf_ext {g : ℕ} {x y : Surf g} (h0 : x.1.1 0 = y.1.1 0)
    (h1 : x.1.1 1 = y.1.1 1) (h2 : x.1.1 2 = y.1.1 2) : x = y := by
  apply Subtype.ext; apply Subtype.ext; funext j
  fin_cases j <;> assumption

private lemma surf_continuous_mk {g : ℕ} {X : Type*} [TopologicalSpace X]
    (a b c : X → ℝ) (ha : Continuous a) (hb : Continuous b) (hc : Continuous c)
    (hmem : ∀ x, v3 (a x) (b x) (c x) ∈ handlebody g)
    (hbdy : ∀ x, OnBoundary g (v3 (a x) (b x) (c x))) :
    Continuous (fun x => mkSurf (a x) (b x) (c x) (hmem x) (hbdy x)) := by
  refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
  rw [continuous_pi_iff]
  intro j
  fin_cases j
  · exact ha
  · exact hb
  · exact hc

private lemma coord_continuous {g : ℕ} (j : Fin 3) :
    Continuous (fun x : Surf g => x.1.1 j) :=
  (continuous_apply j).comp (continuous_subtype_val.comp continuous_subtype_val)

private lemma wall_mem_surf {g : ℕ} {x : Surf g} (hz0 : x.1.1 2 ≠ 0) (hz1 : x.1.1 2 ≠ 1)
    {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    let y : Fin 3 → ℝ := v3 (x.1.1 0) (x.1.1 1) z
    y ∈ handlebody g ∧ OnBoundary g y := by
  have hx := x.1.2
  have hob := (mem_handlebodyBoundary_iff g x.1).mp x.2
  dsimp only
  rw [mem_handlebody_v3, onBoundary_v3]
  refine ⟨⟨hx.1, hx.2.1, hz, fun i h => hx.2.2.2 i h⟩, ?_⟩
  rcases hob with h | h | h | h | h | h | ⟨i, h0, h1⟩
  · exact (hz0 h).elim
  · exact (hz1 h).elim
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, h0, h1⟩)))))

private lemma top_mem_surf {g : ℕ} {a b : ℝ} (ha : a ∈ Icc 0 (3 * (g : ℝ) + 1))
    (hb : b ∈ Icc (0 : ℝ) 3)
    (hh : ∀ i : Fin g, ¬ (a ∈ Ioo (3 * (i.val : ℝ) + 1) (3 * (i.val : ℝ) + 2) ∧ b ∈ Ioo (1 : ℝ) 2)) :
    v3 a b 1 ∈ handlebody g ∧ OnBoundary g (v3 a b 1) :=
  ⟨mem_handlebody_v3.mpr ⟨ha, hb, ⟨by norm_num, le_rfl⟩, hh⟩, onBoundary_v3.mpr (Or.inr (Or.inl rfl))⟩

private lemma bot_mem_surf {g : ℕ} {a b : ℝ} (ha : a ∈ Icc 0 (3 * (g : ℝ) + 1))
    (hb : b ∈ Icc (0 : ℝ) 3)
    (hh : ∀ i : Fin g, ¬ (a ∈ Ioo (3 * (i.val : ℝ) + 1) (3 * (i.val : ℝ) + 2) ∧ b ∈ Ioo (1 : ℝ) 2)) :
    v3 a b 0 ∈ handlebody g ∧ OnBoundary g (v3 a b 0) :=
  ⟨mem_handlebody_v3.mpr ⟨ha, hb, ⟨le_rfl, by norm_num⟩, hh⟩, onBoundary_v3.mpr (Or.inl rfl)⟩

private def segPath {g : ℕ} {x y : Surf g}
    (hmem : ∀ t : I, v3 ((1 - (t : ℝ)) * x.1.1 0 + (t : ℝ) * y.1.1 0)
      ((1 - (t : ℝ)) * x.1.1 1 + (t : ℝ) * y.1.1 1)
      ((1 - (t : ℝ)) * x.1.1 2 + (t : ℝ) * y.1.1 2) ∈ handlebody g)
    (hbdy : ∀ t : I, OnBoundary g (v3 ((1 - (t : ℝ)) * x.1.1 0 + (t : ℝ) * y.1.1 0)
      ((1 - (t : ℝ)) * x.1.1 1 + (t : ℝ) * y.1.1 1)
      ((1 - (t : ℝ)) * x.1.1 2 + (t : ℝ) * y.1.1 2))) :
    Path x y where
  toFun t := mkSurf _ _ _ (hmem t) (hbdy t)
  continuous_toFun := surf_continuous_mk _ _ _
    (by fun_prop) (by fun_prop) (by fun_prop) hmem hbdy
  source' := surf_ext (by simp [mkSurf_0]) (by simp [mkSurf_1]) (by simp [mkSurf_2])
  target' := surf_ext (by simp [mkSurf_0]) (by simp [mkSurf_1]) (by simp [mkSurf_2])

private def basePt (g : ℕ) : Surf g :=
  mkSurf 0 0 (1 / 2)
    (mem_handlebody_v3.mpr ⟨⟨le_rfl, by positivity⟩, ⟨le_rfl, by norm_num⟩, ⟨by norm_num, by norm_num⟩, fun i h => by
      have := h.1.1
      have : (0 : ℝ) ≤ (i.val : ℝ) := Nat.cast_nonneg _
      linarith⟩)
    (onBoundary_v3.mpr (Or.inr (Or.inr (Or.inl rfl))))

private def topBase (g : ℕ) : Surf g :=
  mkSurf 0 0 1
    (mem_handlebody_v3.mpr ⟨⟨le_rfl, by positivity⟩, ⟨le_rfl, by norm_num⟩, ⟨by norm_num, le_rfl⟩, fun i h => by
      have := h.1.1
      have : (0 : ℝ) ≤ (i.val : ℝ) := Nat.cast_nonneg _
      linarith⟩)
    (onBoundary_v3.mpr (Or.inr (Or.inl rfl)))

private def botBase (g : ℕ) : Surf g :=
  mkSurf 0 0 0
    (mem_handlebody_v3.mpr ⟨⟨le_rfl, by positivity⟩, ⟨le_rfl, by norm_num⟩, ⟨le_rfl, by norm_num⟩, fun i h => by
      have := h.1.1
      have : (0 : ℝ) ≤ (i.val : ℝ) := Nat.cast_nonneg _
      linarith⟩)
    (onBoundary_v3.mpr (Or.inl rfl))

private lemma forall_trans {X : Type*} [TopologicalSpace X] {x y z : X} {P : X → Prop}
    {p : Path x y} {q : Path y z} (hp : ∀ t, P (p t)) (hq : ∀ t, P (q t)) :
    ∀ t, P ((p.trans q) t) := fun t => by
  rw [Path.trans_apply]; split_ifs <;> [exact hp _; exact hq _]

private lemma forall_symm {X : Type*} [TopologicalSpace X] {x y : X} {P : X → Prop}
    {p : Path x y} (hp : ∀ t, P (p t)) :
    ∀ t, P (p.symm t) := fun _ => hp _

/-! ### Part 2: General Path Subdivision & 2-Open-Set Van Kampen Criterion -/

section OpenCover

variable {X : Type*} [TopologicalSpace X] {G : Type*} [CommGroup G]

private def subPath {x y : X} (γ : Path x y) {a b : I} (_hab : a ≤ b) : Path (γ a) (γ b) :=
  let hmem : ∀ t : I, (1 - (t : ℝ)) * (a : ℝ) + (t : ℝ) * (b : ℝ) ∈ I := fun t => by
    have ha0 := a.2.1; have ha1 := a.2.2; have hb0 := b.2.1; have hb1 := b.2.2
    have ht0 := t.2.1; have ht1 := t.2.2
    exact ⟨by nlinarith, by nlinarith⟩
  { toFun := fun t => γ ⟨(1 - (t : ℝ)) * (a : ℝ) + (t : ℝ) * (b : ℝ), hmem t⟩
    continuous_toFun := γ.continuous.comp (Continuous.subtype_mk
      (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
        (continuous_subtype_val.mul continuous_const)) hmem)
    source' := by congr 1; ext; simp
    target' := by congr 1; ext; simp }

private lemma subPath_trans {x y : X} (γ : Path x y) {a b c : I} (hab : a ≤ b) (hbc : b ≤ c) :
    Path.Homotopic ((subPath γ hab).trans (subPath γ hbc)) (subPath γ (hab.trans hbc)) := by
  let α : I → I := fun t =>
    if h : (t : ℝ) ≤ 1 / 2 then
      ⟨(1 - 2 * (t : ℝ)) * (a : ℝ) + (2 * (t : ℝ)) * (b : ℝ), by
        have ha0 := a.2.1; have ha1 := a.2.2; have hb0 := b.2.1; have hb1 := b.2.2
        have ht0 := t.2.1; constructor <;> nlinarith⟩
    else
      ⟨(2 - 2 * (t : ℝ)) * (b : ℝ) + (2 * (t : ℝ) - 1) * (c : ℝ), by
        have hb0 := b.2.1; have hb1 := b.2.2; have hc0 := c.2.1; have hc1 := c.2.2
        have ht1 := t.2.2; push Not at h; constructor <;> nlinarith⟩
  let β : I → I := fun t =>
    ⟨(1 - (t : ℝ)) * (a : ℝ) + (t : ℝ) * (c : ℝ), by
      have ha0 := a.2.1; have ha1 := a.2.2; have hc0 := c.2.1; have hc1 := c.2.2
      have ht0 := t.2.1; have ht1 := t.2.2; constructor <;> nlinarith⟩
  have hα_val : (fun t : I => (α t : ℝ)) = fun t : I =>
      if (t : ℝ) ≤ 1 / 2 then (1 - 2 * (t : ℝ)) * (a : ℝ) + (2 * (t : ℝ)) * (b : ℝ)
      else (2 - 2 * (t : ℝ)) * (b : ℝ) + (2 * (t : ℝ) - 1) * (c : ℝ) := by
    funext t; dsimp only [α]; split_ifs <;> rfl
  have hα_cont : Continuous α := by
    refine Continuous.subtype_mk ?_ _
    change Continuous (fun t : I => (α t : ℝ))
    rw [hα_val]
    refine Continuous.if_le
      (((continuous_const.sub (continuous_const.mul continuous_subtype_val)).mul continuous_const).add
        ((continuous_const.mul continuous_subtype_val).mul continuous_const))
      (((continuous_const.sub (continuous_const.mul continuous_subtype_val)).mul continuous_const).add
        (((continuous_const.mul continuous_subtype_val).sub continuous_const).mul continuous_const))
      continuous_subtype_val continuous_const ?_
    intro t ht; simp [ht]; ring
  have hβ_cont : Continuous β := Continuous.subtype_mk
    (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
      (continuous_subtype_val.mul continuous_const)) _
  have hα_eq : ∀ t, ((subPath γ hab).trans (subPath γ hbc)) t = γ (α t) := by
    intro t
    rw [Path.trans_apply]
    dsimp only [subPath, α]
    split_ifs with h
    · exact congrArg γ (Subtype.ext (by dsimp only))
    · exact congrArg γ (Subtype.ext (by dsimp only; ring))
  have hβ_eq : ∀ t, subPath γ (hab.trans hbc) t = γ (β t) := fun _ => rfl
  have hHmem : ∀ p : I × I, (1 - (p.1 : ℝ)) * (α p.2 : ℝ) + (p.1 : ℝ) * (β p.2 : ℝ) ∈ I := fun p => by
    have h1 := (α p.2).2.1; have h2 := (α p.2).2.2
    have h3 := (β p.2).2.1; have h4 := (β p.2).2.2
    have hp0 := p.1.2.1; have hp1 := p.1.2.2
    exact ⟨by nlinarith, by nlinarith⟩
  refine ⟨{
    toFun := fun p => γ ⟨(1 - (p.1 : ℝ)) * (α p.2 : ℝ) + (p.1 : ℝ) * (β p.2 : ℝ), hHmem p⟩
    continuous_toFun := γ.continuous.comp (Continuous.subtype_mk
      (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
          (continuous_subtype_val.comp (hα_cont.comp continuous_snd))).add
        ((continuous_subtype_val.comp continuous_fst).mul
          (continuous_subtype_val.comp (hβ_cont.comp continuous_snd)))) hHmem)
    map_zero_left := fun t => by
      change γ _ = ((subPath γ hab).trans (subPath γ hbc)) t
      rw [hα_eq]; exact congrArg γ (Subtype.ext (by simp))
    map_one_left := fun t => by
      change γ _ = subPath γ (hab.trans hbc) t
      rw [hβ_eq]; exact congrArg γ (Subtype.ext (by simp))
    prop' := fun s t ht => by
      rcases ht with rfl | rfl
      · have hα0 : (α 0 : ℝ) = (a : ℝ) := by simp [α]
        have hβ0 : (β 0 : ℝ) = (a : ℝ) := by simp [β]
        change γ _ = ((subPath γ hab).trans (subPath γ hbc)) 0
        rw [hα_eq]; exact congrArg γ (Subtype.ext (by simp [hα0, hβ0]; ring))
      · have hα1 : (α 1 : ℝ) = (c : ℝ) := by simp [α]; norm_num
        have hβ1 : (β 1 : ℝ) = (c : ℝ) := by simp [β]
        change γ _ = ((subPath γ hab).trans (subPath γ hbc)) 1
        rw [hα_eq]; exact congrArg γ (Subtype.ext (by simp [hα1, hβ1]; ring))
  }⟩

private lemma eq_of_loop_in_set {x₀ x y : X} {U : Set X} (φ : FundamentalGroup X x₀ →* G)
    (hU : ∀ (p : Path x₀ x₀), (∀ t, p t ∈ U) → φ ⟦p⟧ = 1)
    (ux : Path x₀ x) (uy : Path x₀ y) (hux : ∀ t, ux t ∈ U) (huy : ∀ t, uy t ∈ U)
    (seg : Path x y) (hseg : ∀ t, seg t ∈ U) :
    φ ⟦(ux.trans seg).trans uy.symm⟧ = 1 :=
  hU _ (forall_trans (forall_trans hux hseg) (forall_symm huy))

private lemma hom_trans_mul {x₀ : X} (φ : FundamentalGroup X x₀ →* G) (p q : Path x₀ x₀) :
    φ ⟦p.trans q⟧ = φ ⟦p⟧ * φ ⟦q⟧ := by
  let a : FundamentalGroup X x₀ := Path.Homotopic.Quotient.mk p
  let b : FundamentalGroup X x₀ := Path.Homotopic.Quotient.mk q
  have h : (Path.Homotopic.Quotient.mk (p.trans q) : FundamentalGroup X x₀) = b * a :=
    Path.Homotopic.Quotient.mk_trans p q
  change φ (Path.Homotopic.Quotient.mk (p.trans q) : FundamentalGroup X x₀) = φ a * φ b
  rw [h, map_mul, mul_comm]

private lemma hom_symm_inv {x₀ : X} (φ : FundamentalGroup X x₀ →* G) (p : Path x₀ x₀) :
    φ ⟦p.symm⟧ = (φ ⟦p⟧)⁻¹ := by
  let a : FundamentalGroup X x₀ := Path.Homotopic.Quotient.mk p
  have h : (Path.Homotopic.Quotient.mk p.symm : FundamentalGroup X x₀) = a⁻¹ :=
    Path.Homotopic.Quotient.mk_symm p
  change φ (Path.Homotopic.Quotient.mk p.symm : FundamentalGroup X x₀) = (φ a)⁻¹
  rw [h, map_inv]

private lemma hom_refl {x₀ : X} (φ : FundamentalGroup X x₀ →* G) :
    φ ⟦Path.refl x₀⟧ = 1 := by
  change φ (Path.Homotopic.Quotient.mk (Path.refl x₀)) = 1
  rw [Path.Homotopic.Quotient.mk_refl]
  exact map_one φ

private def conjHom {x₀ x₁ : X} (φ : FundamentalGroup X x₀ →* G) (p : Path x₀ x₁) :
    FundamentalGroup X x₁ →* G where
  toFun δ := φ ((Path.Homotopic.Quotient.mk p).trans (δ.trans (Path.Homotopic.Quotient.mk p.symm)))
  map_one' := by
    change φ ((Path.Homotopic.Quotient.mk p).trans ((Path.Homotopic.Quotient.refl x₁).trans
      (Path.Homotopic.Quotient.mk p.symm))) = 1
    rw [Path.Homotopic.Quotient.refl_trans, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.trans_symm]
    exact map_one φ
  map_mul' a b := by
    change φ ((Path.Homotopic.Quotient.mk p).trans ((b.trans a).trans (Path.Homotopic.Quotient.mk p.symm))) =
      φ ((Path.Homotopic.Quotient.mk p).trans (a.trans (Path.Homotopic.Quotient.mk p.symm))) *
      φ ((Path.Homotopic.Quotient.mk p).trans (b.trans (Path.Homotopic.Quotient.mk p.symm)))
    rw [← map_mul]
    congr 1
    change _ = ((Path.Homotopic.Quotient.mk p).trans (b.trans (Path.Homotopic.Quotient.mk p.symm))).trans
      ((Path.Homotopic.Quotient.mk p).trans (a.trans (Path.Homotopic.Quotient.mk p.symm)))
    simp only [Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_assoc]
    rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk p).symm (Path.Homotopic.Quotient.mk p),
      Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]

private lemma conjHom_apply {x₀ x₁ : X} (φ : FundamentalGroup X x₀ →* G) (p : Path x₀ x₁)
    (δ : Path x₁ x₁) :
    conjHom φ p ⟦δ⟧ = φ ⟦(p.trans δ).trans p.symm⟧ := by
  change φ ((Path.Homotopic.Quotient.mk p).trans ((Path.Homotopic.Quotient.mk δ).trans
    (Path.Homotopic.Quotient.mk p.symm))) = φ (Path.Homotopic.Quotient.mk ((p.trans δ).trans p.symm))
  congr 1
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc]

private lemma hom_telescope_pair {x₀ x y z : X} (φ : FundamentalGroup X x₀ →* G)
    (rx : Path x₀ x) (ry : Path x₀ y) (rz : Path x₀ z)
    (s₁ : Path x y) (s₂ : Path y z) :
    φ ⟦(rx.trans (s₁.trans s₂)).trans rz.symm⟧ =
      φ ⟦(rx.trans s₁).trans ry.symm⟧ * φ ⟦(ry.trans s₂).trans rz.symm⟧ := by
  rw [← hom_trans_mul]
  congr 1
  change Path.Homotopic.Quotient.mk _ = Path.Homotopic.Quotient.mk _
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_assoc]
  rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk ry).symm,
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]

private lemma hom_reanchor_left {x₀ x y : X} (φ : FundamentalGroup X x₀ →* G)
    (r₁ r₂ : Path x₀ x) (ry : Path x₀ y) (seg : Path x y) :
    φ ⟦(r₁.trans seg).trans ry.symm⟧ = φ ⟦r₁.trans r₂.symm⟧ * φ ⟦(r₂.trans seg).trans ry.symm⟧ := by
  have h := hom_telescope_pair φ r₁ r₂ ry (Path.refl x) seg
  have h1 : (⟦(r₁.trans ((Path.refl x).trans seg)).trans ry.symm⟧ : FundamentalGroup X x₀) =
      ⟦(r₁.trans seg).trans ry.symm⟧ := by
    change Path.Homotopic.Quotient.mk _ = Path.Homotopic.Quotient.mk _
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_refl,
      Path.Homotopic.Quotient.refl_trans]
  have h2 : (⟦(r₁.trans (Path.refl x)).trans r₂.symm⟧ : FundamentalGroup X x₀) =
      ⟦r₁.trans r₂.symm⟧ := by
    change Path.Homotopic.Quotient.mk _ = Path.Homotopic.Quotient.mk _
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_refl,
      Path.Homotopic.Quotient.trans_refl]
  rw [h1, h2] at h
  exact h

private lemma hom_reanchor_right {x₀ x y : X} (φ : FundamentalGroup X x₀ →* G)
    (rx : Path x₀ x) (r₁ r₂ : Path x₀ y) (seg : Path x y) :
    φ ⟦(rx.trans seg).trans r₁.symm⟧ = φ ⟦(rx.trans seg).trans r₂.symm⟧ * φ ⟦r₂.trans r₁.symm⟧ := by
  have h := hom_telescope_pair φ rx r₂ r₁ seg (Path.refl y)
  have h1 : (⟦(rx.trans (seg.trans (Path.refl y))).trans r₁.symm⟧ : FundamentalGroup X x₀) =
      ⟦(rx.trans seg).trans r₁.symm⟧ := by
    change Path.Homotopic.Quotient.mk _ = Path.Homotopic.Quotient.mk _
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_refl,
      Path.Homotopic.Quotient.trans_refl]
  have h2 : (⟦(r₂.trans (Path.refl y)).trans r₁.symm⟧ : FundamentalGroup X x₀) =
      ⟦r₂.trans r₁.symm⟧ := by
    change Path.Homotopic.Quotient.mk _ = Path.Homotopic.Quotient.mk _
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_refl,
      Path.Homotopic.Quotient.trans_refl]
  rw [h1, h2] at h
  exact h

private lemma hom_conj_eq {x₀ x₁ : X} (φ : FundamentalGroup X x₀ →* G)
    (r₁ r₂ : Path x₀ x₁) (γ : Path x₁ x₁) :
    φ ⟦(r₁.trans γ).trans r₁.symm⟧ = φ ⟦(r₂.trans γ).trans r₂.symm⟧ := by
  rw [hom_reanchor_left φ r₁ r₂ r₁ γ, hom_reanchor_right φ r₂ r₁ r₂ γ]
  rw [← mul_assoc, mul_comm (φ ⟦r₁.trans r₂.symm⟧), mul_assoc]
  have hinv : φ ⟦r₁.trans r₂.symm⟧ * φ ⟦r₂.trans r₁.symm⟧ = 1 := by
    rw [← hom_trans_mul]
    have hq : (⟦(r₁.trans r₂.symm).trans (r₂.trans r₁.symm)⟧ : FundamentalGroup X x₀) =
        ⟦Path.refl x₀⟧ := by
      change Path.Homotopic.Quotient.mk _ = Path.Homotopic.Quotient.mk _
      simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
        Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.trans_assoc]
      rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk r₂).symm,
        Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans,
        Path.Homotopic.Quotient.trans_symm]
    rw [hq, hom_refl]
  rw [hinv, mul_one]

private lemma hom_free_homotopy_eq {x₀ x₁ : X} (φ : FundamentalGroup X x₀ →* G)
    (r : Path x₀ x₁) (γ₀ : Path x₀ x₀) (γ₁ : Path x₁ x₁)
    (H : ContinuousMap.Homotopy γ₀.toContinuousMap γ₁.toContinuousMap)
    (hH0 : ∀ s : I, H (s, 0) = r s) (hH1 : ∀ s : I, H (s, 1) = r s) :
    φ ⟦γ₀⟧ = φ ⟦(r.trans γ₁).trans r.symm⟧ := by
  let pI : Path (0 : I) 1 := ⟨ContinuousMap.id I, rfl, rfl⟩
  have hsq := Path.Homotopic.map_trans_evalAt H pI
  have hsq' : Path.Homotopic (((pI.map γ₀.continuous).trans (H.evalAt 1)).cast γ₀.source.symm γ₁.target.symm)
      (((H.evalAt 0).trans (pI.map γ₁.continuous)).cast γ₀.source.symm γ₁.target.symm) :=
    hsq.pathCast γ₀.source.symm γ₁.target.symm
  have h0 : ((pI.map γ₀.continuous).trans (H.evalAt 1)).cast γ₀.source.symm γ₁.target.symm = γ₀.trans r := by
    ext t; simp only [Path.cast_coe, Path.trans_apply]; split_ifs
    · rfl
    · exact hH1 _
  have h1 : ((H.evalAt 0).trans (pI.map γ₁.continuous)).cast γ₀.source.symm γ₁.target.symm = r.trans γ₁ := by
    ext t; simp only [Path.cast_coe, Path.trans_apply]; split_ifs
    · exact hH0 _
    · rfl
  rw [h0, h1] at hsq'
  have hq : (Path.Homotopic.Quotient.mk γ₀).trans (Path.Homotopic.Quotient.mk r) =
      (Path.Homotopic.Quotient.mk r).trans (Path.Homotopic.Quotient.mk γ₁) := by
    simpa only [Path.Homotopic.Quotient.mk_trans] using Path.Homotopic.Quotient.eq.mpr hsq'
  congr 1
  change Path.Homotopic.Quotient.mk γ₀ = Path.Homotopic.Quotient.mk ((r.trans γ₁).trans r.symm)
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm]
  rw [← Path.Homotopic.Quotient.trans_refl (Path.Homotopic.Quotient.mk γ₀),
    ← Path.Homotopic.Quotient.trans_symm (Path.Homotopic.Quotient.mk r),
    ← Path.Homotopic.Quotient.trans_assoc, hq, Path.Homotopic.Quotient.trans_assoc]

/-- General 2-open-set Van Kampen vanishing criterion for Abelian targets:
if `U, V` are open path-connected subsets covering `W` (or `X`), `U ∩ V = ⋃ k, C k` with each
`C k` path-connected around `p k`, and `φ` vanishes on all loops in `U`, all loops in `V`, and
all transition loops `u_k * v_k⁻¹`, then `φ` vanishes on every loop in `U ∪ V`. -/
private lemma van_kampen_two_open {m : ℕ} {x₀ : X}
    (U V : Set X) (hU_open : IsOpen U) (hV_open : IsOpen V)
    (hxU : x₀ ∈ U) (hxV : x₀ ∈ V)
    (hU_conn : IsPathConnected U) (hV_conn : IsPathConnected V)
    (C : Fin m → Set X) (hC_sub : ∀ k, C k ⊆ U ∩ V)
    (hC_cov : U ∩ V ⊆ ⋃ k, C k)
    (hC_conn : ∀ k, IsPathConnected (C k))
    (p : Fin m → X) (hp : ∀ k, p k ∈ C k)
    (φ : FundamentalGroup X x₀ →* G)
    (hφU : ∀ γ : Path x₀ x₀, (∀ t, γ t ∈ U) → φ ⟦γ⟧ = 1)
    (hφV : ∀ γ : Path x₀ x₀, (∀ t, γ t ∈ V) → φ ⟦γ⟧ = 1)
    (hφC : ∀ k : Fin m, ∃ (uk vk : Path x₀ (p k)),
      (∀ t, uk t ∈ U) ∧ (∀ t, vk t ∈ V) ∧ φ ⟦uk.trans vk.symm⟧ = 1)
    (γ : Path x₀ x₀) (hγ : ∀ t, γ t ∈ U ∪ V) :
    φ ⟦γ⟧ = 1 := by
  classical
  have exU : ∀ x ∈ U, ∃ q : Path x₀ x, ∀ t, q t ∈ U := fun x hx => by
    obtain ⟨q, hq⟩ := hU_conn.joinedIn x₀ hxU x hx
    exact ⟨q, hq⟩
  have exV : ∀ x ∈ V, ∃ q : Path x₀ x, ∀ t, q t ∈ V := fun x hx => by
    obtain ⟨q, hq⟩ := hV_conn.joinedIn x₀ hxV x hx
    exact ⟨q, hq⟩
  have hUV_eq : ∀ {x : X} (ux vx : Path x₀ x), (∀ t, ux t ∈ U) → (∀ t, vx t ∈ V) →
      φ ⟦ux.trans vx.symm⟧ = 1 := by
    intro x ux vx hux hvx
    have hxUV : x ∈ U ∩ V := ⟨ux.target ▸ hux 1, vx.target ▸ hvx 1⟩
    obtain ⟨k, hxk⟩ := mem_iUnion.mp (hC_cov hxUV)
    obtain ⟨uk, vk, huk, hvk, hφk⟩ := hφC k
    obtain ⟨w, hw⟩ := (hC_conn k).joinedIn (p k) (hp k) x hxk
    have hwU : ∀ t, w t ∈ U := fun t => (hC_sub k (hw t)).1
    have hwV : ∀ t, w t ∈ V := fun t => (hC_sub k (hw t)).2
    have hUloop : φ ⟦ux.trans (uk.trans w).symm⟧ = 1 :=
      hφU _ (forall_trans hux (forall_symm (forall_trans huk hwU)))
    have hVloop : φ ⟦(vk.trans w).trans vx.symm⟧ = 1 :=
      hφV _ (forall_trans (forall_trans hvk hwV) (forall_symm hvx))
    have h1 := hom_reanchor_left φ ux (uk.trans w) vx (Path.refl x)
    have hr1 : (⟦(ux.trans (Path.refl x)).trans vx.symm⟧ : FundamentalGroup X x₀) = ⟦ux.trans vx.symm⟧ := by
      change Path.Homotopic.Quotient.mk _ = Path.Homotopic.Quotient.mk _
      simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_refl,
        Path.Homotopic.Quotient.trans_refl]
    have hr2 : (⟦((uk.trans w).trans (Path.refl x)).trans vx.symm⟧ : FundamentalGroup X x₀) =
        ⟦(uk.trans w).trans vx.symm⟧ := by
      change Path.Homotopic.Quotient.mk _ = Path.Homotopic.Quotient.mk _
      simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_refl,
        Path.Homotopic.Quotient.trans_refl]
    rw [hr1, hr2, hUloop, one_mul] at h1
    rw [h1]
    have hmid : φ ⟦(uk.trans w).trans (vk.trans w).symm⟧ = φ ⟦uk.trans vk.symm⟧ := by
      congr 1
      change Path.Homotopic.Quotient.mk _ = Path.Homotopic.Quotient.mk _
      rw [Path.trans_symm]
      simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
        Path.Homotopic.Quotient.trans_assoc]
      rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk w),
        Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]
    have h3 := hom_reanchor_right φ uk vx (vk.trans w) w
    rw [hmid, hφk, one_mul] at h3
    rw [h3, hVloop]
  have hcov_I : (univ : Set I) ⊆ ⋃ b : Bool, γ ⁻¹' (if b then U else V) := by
    intro t _
    rcases hγ t with htU | htV
    · exact mem_iUnion.mpr ⟨true, htU⟩
    · exact mem_iUnion.mpr ⟨false, htV⟩
  have hopen_I : ∀ b : Bool, IsOpen (γ ⁻¹' (if b then U else V)) := fun b => by
    cases b
    · exact hV_open.preimage γ.continuous
    · exact hU_open.preimage γ.continuous
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_univ hopen_I hcov_I
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / δ)
  have hNpos : 0 < N := by
    by_contra h0
    have : N = 0 := by omega
    subst this
    have : (0 : ℝ) < 2 / δ := by positivity
    simp at hN; linarith
  have hstep_lt : (1 : ℝ) / (N : ℝ) < δ := by
    have hN' : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
    rw [div_lt_iff₀ hN']
    have h1 : 2 < (N : ℝ) * δ := (div_lt_iff₀ hδ).mp hN
    linarith
  let pt : ∀ j : ℕ, j ≤ N → I := fun j hj =>
    ⟨(j : ℝ) / (N : ℝ), by
      have hN' : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
      exact ⟨by positivity, (div_le_one hN').mpr (by exact_mod_cast hj)⟩⟩
  have hpt_mono : ∀ {j k : ℕ} (hj : j ≤ N) (hk : k ≤ N), j ≤ k → pt j hj ≤ pt k hk := by
    intro j k hj hk hjk
    change (j : ℝ) / (N : ℝ) ≤ (k : ℝ) / (N : ℝ)
    exact div_le_div_of_nonneg_right (by exact_mod_cast hjk) (by positivity)
  have hseg : ∀ (j : ℕ) (hj : j + 1 ≤ N),
      (∀ t : I, subPath γ (hpt_mono (by omega : j ≤ N) hj (by omega)) t ∈ U) ∨
      (∀ t : I, subPath γ (hpt_mono (by omega : j ≤ N) hj (by omega)) t ∈ V) := by
    intro j hj
    obtain ⟨b, hb⟩ := hleb (pt j (by omega)) (mem_univ _)
    have hsub : ∀ t : I,
        (⟨(1 - (t : ℝ)) * (pt j (by omega) : ℝ) + (t : ℝ) * (pt (j + 1) hj : ℝ), by
          have ha0 := (pt j (by omega)).2.1; have ha1 := (pt j (by omega)).2.2
          have hb0 := (pt (j + 1) hj).2.1; have hb1 := (pt (j + 1) hj).2.2
          have ht0 := t.2.1; have ht1 := t.2.2; constructor <;> nlinarith⟩ : I) ∈
        Metric.ball (pt j (by omega)) δ := by
      intro t
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
      have hdiff : ((1 - (t : ℝ)) * ((j : ℝ) / (N : ℝ)) + (t : ℝ) * (((j + 1 : ℕ) : ℝ) / (N : ℝ))) -
          ((j : ℝ) / (N : ℝ)) = (t : ℝ) * (1 / (N : ℝ)) := by
        have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne'
        push_cast; field_simp; ring
      change |_| < δ
      rw [hdiff, abs_of_nonneg (by have := t.2.1; positivity)]
      calc (t : ℝ) * (1 / (N : ℝ)) ≤ 1 * (1 / (N : ℝ)) :=
            mul_le_mul_of_nonneg_right t.2.2 (by positivity)
        _ = 1 / (N : ℝ) := one_mul _
        _ < δ := hstep_lt
    cases b
    · right; intro t; exact hb (hsub t)
    · left; intro t; exact hb (hsub t)
  let r : ∀ (j : ℕ) (hj : j ≤ N), Path x₀ (γ (pt j hj)) := fun j hj =>
    if hU : γ (pt j hj) ∈ U then (exU _ hU).choose
    else (exV _ ((hγ (pt j hj)).resolve_left hU)).choose
  have hr_mem : ∀ (j : ℕ) (hj : j ≤ N),
      (∀ t, r j hj t ∈ U) ∨ (∀ t, r j hj t ∈ V) := by
    intro j hj
    dsimp only [r]
    split_ifs with hU
    · exact Or.inl (exU _ hU).choose_spec
    · exact Or.inr (exV _ ((hγ (pt j hj)).resolve_left hU)).choose_spec
  have hstep_one : ∀ (j : ℕ) (hj : j + 1 ≤ N),
      φ ⟦((r j (by omega)).trans (subPath γ (hpt_mono (by omega : j ≤ N) hj (by omega)))).trans
        (r (j + 1) hj).symm⟧ = 1 := by
    intro j hj
    let seg := subPath γ (hpt_mono (by omega : j ≤ N) hj (by omega))
    rcases hseg j hj with hsegU | hsegV
    · have haU : γ (pt j (by omega)) ∈ U := seg.source ▸ hsegU 0
      have hbU : γ (pt (j + 1) hj) ∈ U := seg.target ▸ hsegU 1
      obtain ⟨ua, hua⟩ := exU _ haU
      obtain ⟨ub, hub⟩ := exU _ hbU
      rw [hom_reanchor_left φ (r j (by omega)) ua (r (j + 1) hj) seg,
        hom_reanchor_right φ ua (r (j + 1) hj) ub seg]
      have h1 : φ ⟦(r j (by omega)).trans ua.symm⟧ = 1 := by
        rcases hr_mem j (by omega) with hrU | hrV
        · exact hφU _ (forall_trans hrU (forall_symm hua))
        · have hinv := hUV_eq ua (r j (by omega)) hua hrV
          have hsym : (r j (by omega)).trans ua.symm = (ua.trans (r j (by omega)).symm).symm := by
            rw [Path.trans_symm, Path.symm_symm]
          rw [hsym, hom_symm_inv, hinv, inv_one]
      have h2 : φ ⟦(ua.trans seg).trans ub.symm⟧ = 1 :=
        eq_of_loop_in_set φ hφU ua ub hua hub seg hsegU
      have h3 : φ ⟦ub.trans (r (j + 1) hj).symm⟧ = 1 := by
        rcases hr_mem (j + 1) hj with hrU | hrV
        · exact hφU _ (forall_trans hub (forall_symm hrU))
        · exact hUV_eq ub (r (j + 1) hj) hub hrV
      rw [h1, h2, h3, one_mul, one_mul]
    · have haV : γ (pt j (by omega)) ∈ V := seg.source ▸ hsegV 0
      have hbV : γ (pt (j + 1) hj) ∈ V := seg.target ▸ hsegV 1
      obtain ⟨va, hva⟩ := exV _ haV
      obtain ⟨vb, hvb⟩ := exV _ hbV
      rw [hom_reanchor_left φ (r j (by omega)) va (r (j + 1) hj) seg,
        hom_reanchor_right φ va (r (j + 1) hj) vb seg]
      have h1 : φ ⟦(r j (by omega)).trans va.symm⟧ = 1 := by
        rcases hr_mem j (by omega) with hrU | hrV
        · exact hUV_eq (r j (by omega)) va hrU hva
        · exact hφV _ (forall_trans hrV (forall_symm hva))
      have h2 : φ ⟦(va.trans seg).trans vb.symm⟧ = 1 :=
        eq_of_loop_in_set φ hφV va vb hva hvb seg hsegV
      have h3 : φ ⟦vb.trans (r (j + 1) hj).symm⟧ = 1 := by
        rcases hr_mem (j + 1) hj with hrU | hrV
        · have hinv := hUV_eq (r (j + 1) hj) vb hrU hvb
          have hsym : vb.trans (r (j + 1) hj).symm = ((r (j + 1) hj).trans vb.symm).symm := by
            rw [Path.trans_symm, Path.symm_symm]
          rw [hsym, hom_symm_inv, hinv, inv_one]
        · exact hφV _ (forall_trans hvb (forall_symm hrV))
      rw [h1, h2, h3, one_mul, one_mul]
  have hind : ∀ (k : ℕ) (hk : k ≤ N),
      φ ⟦((r 0 (Nat.zero_le N)).trans (subPath γ (hpt_mono (Nat.zero_le N) hk (Nat.zero_le k)))).trans
        (r k hk).symm⟧ = 1 := by
    intro k
    induction k with
    | zero =>
      intro hk
      have heq : subPath γ (hpt_mono (Nat.zero_le N) hk le_rfl) =
          Path.refl (γ (pt 0 (Nat.zero_le N))) := by
        apply Path.ext; funext t
        exact congrArg γ (Subtype.ext (by dsimp only; ring))
      rw [heq]
      have hq : (⟦((r 0 (Nat.zero_le N)).trans (Path.refl _)).trans (r 0 hk).symm⟧ : FundamentalGroup X x₀) =
          ⟦Path.refl x₀⟧ := by
        change Path.Homotopic.Quotient.mk _ = Path.Homotopic.Quotient.mk _
        simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_refl,
          Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_refl,
          Path.Homotopic.Quotient.trans_symm]
      rw [hq, hom_refl]
    | succ k ih =>
      intro hk
      have hk' : k ≤ N := by omega
      have htr := subPath_trans γ (hpt_mono (Nat.zero_le N) hk' (Nat.zero_le k))
        (hpt_mono hk' hk (by omega))
      have hq : (⟦((r 0 (Nat.zero_le N)).trans ((subPath γ (hpt_mono (Nat.zero_le N) hk' (Nat.zero_le k))).trans
            (subPath γ (hpt_mono hk' hk (by omega))))).trans (r (k + 1) hk).symm⟧ : FundamentalGroup X x₀) =
          ⟦((r 0 (Nat.zero_le N)).trans (subPath γ (hpt_mono (Nat.zero_le N) hk (Nat.zero_le (k + 1))))).trans
            (r (k + 1) hk).symm⟧ :=
        Quotient.sound (Path.Homotopic.hcomp (Path.Homotopic.hcomp (Path.Homotopic.refl _) htr) (Path.Homotopic.refl _))
      rw [← hq, hom_telescope_pair φ (r 0 (Nat.zero_le N)) (r k hk') (r (k + 1) hk), ih hk', hstep_one k hk, one_mul]
  have hfull := hind N le_rfl
  have hpt0 : pt 0 (Nat.zero_le N) = 0 := by ext; simp [pt]
  have hptN : pt N le_rfl = 1 := by
    have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne'
    ext; simp [pt, div_self hNne]
  have hγ0 : γ (pt 0 (Nat.zero_le N)) = x₀ := by rw [hpt0, γ.source]
  have hγN : γ (pt N le_rfl) = x₀ := by rw [hptN, γ.target]
  let r0 : Path x₀ x₀ := (r 0 (Nat.zero_le N)).cast rfl hγ0.symm
  let rN : Path x₀ x₀ := (r N le_rfl).cast rfl hγN.symm
  have hr0_one : φ ⟦r0⟧ = 1 := by
    rcases hr_mem 0 (Nat.zero_le N) with hU | hV
    · exact hφU r0 (fun t => hU t)
    · exact hφV r0 (fun t => hV t)
  have hrN_one : φ ⟦rN⟧ = 1 := by
    rcases hr_mem N le_rfl with hU | hV
    · exact hφU rN (fun t => hU t)
    · exact hφV rN (fun t => hV t)
  have hcast : ((r 0 (Nat.zero_le N)).trans (subPath γ (hpt_mono (Nat.zero_le N) le_rfl (Nat.zero_le N)))).trans
      (r N le_rfl).symm = (r0.trans ((subPath γ (hpt_mono (Nat.zero_le N) le_rfl (Nat.zero_le N))).cast hγ0.symm hγN.symm)).trans rN.symm := by
    apply Path.ext; funext t
    simp only [Path.trans_apply, Path.symm_apply, Path.cast_coe, r0, rN]
  have hsub_eq : (subPath γ (hpt_mono (Nat.zero_le N) le_rfl (Nat.zero_le N))).cast hγ0.symm hγN.symm = γ := by
    apply Path.ext; funext t
    change γ _ = γ t
    refine congrArg γ (Subtype.ext ?_)
    have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne'
    simp [pt, hN']
  rw [hcast, hsub_eq, hom_trans_mul, hom_trans_mul, hom_symm_inv, hr0_one, hrN_one, one_mul, inv_one, mul_one] at hfull
  exact hfull

end OpenCover

/-! ### Part 3: The 4 Contractible Open Quadrants and Path-Connected Intersections -/

private def T_set (g : ℕ) : Set (Surf g) := {x | 0 < x.1.1 2}
private def B_set (g : ℕ) : Set (Surf g) := {x | x.1.1 2 < 1}
private def T_front (g : ℕ) : Set (Surf g) := {x | 0 < x.1.1 2 ∧ x.1.1 1 < 2}
private def T_back (g : ℕ) : Set (Surf g) := {x | 0 < x.1.1 2 ∧ 1 < x.1.1 1}
private def B_front (g : ℕ) : Set (Surf g) := {x | x.1.1 2 < 1 ∧ x.1.1 1 < 2}
private def B_back (g : ℕ) : Set (Surf g) := {x | x.1.1 2 < 1 ∧ 1 < x.1.1 1}

private lemma isOpen_T_set (g : ℕ) : IsOpen (T_set g) := isOpen_lt continuous_const (coord_continuous 2)
private lemma isOpen_B_set (g : ℕ) : IsOpen (B_set g) := isOpen_lt (coord_continuous 2) continuous_const
private lemma isOpen_T_front (g : ℕ) : IsOpen (T_front g) :=
  (isOpen_lt continuous_const (coord_continuous 2)).inter (isOpen_lt (coord_continuous 1) continuous_const)
private lemma isOpen_T_back (g : ℕ) : IsOpen (T_back g) :=
  (isOpen_lt continuous_const (coord_continuous 2)).inter (isOpen_lt continuous_const (coord_continuous 1))
private lemma isOpen_B_front (g : ℕ) : IsOpen (B_front g) :=
  (isOpen_lt (coord_continuous 2) continuous_const).inter (isOpen_lt (coord_continuous 1) continuous_const)
private lemma isOpen_B_back (g : ℕ) : IsOpen (B_back g) :=
  (isOpen_lt (coord_continuous 2) continuous_const).inter (isOpen_lt continuous_const (coord_continuous 1))

private lemma surf_top_slide_mem {g : ℕ} (x : Surf g) (hx : 0 < x.1.1 2) (t : I) :
    let y : Fin 3 → ℝ := (v3 (x.1.1 0) (x.1.1 1) ((1 - (t : ℝ)) * x.1.1 2 + (t : ℝ)))
    y ∈ handlebody g ∧ OnBoundary g y := by
  have hz : (1 - (t : ℝ)) * x.1.1 2 + (t : ℝ) ∈ Icc (0 : ℝ) 1 := by
    have h0 := x.1.2.2.2.1.1; have h1 := x.1.2.2.2.1.2
    have ht0 := t.2.1; have ht1 := t.2.2
    constructor <;> nlinarith
  by_cases hx1 : x.1.1 2 = 1
  · have hzeq : (1 - (t : ℝ)) * x.1.1 2 + (t : ℝ) = 1 := by rw [hx1]; ring
    dsimp only; rw [hzeq]
    exact top_mem_surf x.1.2.1 x.1.2.2.1 x.1.2.2.2.2
  · exact wall_mem_surf hx.ne' hx1 hz

private lemma surf_bot_slide_mem {g : ℕ} (x : Surf g) (hx : x.1.1 2 < 1) (t : I) :
    let y : Fin 3 → ℝ := (v3 (x.1.1 0) (x.1.1 1) ((1 - (t : ℝ)) * x.1.1 2))
    y ∈ handlebody g ∧ OnBoundary g y := by
  have hz : (1 - (t : ℝ)) * x.1.1 2 ∈ Icc (0 : ℝ) 1 := by
    have h0 := x.1.2.2.2.1.1; have h1 := x.1.2.2.2.1.2
    have ht0 := t.2.1; have ht1 := t.2.2
    constructor <;> nlinarith
  by_cases hx0 : x.1.1 2 = 0
  · have hzeq : (1 - (t : ℝ)) * x.1.1 2 = 0 := by rw [hx0]; ring
    dsimp only; rw [hzeq]
    exact bot_mem_surf x.1.2.1 x.1.2.2.1 x.1.2.2.2.2
  · exact wall_mem_surf hx0 hx.ne hz

/-- Helper: a 3-stage contraction `id ~ f1 ~ f2 ~ const` shows a space is `ContractibleSpace`. -/
private lemma contractible_of_three_homotopies {Y : Type*} [TopologicalSpace Y]
    (y₀ : Y) (f₁ f₂ : C(Y, Y))
    (H₁ : ContinuousMap.Homotopy (ContinuousMap.id Y) f₁)
    (H₂ : ContinuousMap.Homotopy f₁ f₂)
    (H₃ : ContinuousMap.Homotopy f₂ (ContinuousMap.const Y y₀)) :
    ContractibleSpace Y := by
  rw [contractible_iff_id_nullhomotopic]
  exact ⟨y₀, ⟨(H₁.trans H₂).trans H₃⟩⟩

private lemma contractible_T_front (g : ℕ) : ContractibleSpace (T_front g) := by
  let p0 : T_front g := ⟨topBase g, by simp [T_front, topBase, mkSurf_1, mkSurf_2]⟩
  have h1m : ∀ (x : T_front g) (t : I),
      (v3 (x.1.1.1 0) (x.1.1.1 1) ((1 - (t : ℝ)) * x.1.1.1 2 + (t : ℝ))) ∈ handlebody g ∧
      OnBoundary g (v3 (x.1.1.1 0) (x.1.1.1 1) ((1 - (t : ℝ)) * x.1.1.1 2 + (t : ℝ))) :=
    fun x t => surf_top_slide_mem x.1 x.2.1 t
  have h1in : ∀ (x : T_front g) (t : I),
      mkSurf _ _ _ (h1m x t).1 (h1m x t).2 ∈ T_front g := by
    intro x t
    refine ⟨?_, x.2.2⟩
    change 0 < (1 - (t : ℝ)) * x.1.1.1 2 + (t : ℝ)
    have ht0 := t.2.1; have ht1 := t.2.2; have hx2 := x.2.1
    by_cases ht : (t : ℝ) = 1
    · rw [ht]; norm_num
    · have : 0 < 1 - (t : ℝ) := by linarith [lt_of_le_of_ne ht1 ht]
      nlinarith
  have h2m : ∀ (x : T_front g) (t : I),
      (v3 (x.1.1.1 0) ((1 - (t : ℝ)) * x.1.1.1 1) (1)) ∈ handlebody g ∧
      OnBoundary g (v3 (x.1.1.1 0) ((1 - (t : ℝ)) * x.1.1.1 1) (1)) := by
    intro x t
    apply top_mem_surf x.1.1.2.1
    · have h0 := x.1.1.2.2.1.1; have h1 := x.1.1.2.2.1.2
      have ht0 := t.2.1; have ht1 := t.2.2; constructor <;> nlinarith
    · intro i ⟨h0, h1⟩
      have hx1_lt2 : x.1.1.1 1 < 2 := x.2.2
      have hx1_le1 : x.1.1.1 1 ≤ 1 := by
        by_contra hgt; push Not at hgt
        exact x.1.1.2.2.2.2 i ⟨h0, ⟨hgt, hx1_lt2⟩⟩
      have ht0 := t.2.1; have ht1 := t.2.2; have h0' := x.1.1.2.2.1.1
      have : (1 - (t : ℝ)) * x.1.1.1 1 ≤ 1 := by nlinarith
      linarith [h1.1]
  have h2in : ∀ (x : T_front g) (t : I),
      mkSurf _ _ _ (h2m x t).1 (h2m x t).2 ∈ T_front g := by
    intro x t
    refine ⟨by change (0 : ℝ) < 1; norm_num, ?_⟩
    change (1 - (t : ℝ)) * x.1.1.1 1 < 2
    have h0 := x.1.1.2.2.1.1; have hlt := x.2.2; have ht0 := t.2.1; have ht1 := t.2.2
    nlinarith
  have h3m : ∀ (x : T_front g) (t : I),
      (v3 ((1 - (t : ℝ)) * x.1.1.1 0) (0) (1)) ∈ handlebody g ∧
      OnBoundary g (v3 ((1 - (t : ℝ)) * x.1.1.1 0) (0) (1)) := by
    intro x t
    apply top_mem_surf
    · have h0 := x.1.1.2.1.1; have h1 := x.1.1.2.1.2
      have ht0 := t.2.1; have ht1 := t.2.2; constructor <;> nlinarith
    · norm_num
    · intro i ⟨_, h1⟩; linarith [h1.1]
  have h3in : ∀ (x : T_front g) (t : I),
      mkSurf _ _ _ (h3m x t).1 (h3m x t).2 ∈ T_front g :=
    fun _ _ => ⟨by change (0 : ℝ) < 1; norm_num, by change (0 : ℝ) < 2; norm_num⟩
  let f₁ : C(T_front g, T_front g) :=
    ⟨fun x => ⟨mkSurf _ _ _ (h1m x 1).1 (h1m x 1).2, h1in x 1⟩,
     Continuous.subtype_mk (surf_continuous_mk _ _ _
       ((coord_continuous 0).comp continuous_subtype_val)
       ((coord_continuous 1).comp continuous_subtype_val)
       ((continuous_const.mul ((coord_continuous 2).comp continuous_subtype_val)).add continuous_const) _ _) _⟩
  let f₂ : C(T_front g, T_front g) :=
    ⟨fun x => ⟨mkSurf _ _ _ (h2m x 1).1 (h2m x 1).2, h2in x 1⟩,
     Continuous.subtype_mk (surf_continuous_mk _ _ _
       ((coord_continuous 0).comp continuous_subtype_val)
       (continuous_const.mul ((coord_continuous 1).comp continuous_subtype_val)) continuous_const _ _) _⟩
  refine contractible_of_three_homotopies p0 f₁ f₂ ?_ ?_ ?_
  · exact {
      toFun := fun p => ⟨mkSurf _ _ _ (h1m p.2 p.1).1 (h1m p.2 p.1).2, h1in p.2 p.1⟩
      continuous_toFun := Continuous.subtype_mk (surf_continuous_mk _ _ _
        ((coord_continuous 0).comp (continuous_subtype_val.comp continuous_snd))
        ((coord_continuous 1).comp (continuous_subtype_val.comp continuous_snd))
        (Continuous.add (Continuous.mul (continuous_const.sub (continuous_subtype_val.comp continuous_fst))
          ((coord_continuous 2).comp (continuous_subtype_val.comp continuous_snd)))
          (continuous_subtype_val.comp continuous_fst)) _ _) _
      map_zero_left := fun x => Subtype.ext (surf_ext (by simp [mkSurf_0]) (by simp [mkSurf_1]) (by simp [mkSurf_2]))
      map_one_left := fun x => Subtype.ext (surf_ext (by simp [f₁, mkSurf_0]) (by simp [f₁, mkSurf_1]) (by simp [f₁, mkSurf_2]))
    }
  · exact {
      toFun := fun p => ⟨mkSurf _ _ _ (h2m p.2 p.1).1 (h2m p.2 p.1).2, h2in p.2 p.1⟩
      continuous_toFun := Continuous.subtype_mk (surf_continuous_mk _ _ _
        ((coord_continuous 0).comp (continuous_subtype_val.comp continuous_snd))
        (Continuous.mul (continuous_const.sub (continuous_subtype_val.comp continuous_fst))
          ((coord_continuous 1).comp (continuous_subtype_val.comp continuous_snd)))
        continuous_const _ _) _
      map_zero_left := fun x => Subtype.ext (surf_ext (by simp [f₁, mkSurf_0]) (by simp [f₁, mkSurf_1]) (by simp [f₁, mkSurf_2]))
      map_one_left := fun x => Subtype.ext (surf_ext (by simp [f₂, mkSurf_0]) (by simp [f₂, mkSurf_1]) (by simp [f₂, mkSurf_2]))
    }
  · exact {
      toFun := fun p => ⟨mkSurf _ _ _ (h3m p.2 p.1).1 (h3m p.2 p.1).2, h3in p.2 p.1⟩
      continuous_toFun := Continuous.subtype_mk (surf_continuous_mk _ _ _
        (Continuous.mul (continuous_const.sub (continuous_subtype_val.comp continuous_fst))
          ((coord_continuous 0).comp (continuous_subtype_val.comp continuous_snd)))
        continuous_const continuous_const _ _) _
      map_zero_left := fun x => Subtype.ext (surf_ext (by simp [f₂, mkSurf_0]) (by simp [f₂, mkSurf_1]) (by simp [f₂, mkSurf_2]))
      map_one_left := fun x => Subtype.ext (surf_ext (by simp [p0, topBase, mkSurf_0]) (by simp [p0, topBase, mkSurf_1]) (by simp [p0, topBase, mkSurf_2]))
    }

/-- Reflection symmetries of `handlebodyBoundary g`: `y ↦ 3 - y` and `z ↦ 1 - z`. -/
private def reflectY (g : ℕ) : Surf g ≃ₜ Surf g := by
  have hmem : ∀ x : Surf g, v3 (x.1.1 0) (3 - x.1.1 1) (x.1.1 2) ∈ handlebody g := by
    intro x; rw [mem_handlebody_v3]
    refine ⟨x.1.2.1, ⟨by linarith [x.1.2.2.1.2], by linarith [x.1.2.2.1.1]⟩, x.1.2.2.2.1, fun i h => ?_⟩
    apply x.1.2.2.2.2 i
    exact ⟨h.1, ⟨by linarith [h.2.2], by linarith [h.2.1]⟩⟩
  have hbdy : ∀ x : Surf g, OnBoundary g (v3 (x.1.1 0) (3 - x.1.1 1) (x.1.1 2)) := by
    intro x; rw [onBoundary_v3]
    rcases (mem_handlebodyBoundary_iff g x.1).mp x.2 with h | h | h | h | h | h | ⟨i, h0, h1⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, h0,
        ⟨by linarith [h1.2], by linarith [h1.1]⟩⟩)))))
  let f : Surf g → Surf g := fun x => mkSurf _ _ _ (hmem x) (hbdy x)
  have hf_cont : Continuous f := surf_continuous_mk _ _ _
    (coord_continuous 0) (continuous_const.sub (coord_continuous 1)) (coord_continuous 2) hmem hbdy
  have hf_inv : ∀ x, f (f x) = x := fun x => surf_ext rfl (by simp only [f, mkSurf_1]; ring) rfl
  exact ⟨⟨f, f, hf_inv, hf_inv⟩, hf_cont, hf_cont⟩

private def reflectZ (g : ℕ) : Surf g ≃ₜ Surf g := by
  have hmem : ∀ x : Surf g, v3 (x.1.1 0) (x.1.1 1) (1 - x.1.1 2) ∈ handlebody g := by
    intro x; rw [mem_handlebody_v3]
    exact ⟨x.1.2.1, x.1.2.2.1, ⟨by linarith [x.1.2.2.2.1.2], by linarith [x.1.2.2.2.1.1]⟩, x.1.2.2.2.2⟩
  have hbdy : ∀ x : Surf g, OnBoundary g (v3 (x.1.1 0) (x.1.1 1) (1 - x.1.1 2)) := by
    intro x; rw [onBoundary_v3]
    rcases (mem_handlebodyBoundary_iff g x.1).mp x.2 with h | h | h | h | h | h | ⟨i, h0, h1⟩
    · exact Or.inr (Or.inl (by linarith))
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, h0, h1⟩)))))
  let f : Surf g → Surf g := fun x => mkSurf _ _ _ (hmem x) (hbdy x)
  have hf_cont : Continuous f := surf_continuous_mk _ _ _
    (coord_continuous 0) (coord_continuous 1) (continuous_const.sub (coord_continuous 2)) hmem hbdy
  have hf_inv : ∀ x, f (f x) = x := fun x => surf_ext rfl rfl (by simp only [f, mkSurf_2]; ring)
  exact ⟨⟨f, f, hf_inv, hf_inv⟩, hf_cont, hf_cont⟩

private lemma simplyConnected_T_front (g : ℕ) : IsSimplyConnected (T_front g) := by
  have := contractible_T_front g
  exact (inferInstance : SimplyConnectedSpace (T_front g))

private lemma simplyConnected_T_back (g : ℕ) : IsSimplyConnected (T_back g) := by
  have heq : T_back g = reflectY g '' T_front g := by
    ext x
    constructor
    · intro hx
      refine ⟨reflectY g x, ⟨hx.1, ?_⟩, (reflectY g).apply_symm_apply x⟩
      change 3 - x.1.1 1 < 2; linarith [hx.2]
    · rintro ⟨y, hy, rfl⟩
      exact ⟨hy.1, by change 1 < 3 - y.1.1 1; linarith [hy.2]⟩
  rw [heq]
  exact (reflectY g).isSimplyConnected_image.mpr (simplyConnected_T_front g)

private lemma simplyConnected_B_front (g : ℕ) : IsSimplyConnected (B_front g) := by
  have heq : B_front g = reflectZ g '' T_front g := by
    ext x
    constructor
    · intro hx
      refine ⟨reflectZ g x, ⟨?_, hx.2⟩, (reflectZ g).apply_symm_apply x⟩
      change 0 < 1 - x.1.1 2; linarith [hx.1]
    · rintro ⟨y, hy, rfl⟩
      exact ⟨by change 1 - y.1.1 2 < 1; linarith [hy.1], hy.2⟩
  rw [heq]
  exact (reflectZ g).isSimplyConnected_image.mpr (simplyConnected_T_front g)

private lemma simplyConnected_B_back (g : ℕ) : IsSimplyConnected (B_back g) := by
  have heq : B_back g = reflectZ g '' T_back g := by
    ext x
    constructor
    · intro hx
      refine ⟨reflectZ g x, ⟨?_, hx.2⟩, (reflectZ g).apply_symm_apply x⟩
      change 0 < 1 - x.1.1 2; linarith [hx.1]
    · rintro ⟨y, hy, rfl⟩
      exact ⟨by change 1 - y.1.1 2 < 1; linarith [hy.1], hy.2⟩
  rw [heq]
  exact (reflectZ g).isSimplyConnected_image.mpr (simplyConnected_T_back g)

/-! ### Part 4: Pillars in `T_front ∩ T_back` and Cylinders in `T ∩ B` -/

private def pillarTop (g : ℕ) (k : Fin (g + 1)) : Set (Surf g) :=
  {x ∈ T_front g ∩ T_back g |
    (if k.val = 0 then (0 : ℝ) else 3 * (k.val : ℝ) - 1) ≤ x.1.1 0 ∧
    x.1.1 0 ≤ 3 * (k.val : ℝ) + 1}

private def pillarPtTop (g : ℕ) (k : Fin (g + 1)) : Surf g :=
  mkSurf (3 * (k.val : ℝ) + 1 / 2) (3 / 2) 1
    (mem_handlebody_v3.mpr ⟨⟨by positivity, by
        have hk : (k.val : ℝ) ≤ (g : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp k.isLt
        linarith⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, le_rfl⟩, fun i h => by
      have h1 := h.1.1; have h2 := h.1.2
      rcases lt_or_ge i.val k.val with hik | hki
      · have : (i.val : ℝ) + 1 ≤ (k.val : ℝ) := by exact_mod_cast hik
        linarith
      · have : (k.val : ℝ) ≤ (i.val : ℝ) := by exact_mod_cast hki
        linarith⟩)
    (onBoundary_v3.mpr (Or.inr (Or.inl rfl)))

private lemma pillarPtTop_mem (g : ℕ) (k : Fin (g + 1)) :
    pillarPtTop g k ∈ pillarTop g k := by
  refine ⟨⟨⟨by change (0 : ℝ) < 1; norm_num, by change (3 / 2 : ℝ) < 2; norm_num⟩,
    ⟨by change (0 : ℝ) < 1; norm_num, by change (1 : ℝ) < 3 / 2; norm_num⟩⟩, ?_, ?_⟩
  · change (if k.val = 0 then (0 : ℝ) else 3 * (k.val : ℝ) - 1) ≤ 3 * (k.val : ℝ) + 1 / 2
    split_ifs <;> linarith
  · change 3 * (k.val : ℝ) + 1 / 2 ≤ 3 * (k.val : ℝ) + 1; linarith

private lemma pillarTop_cover (g : ℕ) :
    T_front g ∩ T_back g ⊆ ⋃ k : Fin (g + 1), pillarTop g k := by
  intro x hx
  have hlo : 0 ≤ x.1.1 0 := x.1.2.1.1
  have hhi : x.1.1 0 ≤ 3 * (g : ℝ) + 1 := x.1.2.1.2
  have hx1 : x.1.1 1 ∈ Ioo (1 : ℝ) 2 := ⟨hx.2.2, hx.1.2⟩
  -- Pick k = floor((x₀ + 1) / 3) clamped to [0, g]
  let m : ℕ := ⌊(x.1.1 0 + 1) / 3⌋₊
  have hm_le_g : m ≤ g := by
    by_contra hgt; push Not at hgt
    have h1 : (g + 1 : ℕ) ≤ m := hgt
    have h2 : ((g + 1 : ℕ) : ℝ) ≤ (x.1.1 0 + 1) / 3 :=
      le_trans (by exact_mod_cast h1) (Nat.floor_le (by linarith))
    push_cast at h2; linarith
  refine mem_iUnion.mpr ⟨⟨m, Nat.lt_succ_of_le hm_le_g⟩, hx, ?_, ?_⟩
  · dsimp only
    split_ifs with hm0
    · exact hlo
    · have h1 : (m : ℝ) ≤ (x.1.1 0 + 1) / 3 := Nat.floor_le (by linarith)
      linarith
  · dsimp only
    have h2 : (x.1.1 0 + 1) / 3 < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    -- So x.1.1 0 < 3*m + 2. If m < g and 3*m + 1 < x.1.1 0, it falls into hole m!
    by_contra hgt; push Not at hgt
    by_cases hmg : m < g
    · exact x.1.2.2.2.2 ⟨m, hmg⟩ ⟨⟨hgt, by linarith⟩, hx1⟩
    · have hmeq : m = g := by omega
      rw [hmeq] at hgt; linarith

private lemma isPathConnected_pillarTop (g : ℕ) (k : Fin (g + 1)) :
    IsPathConnected (pillarTop g k) := by
  refine ⟨pillarPtTop g k, pillarPtTop_mem g k, fun x hx => ?_⟩
  -- Join x vertically up to (x₀, x₁, 1), then straight line on top face to pillarPtTop g k!
  have htop_mem : (v3 (x.1.1 0) (x.1.1 1) (1)) ∈ handlebody g ∧ OnBoundary g (v3 (x.1.1 0) (x.1.1 1) (1)) :=
    top_mem_surf x.1.2.1 x.1.2.2.1 x.1.2.2.2.2
  let xtop : Surf g := mkSurf _ _ _ htop_mem.1 htop_mem.2
  have hp1 : JoinedIn (pillarTop g k) x xtop := by
    refine ⟨{
      toFun := fun t => mkSurf _ _ _ (surf_top_slide_mem x hx.1.1.1 t).1 (surf_top_slide_mem x hx.1.1.1 t).2
      continuous_toFun := surf_continuous_mk _ _ _ continuous_const continuous_const (by fun_prop) _ _
      source' := surf_ext (by simp [mkSurf_0]) (by simp [mkSurf_1]) (by simp [mkSurf_2])
      target' := surf_ext (by simp [xtop, mkSurf_0]) (by simp [xtop, mkSurf_1]) (by simp [xtop, mkSurf_2])
    }, fun t => ?_⟩
    have hz : 0 < (1 - (t : ℝ)) * x.1.1 2 + (t : ℝ) := by
      have ht0 := t.2.1; have ht1 := t.2.2; have hx2 := hx.1.1.1
      by_cases ht : (t : ℝ) = 1
      · rw [ht]; norm_num
      · have : 0 < 1 - (t : ℝ) := by linarith [lt_of_le_of_ne ht1 ht]
        nlinarith
    exact ⟨⟨⟨hz, hx.1.1.2⟩, ⟨hz, hx.1.2.2⟩⟩, hx.2.1, hx.2.2⟩
  have hp2 : JoinedIn (pillarTop g k) xtop (pillarPtTop g k) := by
    have hseg_ok : ∀ t : I,
        let a := (1 - (t : ℝ)) * x.1.1 0 + (t : ℝ) * (3 * (k.val : ℝ) + 1 / 2)
        let b := (1 - (t : ℝ)) * x.1.1 1 + (t : ℝ) * (3 / 2)
        ((v3 (a) (b) (1)) ∈ handlebody g ∧ OnBoundary g (v3 (a) (b) (1))) ∧
        (a ∈ Icc (if k.val = 0 then (0 : ℝ) else 3 * (k.val : ℝ) - 1) (3 * (k.val : ℝ) + 1) ∧
          b ∈ Ioo (1 : ℝ) 2) := by
      intro t
      have ht0 := t.2.1; have ht1 := t.2.2
      have ha_lo : (if k.val = 0 then (0 : ℝ) else 3 * (k.val : ℝ) - 1) ≤
          (1 - (t : ℝ)) * x.1.1 0 + (t : ℝ) * (3 * (k.val : ℝ) + 1 / 2) := by
        have h1 := hx.2.1
        have h2 : (if k.val = 0 then (0 : ℝ) else 3 * (k.val : ℝ) - 1) ≤ 3 * (k.val : ℝ) + 1 / 2 := by
          split_ifs <;> linarith
        nlinarith
      have ha_hi : (1 - (t : ℝ)) * x.1.1 0 + (t : ℝ) * (3 * (k.val : ℝ) + 1 / 2) ≤ 3 * (k.val : ℝ) + 1 := by
        have h1 := hx.2.2; nlinarith
      have hb_lo : 1 < (1 - (t : ℝ)) * x.1.1 1 + (t : ℝ) * (3 / 2) := by
        have h1 := hx.1.2.2
        by_cases ht : (t : ℝ) = 1
        · rw [ht]; norm_num
        · have : 0 < 1 - (t : ℝ) := by linarith [lt_of_le_of_ne ht1 ht]
          nlinarith
      have hb_hi : (1 - (t : ℝ)) * x.1.1 1 + (t : ℝ) * (3 / 2) < 2 := by
        have h1 := hx.1.1.2
        by_cases ht : (t : ℝ) = 1
        · rw [ht]; norm_num
        · have : 0 < 1 - (t : ℝ) := by linarith [lt_of_le_of_ne ht1 ht]
          nlinarith
      refine ⟨top_mem_surf ⟨?_, ?_⟩ ⟨by linarith, by linarith⟩ fun i ⟨h0, _⟩ => ?_, ⟨⟨ha_lo, ha_hi⟩, ⟨hb_lo, hb_hi⟩⟩⟩
      · have : 0 ≤ (if k.val = 0 then (0 : ℝ) else 3 * (k.val : ℝ) - 1) := by
          split_ifs with hk0
          · exact le_rfl
          · have : (1 : ℝ) ≤ (k.val : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk0
            linarith
        linarith
      · have hk : (k.val : ℝ) ≤ (g : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp k.isLt
        linarith
      · rcases lt_or_ge i.val k.val with hik | hki
        · have hk0 : k.val ≠ 0 := by omega
          rw [if_neg hk0] at ha_lo
          have : (i.val : ℝ) + 1 ≤ (k.val : ℝ) := by exact_mod_cast hik
          linarith [h0.2]
        · have : (k.val : ℝ) ≤ (i.val : ℝ) := by exact_mod_cast hki
          linarith [h0.1]
    refine ⟨{
      toFun := fun t => mkSurf _ _ _ (hseg_ok t).1.1 (hseg_ok t).1.2
      continuous_toFun := surf_continuous_mk _ _ _ (by fun_prop) (by fun_prop) continuous_const _ _
      source' := surf_ext (by simp [xtop, mkSurf_0]) (by simp [xtop, mkSurf_1]) (by simp [xtop, mkSurf_2])
      target' := surf_ext (by simp [pillarPtTop, mkSurf_0]) (by simp [pillarPtTop, mkSurf_1]) (by simp [pillarPtTop, mkSurf_2])
    }, fun t => ⟨⟨⟨by change (0 : ℝ) < 1; norm_num, (hseg_ok t).2.2.2⟩,
      ⟨by change (0 : ℝ) < 1; norm_num, (hseg_ok t).2.2.1⟩⟩, (hseg_ok t).2.1.1, (hseg_ok t).2.1.2⟩⟩
  exact hp2.symm.trans hp1.symm

private lemma isPathConnected_T_set (g : ℕ) : IsPathConnected (T_set g) := by
  have heq : T_set g = T_front g ∪ T_back g := by
    ext x; simp only [T_set, T_front, T_back, mem_union, mem_ofPred_eq]
    constructor
    · intro h; rcases lt_or_ge (x.1.1 1) 2 with h1 | h1
      · exact Or.inl ⟨h, h1⟩
      · exact Or.inr ⟨h, by linarith⟩
    · rintro (h | h) <;> exact h.1
  rw [heq]
  exact (simplyConnected_T_front g).isPathConnected.union (simplyConnected_T_back g).isPathConnected
    ⟨pillarPtTop g 0, (pillarPtTop_mem g 0).1⟩

private lemma isPathConnected_B_set (g : ℕ) : IsPathConnected (B_set g) := by
  have heq : B_set g = reflectZ g '' T_set g := by
    ext x
    constructor
    · intro hx
      have hx' : x.1.1 2 < 1 := hx
      refine ⟨reflectZ g x, ?_, (reflectZ g).apply_symm_apply x⟩
      change 0 < 1 - x.1.1 2; linarith
    · rintro ⟨y, hy, rfl⟩
      have hy' : 0 < y.1.1 2 := hy
      change 1 - y.1.1 2 < 1; linarith
  rw [heq]
  exact (reflectZ g).isPathConnected_image.mpr (isPathConnected_T_set g)

private lemma isPathConnected_surf (g : ℕ) : PathConnectedSpace (Surf g) := by
  rw [pathConnectedSpace_iff_univ]
  have heq : (univ : Set (Surf g)) = T_set g ∪ B_set g := by
    ext x; simp only [mem_univ, mem_union, T_set, B_set, mem_ofPred_eq, true_iff]
    rcases lt_or_ge 0 (x.1.1 2) with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  rw [heq]
  exact (isPathConnected_T_set g).union (isPathConnected_B_set g)
    ⟨basePt g, by simp [T_set, B_set, basePt, mkSurf_2]; norm_num⟩

/-- Cylinders in `T_set g ∩ B_set g = {0 < x₂ < 1}`: index 0 is the outer wall, index `i+1` is inner hole wall `i`. -/
private def cyl (g : ℕ) (k : Fin (g + 1)) : Set (Surf g) :=
  if h : k.val = 0 then
    {x ∈ T_set g ∩ B_set g | x.1.1 0 = 0 ∨ x.1.1 0 = 3 * (g : ℝ) + 1 ∨ x.1.1 1 = 0 ∨ x.1.1 1 = 3}
  else
    let i : Fin g := ⟨k.val - 1, by omega⟩
    {x ∈ T_set g ∩ B_set g |
      x.1.1 0 ∈ Icc (3 * (i.val : ℝ) + 1) (3 * (i.val : ℝ) + 2) ∧ x.1.1 1 ∈ Icc (1 : ℝ) 2}

private def cylPt (g : ℕ) (k : Fin (g + 1)) : Surf g :=
  if h : k.val = 0 then basePt g
  else
    let i : Fin g := ⟨k.val - 1, by omega⟩
    mkSurf (3 * (i.val : ℝ) + 3 / 2) 1 (1 / 2)
      (mem_handlebody_v3.mpr ⟨⟨by positivity, by
          have hi : (i.val : ℝ) + 1 ≤ (g : ℝ) := by exact_mod_cast i.isLt
          linarith⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, fun _ hj => by
        linarith [hj.2.1]⟩)
      (onBoundary_v3.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i,
        ⟨by linarith, by linarith⟩, ⟨le_rfl, by norm_num⟩⟩)))))))

private lemma cyl_sub (g : ℕ) (k : Fin (g + 1)) : cyl g k ⊆ T_set g ∩ B_set g := by
  intro x hx
  unfold cyl at hx
  split_ifs at hx <;> exact hx.1

private lemma cyl_cov (g : ℕ) : T_set g ∩ B_set g ⊆ ⋃ k : Fin (g + 1), cyl g k := by
  intro x hx
  have hob := (mem_handlebodyBoundary_iff g x.1).mp x.2
  have hz0 : x.1.1 2 ≠ 0 := hx.1.ne'
  have hz1 : x.1.1 2 ≠ 1 := hx.2.ne
  rcases hob with h | h | h | h | h | h | ⟨i, h0, h1⟩
  · exact (hz0 h).elim
  · exact (hz1 h).elim
  · exact mem_iUnion.mpr ⟨0, by simp only [cyl, Fin.val_zero, ↓reduceDIte, mem_ofPred_eq]; exact ⟨hx, Or.inl h⟩⟩
  · exact mem_iUnion.mpr ⟨0, by simp only [cyl, Fin.val_zero, ↓reduceDIte, mem_ofPred_eq]; exact ⟨hx, Or.inr (Or.inl h)⟩⟩
  · exact mem_iUnion.mpr ⟨0, by simp only [cyl, Fin.val_zero, ↓reduceDIte, mem_ofPred_eq]; exact ⟨hx, Or.inr (Or.inr (Or.inl h))⟩⟩
  · exact mem_iUnion.mpr ⟨0, by simp only [cyl, Fin.val_zero, ↓reduceDIte, mem_ofPred_eq]; exact ⟨hx, Or.inr (Or.inr (Or.inr h))⟩⟩
  · refine mem_iUnion.mpr ⟨⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩, ?_⟩
    simp only [cyl, Nat.succ_ne_zero, ↓reduceDIte, mem_ofPred_eq, Nat.add_sub_cancel]
    exact ⟨hx, h0, h1⟩

private lemma cylPt_mem (g : ℕ) (k : Fin (g + 1)) : cylPt g k ∈ cyl g k := by
  unfold cylPt cyl
  split_ifs with h
  · exact ⟨⟨by simp [T_set, basePt, mkSurf_2], by simp [B_set, basePt, mkSurf_2]; norm_num⟩,
      Or.inl rfl⟩
  · refine ⟨⟨by simp [T_set, mkSurf_2], by simp [B_set, mkSurf_2]; norm_num⟩,
      ⟨by simp [mkSurf_0]; linarith, by simp [mkSurf_0]; linarith⟩,
      ⟨by simp [mkSurf_1], by simp [mkSurf_1]⟩⟩

/-- Path-connectedness of any rectangle perimeter `[a₀, a₁] × [b₀, b₁]` at height `z ∈ (0, 1)`. -/
private lemma joinedIn_rect_bdy {g : ℕ} {S : Set (Surf g)} {a₀ a₁ b₀ b₁ : ℝ}
    (ha : a₀ ≤ a₁) (hb : b₀ ≤ b₁)
    (hwall : ∀ u v z : ℝ, u ∈ Icc a₀ a₁ → v ∈ Icc b₀ b₁ →
      (u = a₀ ∨ u = a₁ ∨ v = b₀ ∨ v = b₁) → z ∈ Ioo (0 : ℝ) 1 →
      ∃ h : (v3 (u) (v) (z)) ∈ handlebody g ∧ OnBoundary g (v3 (u) (v) (z)),
        mkSurf u v z h.1 h.2 ∈ S)
    {x : Surf g} (hx0 : x.1.1 0 ∈ Icc a₀ a₁) (hx1 : x.1.1 1 ∈ Icc b₀ b₁)
    (hxb : x.1.1 0 = a₀ ∨ x.1.1 0 = a₁ ∨ x.1.1 1 = b₀ ∨ x.1.1 1 = b₁)
    (hx2 : x.1.1 2 ∈ Ioo (0 : ℝ) 1)
    {p : Surf g} (hp0 : p.1.1 0 = a₀) (hp1 : p.1.1 1 = b₀) (hp2 : p.1.1 2 = 1 / 2) :
    JoinedIn S x p := by
  have hseg : ∀ (u₀ v₀ z₀ u₁ v₁ z₁ : ℝ),
      (∀ t : I,
        let u := (1 - (t : ℝ)) * u₀ + (t : ℝ) * u₁
        let v := (1 - (t : ℝ)) * v₀ + (t : ℝ) * v₁
        let z := (1 - (t : ℝ)) * z₀ + (t : ℝ) * z₁
        u ∈ Icc a₀ a₁ ∧ v ∈ Icc b₀ b₁ ∧ (u = a₀ ∨ u = a₁ ∨ v = b₀ ∨ v = b₁) ∧ z ∈ Ioo (0 : ℝ) 1) →
      ∀ (h₀ : (v3 (u₀) (v₀) (z₀)) ∈ handlebody g ∧ OnBoundary g (v3 (u₀) (v₀) (z₀)))
        (h₁ : (v3 (u₁) (v₁) (z₁)) ∈ handlebody g ∧ OnBoundary g (v3 (u₁) (v₁) (z₁))),
      JoinedIn S (mkSurf u₀ v₀ z₀ h₀.1 h₀.2) (mkSurf u₁ v₁ z₁ h₁.1 h₁.2) := by
    intro u₀ v₀ z₀ u₁ v₁ z₁ hok h₀ h₁
    have hm : ∀ t : I,
        (v3 ((1 - (t : ℝ)) * u₀ + (t : ℝ) * u₁) ((1 - (t : ℝ)) * v₀ + (t : ℝ) * v₁) ((1 - (t : ℝ)) * z₀ + (t : ℝ) * z₁)) ∈ handlebody g ∧
        OnBoundary g (v3 ((1 - (t : ℝ)) * u₀ + (t : ℝ) * u₁) ((1 - (t : ℝ)) * v₀ + (t : ℝ) * v₁) ((1 - (t : ℝ)) * z₀ + (t : ℝ) * z₁)) :=
      fun t => (hwall _ _ _ (hok t).1 (hok t).2.1 (hok t).2.2.1 (hok t).2.2.2).choose
    refine ⟨{
      toFun := fun t => mkSurf _ _ _ (hm t).1 (hm t).2
      continuous_toFun := surf_continuous_mk _ _ _ (by fun_prop) (by fun_prop) (by fun_prop) _ _
      source' := surf_ext (by simp [mkSurf_0]) (by simp [mkSurf_1]) (by simp [mkSurf_2])
      target' := surf_ext (by simp [mkSurf_0]) (by simp [mkSurf_1]) (by simp [mkSurf_2])
    }, fun t => (hwall _ _ _ (hok t).1 (hok t).2.1 (hok t).2.2.1 (hok t).2.2.2).choose_spec⟩
  have hmid : (v3 (x.1.1 0) (x.1.1 1) (1 / 2)) ∈ handlebody g ∧ OnBoundary g (v3 (x.1.1 0) (x.1.1 1) (1 / 2)) :=
    (hwall _ _ _ hx0 hx1 hxb ⟨by norm_num, by norm_num⟩).choose
  have h00 : (v3 (a₀) (b₀) (1 / 2)) ∈ handlebody g ∧ OnBoundary g (v3 (a₀) (b₀) (1 / 2)) :=
    (hwall a₀ b₀ (1 / 2) ⟨le_rfl, ha⟩ ⟨le_rfl, hb⟩ (Or.inl rfl) ⟨by norm_num, by norm_num⟩).choose
  have h10 : (v3 (a₁) (b₀) (1 / 2)) ∈ handlebody g ∧ OnBoundary g (v3 (a₁) (b₀) (1 / 2)) :=
    (hwall a₁ b₀ (1 / 2) ⟨ha, le_rfl⟩ ⟨le_rfl, hb⟩ (Or.inr (Or.inl rfl)) ⟨by norm_num, by norm_num⟩).choose
  have h01 : (v3 (a₀) (b₁) (1 / 2)) ∈ handlebody g ∧ OnBoundary g (v3 (a₀) (b₁) (1 / 2)) :=
    (hwall a₀ b₁ (1 / 2) ⟨le_rfl, ha⟩ ⟨hb, le_rfl⟩ (Or.inl rfl) ⟨by norm_num, by norm_num⟩).choose
  have h_z : JoinedIn S x (mkSurf (x.1.1 0) (x.1.1 1) (1 / 2) hmid.1 hmid.2) := by
    have hx_h : v3 (x.1.1 0) (x.1.1 1) (x.1.1 2) ∈ handlebody g ∧ OnBoundary g (v3 (x.1.1 0) (x.1.1 1) (x.1.1 2)) :=
      ⟨by convert x.1.2 using 1; ext j; fin_cases j <;> rfl,
       by convert (mem_handlebodyBoundary_iff g x.1).mp x.2 using 1; ext j; fin_cases j <;> rfl⟩
    have hx_eq : mkSurf (x.1.1 0) (x.1.1 1) (x.1.1 2) hx_h.1 hx_h.2 = x := surf_ext rfl rfl rfl
    have hseg0 : JoinedIn S (mkSurf (x.1.1 0) (x.1.1 1) (x.1.1 2) hx_h.1 hx_h.2)
        (mkSurf (x.1.1 0) (x.1.1 1) (1 / 2) hmid.1 hmid.2) := by
      refine hseg _ _ _ _ _ _ (fun t => ?_) hx_h hmid
      have ht0 := t.2.1; have ht1 := t.2.2
      have h0 : (1 - (t : ℝ)) * x.1.1 0 + (t : ℝ) * x.1.1 0 = x.1.1 0 := by ring
      have h1 : (1 - (t : ℝ)) * x.1.1 1 + (t : ℝ) * x.1.1 1 = x.1.1 1 := by ring
      refine ⟨by rw [h0]; exact hx0, by rw [h1]; exact hx1, by rw [h0, h1]; exact hxb,
        ⟨by by_cases ht : (t : ℝ) = 1
            · rw [ht]; norm_num
            · have : 0 < 1 - (t : ℝ) := by linarith [lt_of_le_of_ne ht1 ht]
              nlinarith [hx2.1],
         by by_cases ht : (t : ℝ) = 1
            · rw [ht]; norm_num
            · have : 0 < 1 - (t : ℝ) := by linarith [lt_of_le_of_ne ht1 ht]
              nlinarith [hx2.2]⟩⟩
    rcases hseg0 with ⟨γz, hγz⟩
    exact ⟨γz.cast hx_eq.symm rfl, fun t => hγz t⟩
  have hp_eq : mkSurf a₀ b₀ (1 / 2) h00.1 h00.2 = p := surf_ext hp0.symm hp1.symm hp2.symm
  rw [← hp_eq]
  apply h_z.trans
  rcases hxb with h | h | h | h
  · -- x 0 = a₀: slide y to b₀
    refine hseg _ _ _ _ _ _ (fun t => ?_) hmid h00
    have ht0 := t.2.1; have ht1 := t.2.2
    have hu : (1 - (t : ℝ)) * x.1.1 0 + (t : ℝ) * a₀ = a₀ := by rw [h]; ring
    have hz : (1 - (t : ℝ)) * (1 / 2) + (t : ℝ) * (1 / 2) = 1 / 2 := by ring
    exact ⟨by rw [hu]; exact ⟨le_rfl, ha⟩, ⟨by nlinarith [hx1.1], by nlinarith [hx1.2]⟩,
      Or.inl hu, by rw [hz]; norm_num⟩
  · -- x 0 = a₁: slide y to b₀, then x to a₀
    have s1 : JoinedIn S (mkSurf (x.1.1 0) (x.1.1 1) (1 / 2) hmid.1 hmid.2) (mkSurf a₁ b₀ (1 / 2) h10.1 h10.2) := by
      refine hseg _ _ _ _ _ _ (fun t => ?_) hmid h10
      have ht0 := t.2.1; have ht1 := t.2.2
      have hu : (1 - (t : ℝ)) * x.1.1 0 + (t : ℝ) * a₁ = a₁ := by rw [h]; ring
      have hz : (1 - (t : ℝ)) * (1 / 2) + (t : ℝ) * (1 / 2) = 1 / 2 := by ring
      exact ⟨by rw [hu]; exact ⟨ha, le_rfl⟩, ⟨by nlinarith [hx1.1], by nlinarith [hx1.2]⟩,
        Or.inr (Or.inl hu), by rw [hz]; norm_num⟩
    have s2 : JoinedIn S (mkSurf a₁ b₀ (1 / 2) h10.1 h10.2) (mkSurf a₀ b₀ (1 / 2) h00.1 h00.2) := by
      refine hseg _ _ _ _ _ _ (fun t => ?_) h10 h00
      have ht0 := t.2.1; have ht1 := t.2.2
      have hv : (1 - (t : ℝ)) * b₀ + (t : ℝ) * b₀ = b₀ := by ring
      have hz : (1 - (t : ℝ)) * (1 / 2) + (t : ℝ) * (1 / 2) = 1 / 2 := by ring
      exact ⟨⟨by nlinarith, by nlinarith⟩, by rw [hv]; exact ⟨le_rfl, hb⟩,
        Or.inr (Or.inr (Or.inl hv)), by rw [hz]; norm_num⟩
    exact s1.trans s2
  · -- x 1 = b₀: slide x to a₀
    refine hseg _ _ _ _ _ _ (fun t => ?_) hmid h00
    have ht0 := t.2.1; have ht1 := t.2.2
    have hv : (1 - (t : ℝ)) * x.1.1 1 + (t : ℝ) * b₀ = b₀ := by rw [h]; ring
    have hz : (1 - (t : ℝ)) * (1 / 2) + (t : ℝ) * (1 / 2) = 1 / 2 := by ring
    exact ⟨⟨by nlinarith [hx0.1], by nlinarith [hx0.2]⟩, by rw [hv]; exact ⟨le_rfl, hb⟩,
      Or.inr (Or.inr (Or.inl hv)), by rw [hz]; norm_num⟩
  · -- x 1 = b₁: slide x to a₀, then y to b₀
    have s1 : JoinedIn S (mkSurf (x.1.1 0) (x.1.1 1) (1 / 2) hmid.1 hmid.2) (mkSurf a₀ b₁ (1 / 2) h01.1 h01.2) := by
      refine hseg _ _ _ _ _ _ (fun t => ?_) hmid h01
      have ht0 := t.2.1; have ht1 := t.2.2
      have hv : (1 - (t : ℝ)) * x.1.1 1 + (t : ℝ) * b₁ = b₁ := by rw [h]; ring
      have hz : (1 - (t : ℝ)) * (1 / 2) + (t : ℝ) * (1 / 2) = 1 / 2 := by ring
      exact ⟨⟨by nlinarith [hx0.1], by nlinarith [hx0.2]⟩, by rw [hv]; exact ⟨hb, le_rfl⟩,
        Or.inr (Or.inr (Or.inr hv)), by rw [hz]; norm_num⟩
    have s2 : JoinedIn S (mkSurf a₀ b₁ (1 / 2) h01.1 h01.2) (mkSurf a₀ b₀ (1 / 2) h00.1 h00.2) := by
      refine hseg _ _ _ _ _ _ (fun t => ?_) h01 h00
      have ht0 := t.2.1; have ht1 := t.2.2
      have hu : (1 - (t : ℝ)) * a₀ + (t : ℝ) * a₀ = a₀ := by ring
      have hz : (1 - (t : ℝ)) * (1 / 2) + (t : ℝ) * (1 / 2) = 1 / 2 := by ring
      exact ⟨by rw [hu]; exact ⟨le_rfl, ha⟩, ⟨by nlinarith, by nlinarith⟩,
        Or.inl hu, by rw [hz]; norm_num⟩
    exact s1.trans s2

private lemma isPathConnected_cyl (g : ℕ) (k : Fin (g + 1)) : IsPathConnected (cyl g k) := by
  refine ⟨cylPt g k, cylPt_mem g k, fun x hx => ?_⟩
  by_cases hk : k.val = 0
  · have hwall : ∀ u v z : ℝ, u ∈ Icc (0 : ℝ) (3 * (g : ℝ) + 1) → v ∈ Icc (0 : ℝ) 3 →
        (u = 0 ∨ u = 3 * (g : ℝ) + 1 ∨ v = 0 ∨ v = 3) → z ∈ Ioo (0 : ℝ) 1 →
        ∃ h : v3 u v z ∈ handlebody g ∧ OnBoundary g (v3 u v z),
          mkSurf u v z h.1 h.2 ∈ cyl g k := by
      intro u v z hu hv hbd hz
      have hhh : v3 u v z ∈ handlebody g := by
        rw [mem_handlebody_v3]
        refine ⟨hu, hv, Ioo_subset_Icc_self hz, fun i ⟨h0, h1⟩ => ?_⟩
        have hi0 : (0 : ℝ) ≤ (i.val : ℝ) := Nat.cast_nonneg _
        have hig : (i.val : ℝ) + 1 ≤ (g : ℝ) := by exact_mod_cast i.isLt
        rcases hbd with rfl | rfl | rfl | rfl <;> linarith [h0.1, h0.2, h1.1, h1.2]
      have hob : OnBoundary g (v3 u v z) := by
        rw [onBoundary_v3]
        rcases hbd with h | h | h | h
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
      refine ⟨⟨hhh, hob⟩, ?_⟩
      simp only [cyl, hk, ↓reduceDIte, mem_ofPred_eq, T_set, B_set, mem_inter_iff, mkSurf_0, mkSurf_1, mkSurf_2]
      exact ⟨⟨hz.1, hz.2⟩, hbd⟩
    have hx' : x.1.1 0 = 0 ∨ x.1.1 0 = 3 * (g : ℝ) + 1 ∨ x.1.1 1 = 0 ∨ x.1.1 1 = 3 := by
      simp only [cyl, hk, ↓reduceDIte, mem_ofPred_eq] at hx; exact hx.2
    have hpt0 : (cylPt g k).1.1 0 = 0 := by simp [cylPt, hk, basePt, mkSurf_0]
    have hpt1 : (cylPt g k).1.1 1 = 0 := by simp [cylPt, hk, basePt, mkSurf_1]
    have hpt2 : (cylPt g k).1.1 2 = 1 / 2 := by simp [cylPt, hk, basePt, mkSurf_2]
    exact (joinedIn_rect_bdy (by positivity) (by norm_num) hwall
      x.1.2.1 x.1.2.2.1 hx' ⟨(cyl_sub g k hx).1, (cyl_sub g k hx).2⟩ hpt0 hpt1 hpt2).symm
  · let i : Fin g := ⟨k.val - 1, by omega⟩
    have hwall : ∀ u v z : ℝ, u ∈ Icc (3 * (i.val : ℝ) + 1) (3 * (i.val : ℝ) + 2) →
        v ∈ Icc (1 : ℝ) 2 →
        (u = 3 * (i.val : ℝ) + 1 ∨ u = 3 * (i.val : ℝ) + 2 ∨ v = 1 ∨ v = 2) → z ∈ Ioo (0 : ℝ) 1 →
        ∃ h : v3 u v z ∈ handlebody g ∧ OnBoundary g (v3 u v z),
          mkSurf u v z h.1 h.2 ∈ cyl g k := by
      intro u v z hu hv hbd hz
      have hi0 : (0 : ℝ) ≤ (i.val : ℝ) := Nat.cast_nonneg _
      have hig : (i.val : ℝ) + 1 ≤ (g : ℝ) := by exact_mod_cast i.isLt
      have hhh : v3 u v z ∈ handlebody g := by
        rw [mem_handlebody_v3]
        refine ⟨⟨by linarith [hu.1], by linarith [hu.2]⟩,
          ⟨by linarith [hv.1], by linarith [hv.2]⟩, Ioo_subset_Icc_self hz, fun j ⟨h0, h1⟩ => ?_⟩
        by_cases hji : j = i
        · subst hji
          rcases hbd with rfl | rfl | rfl | rfl <;> linarith [h0.1, h0.2, h1.1, h1.2]
        · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hji) with hlt | hgt
          · have : (j.val : ℝ) + 1 ≤ (i.val : ℝ) := by exact_mod_cast hlt
            linarith [hu.1, h0.2]
          · have : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast hgt
            linarith [hu.2, h0.1]
      have hob : OnBoundary g (v3 u v z) :=
        onBoundary_v3.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, hu, hv⟩))))))
      refine ⟨⟨hhh, hob⟩, ?_⟩
      simp only [cyl, hk, ↓reduceDIte, mem_ofPred_eq, T_set, B_set, mem_inter_iff, mkSurf_0, mkSurf_1, mkSurf_2]
      exact ⟨⟨hz.1, hz.2⟩, hu, hv⟩
    have hx' : x.1.1 0 ∈ Icc (3 * (i.val : ℝ) + 1) (3 * (i.val : ℝ) + 2) ∧ x.1.1 1 ∈ Icc (1 : ℝ) 2 := by
      simp only [cyl, hk, ↓reduceDIte, mem_ofPred_eq] at hx; exact hx.2
    have hxb : x.1.1 0 = 3 * (i.val : ℝ) + 1 ∨ x.1.1 0 = 3 * (i.val : ℝ) + 2 ∨
        x.1.1 1 = 1 ∨ x.1.1 1 = 2 := by
      by_contra hnot; push Not at hnot
      exact x.1.2.2.2.2 i ⟨⟨lt_of_le_of_ne hx'.1.1 (Ne.symm hnot.1), lt_of_le_of_ne hx'.1.2 hnot.2.1⟩,
        ⟨lt_of_le_of_ne hx'.2.1 (Ne.symm hnot.2.2.1), lt_of_le_of_ne hx'.2.2 hnot.2.2.2⟩⟩
    have hcorner_h := (hwall (3 * (i.val : ℝ) + 1) 1 (1 / 2) ⟨le_rfl, by linarith⟩ ⟨le_rfl, by norm_num⟩
      (Or.inl rfl) ⟨by norm_num, by norm_num⟩).choose
    let corner : Surf g := mkSurf (3 * (i.val : ℝ) + 1) 1 (1 / 2) hcorner_h.1 hcorner_h.2
    have hj1 : JoinedIn (cyl g k) x corner :=
      joinedIn_rect_bdy (by linarith) (by norm_num) hwall hx'.1 hx'.2 hxb
        ⟨(cyl_sub g k hx).1, (cyl_sub g k hx).2⟩ rfl rfl rfl
    have hpt_in := cylPt_mem g k
    have hpt' : (cylPt g k).1.1 0 ∈ Icc (3 * (i.val : ℝ) + 1) (3 * (i.val : ℝ) + 2) ∧
        (cylPt g k).1.1 1 ∈ Icc (1 : ℝ) 2 := by
      simp only [cyl, hk, ↓reduceDIte, mem_ofPred_eq] at hpt_in; exact hpt_in.2
    have hptb : (cylPt g k).1.1 0 = 3 * (i.val : ℝ) + 1 ∨ (cylPt g k).1.1 0 = 3 * (i.val : ℝ) + 2 ∨
        (cylPt g k).1.1 1 = 1 ∨ (cylPt g k).1.1 1 = 2 :=
      Or.inr (Or.inr (Or.inl (by simp [cylPt, hk, mkSurf_1])))
    have hj2 : JoinedIn (cyl g k) (cylPt g k) corner :=
      joinedIn_rect_bdy (by linarith) (by norm_num) hwall hpt'.1 hpt'.2 hptb
        ⟨(cyl_sub g k hpt_in).1, (cyl_sub g k hpt_in).2⟩ rfl rfl rfl
    exact hj2.trans hj1.symm

/-! ### Part 5: Explicit Loops `α_i`, `β_i` and Piecewise-Linear Maps `f_i, h_i : Surf g → Circle1` -/

/-- Horizontal loop `α_i` on the top face `x₂ = 1` going once around hole `i`.
Parametrized at `basePt g` by connecting `basePt g` -> `(0, 0, 1)` -> `(3i+1, 1, 1)` ->
around `[3i+1, 3i+2] × [1, 2] × {1}` -> back to `basePt g`. -/
private def mkTopPt {g : ℕ} (a b : ℝ) (ha : a ∈ Icc 0 (3 * (g : ℝ) + 1)) (hb : b ∈ Icc (0 : ℝ) 3)
    (hh : ∀ j : Fin g, ¬ (a ∈ Ioo (3 * (j.val : ℝ) + 1) (3 * (j.val : ℝ) + 2) ∧ b ∈ Ioo (1 : ℝ) 2)) :
    Surf g :=
  mkSurf a b 1 (top_mem_surf ha hb hh).1 (top_mem_surf ha hb hh).2

private def topSeg {g : ℕ} {x y : Surf g} (hx2 : x.1.1 2 = 1) (hy2 : y.1.1 2 = 1)
    (hh : ∀ t : I, ∀ j : Fin g,
      ¬ ((1 - (t : ℝ)) * x.1.1 0 + (t : ℝ) * y.1.1 0 ∈ Ioo (3 * (j.val : ℝ) + 1) (3 * (j.val : ℝ) + 2) ∧
         (1 - (t : ℝ)) * x.1.1 1 + (t : ℝ) * y.1.1 1 ∈ Ioo (1 : ℝ) 2)) :
    Path x y :=
  segPath
    (fun t => by
      have ht0 := t.2.1; have ht1 := t.2.2
      have h2 : (1 - (t : ℝ)) * x.1.1 2 + (t : ℝ) * y.1.1 2 = 1 := by rw [hx2, hy2]; ring
      rw [h2]
      exact (top_mem_surf ⟨by nlinarith [x.1.2.1.1, y.1.2.1.1], by nlinarith [x.1.2.1.2, y.1.2.1.2]⟩
        ⟨by nlinarith [x.1.2.2.1.1, y.1.2.2.1.1], by nlinarith [x.1.2.2.1.2, y.1.2.2.1.2]⟩ (hh t)).1)
    (fun t => by
      rw [onBoundary_v3]
      have h2 : (1 - (t : ℝ)) * x.1.1 2 + (t : ℝ) * y.1.1 2 = 1 := by rw [hx2, hy2]; ring
      exact Or.inr (Or.inl h2))

private def botSeg {g : ℕ} {x y : Surf g} (hx2 : x.1.1 2 = 0) (hy2 : y.1.1 2 = 0)
    (hh : ∀ t : I, ∀ j : Fin g,
      ¬ ((1 - (t : ℝ)) * x.1.1 0 + (t : ℝ) * y.1.1 0 ∈ Ioo (3 * (j.val : ℝ) + 1) (3 * (j.val : ℝ) + 2) ∧
         (1 - (t : ℝ)) * x.1.1 1 + (t : ℝ) * y.1.1 1 ∈ Ioo (1 : ℝ) 2)) :
    Path x y :=
  segPath
    (fun t => by
      have ht0 := t.2.1; have ht1 := t.2.2
      have h2 : (1 - (t : ℝ)) * x.1.1 2 + (t : ℝ) * y.1.1 2 = 0 := by rw [hx2, hy2]; ring
      rw [h2]
      exact (bot_mem_surf ⟨by nlinarith [x.1.2.1.1, y.1.2.1.1], by nlinarith [x.1.2.1.2, y.1.2.1.2]⟩
        ⟨by nlinarith [x.1.2.2.1.1, y.1.2.2.1.1], by nlinarith [x.1.2.2.1.2, y.1.2.2.1.2]⟩ (hh t)).1)
    (fun t => by
      rw [onBoundary_v3]
      have h2 : (1 - (t : ℝ)) * x.1.1 2 + (t : ℝ) * y.1.1 2 = 0 := by rw [hx2, hy2]; ring
      exact Or.inl h2)

/-- Vertical segment along a fixed `(a, b)` that lies on a vertical wall. -/
private def vertSeg {g : ℕ} {x y : Surf g} (h0 : x.1.1 0 = y.1.1 0) (h1 : x.1.1 1 = y.1.1 1)
    (hwall : x.1.1 0 = 0 ∨ x.1.1 0 = 3 * (g : ℝ) + 1 ∨ x.1.1 1 = 0 ∨ x.1.1 1 = 3 ∨
      ∃ i : Fin g, x.1.1 0 ∈ Icc (3 * (i.val : ℝ) + 1) (3 * (i.val : ℝ) + 2) ∧ x.1.1 1 ∈ Icc (1 : ℝ) 2) :
    Path x y :=
  segPath
    (fun t => by
      rw [mem_handlebody_v3]
      have ht0 := t.2.1; have ht1 := t.2.2
      have ha : (1 - (t : ℝ)) * x.1.1 0 + (t : ℝ) * y.1.1 0 = x.1.1 0 := by rw [h0]; ring
      have hb : (1 - (t : ℝ)) * x.1.1 1 + (t : ℝ) * y.1.1 1 = x.1.1 1 := by rw [h1]; ring
      rw [ha, hb]
      exact ⟨x.1.2.1, x.1.2.2.1,
        ⟨by nlinarith [x.1.2.2.2.1.1, y.1.2.2.2.1.1], by nlinarith [x.1.2.2.2.1.2, y.1.2.2.2.1.2]⟩,
        x.1.2.2.2.2⟩)
    (fun t => by
      rw [onBoundary_v3]
      have ha : (1 - (t : ℝ)) * x.1.1 0 + (t : ℝ) * y.1.1 0 = x.1.1 0 := by rw [h0]; ring
      have hb : (1 - (t : ℝ)) * x.1.1 1 + (t : ℝ) * y.1.1 1 = x.1.1 1 := by rw [h1]; ring
      rcases hwall with h | h | h | h | ⟨i, hi0, hi1⟩
      · exact Or.inr (Or.inr (Or.inl (by rw [ha, h])))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (by rw [ha, h]))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [hb, h])))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [hb, h]))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, by rw [ha]; exact hi0, by rw [hb]; exact hi1⟩))))))

private def cornerPt (g : ℕ) (i : Fin g) (dx dy z : ℝ)
    (hdx : dx ∈ Icc (0 : ℝ) 1) (hdy : dy ∈ Icc (0 : ℝ) 1)
    (hbd : dx = 0 ∨ dx = 1 ∨ dy = 0 ∨ dy = 1) (hz : z ∈ Icc (0 : ℝ) 1) : Surf g :=
  mkSurf (3 * (i.val : ℝ) + 1 + dx) (1 + dy) z
    (by
      rw [mem_handlebody_v3]
      have hi0 : (0 : ℝ) ≤ (i.val : ℝ) := Nat.cast_nonneg _
      have hig : (i.val : ℝ) + 1 ≤ (g : ℝ) := by exact_mod_cast i.isLt
      refine ⟨⟨by linarith [hdx.1], by linarith [hdx.2]⟩,
        ⟨by linarith [hdy.1], by linarith [hdy.2]⟩, hz, fun j ⟨h0, h1⟩ => ?_⟩
      by_cases hji : j = i
      · subst hji
        rcases hbd with rfl | rfl | rfl | rfl <;> linarith [h0.1, h0.2, h1.1, h1.2]
      · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hji) with hlt | hgt
        · have : (j.val : ℝ) + 1 ≤ (i.val : ℝ) := by exact_mod_cast hlt
          linarith [hdx.1, h0.2]
        · have : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast hgt
          linarith [hdx.2, h0.1])
    (onBoundary_v3.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i,
      ⟨by linarith [hdx.1], by linarith [hdx.2]⟩,
      ⟨by linarith [hdy.1], by linarith [hdy.2]⟩⟩)))))))

/-- Free loop `αFree g i` around hole `i` at `z = 1` starting/ending at `(3i+1, 1, 1)`. -/
private def αStart (g : ℕ) (i : Fin g) : Surf g :=
  cornerPt g i 0 0 1 ⟨le_rfl, by norm_num⟩ ⟨le_rfl, by norm_num⟩ (Or.inl rfl) ⟨by norm_num, le_rfl⟩

private def α_p10 (g : ℕ) (i : Fin g) : Surf g :=
  cornerPt g i 1 0 1 ⟨by norm_num, le_rfl⟩ ⟨le_rfl, by norm_num⟩ (Or.inr (Or.inl rfl)) ⟨by norm_num, le_rfl⟩

private def α_p11 (g : ℕ) (i : Fin g) : Surf g :=
  cornerPt g i 1 1 1 ⟨by norm_num, le_rfl⟩ ⟨by norm_num, le_rfl⟩ (Or.inr (Or.inl rfl)) ⟨by norm_num, le_rfl⟩

private def α_p01 (g : ℕ) (i : Fin g) : Surf g :=
  cornerPt g i 0 1 1 ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (Or.inl rfl) ⟨by norm_num, le_rfl⟩

private def α_e1 (g : ℕ) (i : Fin g) : Path (αStart g i) (α_p10 g i) :=
  topSeg rfl rfl fun t _ ⟨_, h1⟩ => by
    have : (1 - (t : ℝ)) * (1 + 0) + (t : ℝ) * (1 + 0) = 1 := by ring
    change (1 - (t : ℝ)) * (1 + 0) + (t : ℝ) * (1 + 0) ∈ _ at h1
    linarith [h1.1]

private def α_e2 (g : ℕ) (i : Fin g) : Path (α_p10 g i) (α_p11 g i) :=
  topSeg rfl rfl fun t j ⟨h0, _⟩ => by
    have hx : (1 - (t : ℝ)) * (3 * (i.val : ℝ) + 1 + 1) + (t : ℝ) * (3 * (i.val : ℝ) + 1 + 1) =
        3 * (i.val : ℝ) + 2 := by ring
    change (1 - (t : ℝ)) * (3 * (i.val : ℝ) + 1 + 1) + (t : ℝ) * (3 * (i.val : ℝ) + 1 + 1) ∈ _ at h0
    rw [hx] at h0
    rcases lt_or_ge i.val j.val with hij | hji
    · have : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast hij
      linarith [h0.1]
    · have : (j.val : ℝ) ≤ (i.val : ℝ) := by exact_mod_cast hji
      linarith [h0.2]

private def α_e3 (g : ℕ) (i : Fin g) : Path (α_p11 g i) (α_p01 g i) :=
  topSeg rfl rfl fun t _ ⟨_, h1⟩ => by
    have : (1 - (t : ℝ)) * (1 + 1) + (t : ℝ) * (1 + 1) = 2 := by ring
    change (1 - (t : ℝ)) * (1 + 1) + (t : ℝ) * (1 + 1) ∈ _ at h1
    linarith [h1.2]

private def α_e4 (g : ℕ) (i : Fin g) : Path (α_p01 g i) (αStart g i) :=
  topSeg rfl rfl fun t j ⟨h0, _⟩ => by
    have hx : (1 - (t : ℝ)) * (3 * (i.val : ℝ) + 1 + 0) + (t : ℝ) * (3 * (i.val : ℝ) + 1 + 0) =
        3 * (i.val : ℝ) + 1 := by ring
    change (1 - (t : ℝ)) * (3 * (i.val : ℝ) + 1 + 0) + (t : ℝ) * (3 * (i.val : ℝ) + 1 + 0) ∈ _ at h0
    rw [hx] at h0
    rcases lt_or_ge j.val i.val with hji | hij
    · have : (j.val : ℝ) + 1 ≤ (i.val : ℝ) := by exact_mod_cast hji
      linarith [h0.2]
    · have : (i.val : ℝ) ≤ (j.val : ℝ) := by exact_mod_cast hij
      linarith [h0.1]

private def αFree (g : ℕ) (i : Fin g) : Path (αStart g i) (αStart g i) :=
  (((α_e1 g i).trans (α_e2 g i)).trans (α_e3 g i)).trans (α_e4 g i)

/-- Connector path from `basePt g = (0, 0, 1/2)` to `αStart g i = (3i+1, 1, 1)` staying in `T_front g`. -/
private def toαStart (g : ℕ) (i : Fin g) : Path (basePt g) (αStart g i) :=
  let p_a := topBase g
  let p_b : Surf g := mkTopPt (3 * (i.val : ℝ) + 1) 0
    ⟨by positivity, by have hlt : (i.val : ℝ) + 1 ≤ (g : ℝ) := by exact_mod_cast Nat.succ_le_of_lt i.isLt
                       linarith⟩
    ⟨le_rfl, by norm_num⟩
    (fun _ ⟨_, h1⟩ => by linarith [h1.1])
  let s1 : Path (basePt g) p_a := vertSeg rfl rfl (Or.inl rfl)
  let s2 : Path p_a p_b := topSeg rfl rfl fun t _ ⟨_, h1⟩ => by
    change (1 - (t : ℝ)) * 0 + (t : ℝ) * 0 ∈ _ at h1
    linarith [h1.1]
  let s3 : Path p_b (αStart g i) := topSeg rfl rfl fun t _ ⟨_, h1⟩ => by
    have ht0 := t.2.1; have ht1 := t.2.2
    change (1 - (t : ℝ)) * 0 + (t : ℝ) * (1 + 0) ∈ _ at h1
    linarith [h1.1]
  (s1.trans s2).trans s3

private def αLoop (g : ℕ) (i : Fin g) : Path (basePt g) (basePt g) :=
  ((toαStart g i).trans (αFree g i)).trans (toαStart g i).symm

/-- Vertical loop `βFree g i` at `x₀ = 3i + 3/2` threading hole `i` through `(3i+3/2, 0, 1/2)`. -/
private def βStart (g : ℕ) (i : Fin g) : Surf g :=
  mkSurf (3 * (i.val : ℝ) + 3 / 2) 0 (1 / 2)
    (mem_handlebody_v3.mpr (by
      have hi0 : (0 : ℝ) ≤ (i.val : ℝ) := Nat.cast_nonneg _
      have hig : (i.val : ℝ) + 1 ≤ (g : ℝ) := by exact_mod_cast i.isLt
      exact ⟨⟨by linarith, by linarith⟩, ⟨le_rfl, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
        fun _ ⟨_, h1⟩ => by linarith [h1.1]⟩))
    (onBoundary_v3.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))

private def β_q00 (g : ℕ) (i : Fin g) : Surf g :=
  have hi0 : (0 : ℝ) ≤ (i.val : ℝ) := Nat.cast_nonneg _
  have hig : (i.val : ℝ) + 1 ≤ (g : ℝ) := by exact_mod_cast i.isLt
  let x0 : ℝ := 3 * (i.val : ℝ) + 3 / 2
  have hx0 : x0 ∈ Icc 0 (3 * (g : ℝ) + 1) := ⟨by dsimp only [x0]; linarith, by dsimp only [x0]; linarith⟩
  mkSurf x0 0 0 (bot_mem_surf hx0 ⟨le_rfl, by norm_num⟩ fun _ ⟨_, h1⟩ => by linarith [h1.1]).1
    (bot_mem_surf hx0 ⟨le_rfl, by norm_num⟩ fun _ ⟨_, h1⟩ => by linarith [h1.1]).2

private def β_q01 (g : ℕ) (i : Fin g) : Surf g :=
  have hi0 : (0 : ℝ) ≤ (i.val : ℝ) := Nat.cast_nonneg _
  have hig : (i.val : ℝ) + 1 ≤ (g : ℝ) := by exact_mod_cast i.isLt
  let x0 : ℝ := 3 * (i.val : ℝ) + 3 / 2
  have hx0 : x0 ∈ Icc 0 (3 * (g : ℝ) + 1) := ⟨by dsimp only [x0]; linarith, by dsimp only [x0]; linarith⟩
  mkSurf x0 0 1 (top_mem_surf hx0 ⟨le_rfl, by norm_num⟩ fun _ ⟨_, h1⟩ => by linarith [h1.1]).1
    (top_mem_surf hx0 ⟨le_rfl, by norm_num⟩ fun _ ⟨_, h1⟩ => by linarith [h1.1]).2

private def β_q11 (g : ℕ) (i : Fin g) : Surf g :=
  have hi0 : (0 : ℝ) ≤ (i.val : ℝ) := Nat.cast_nonneg _
  have hig : (i.val : ℝ) + 1 ≤ (g : ℝ) := by exact_mod_cast i.isLt
  let x0 : ℝ := 3 * (i.val : ℝ) + 3 / 2
  have hx0 : x0 ∈ Icc 0 (3 * (g : ℝ) + 1) := ⟨by dsimp only [x0]; linarith, by dsimp only [x0]; linarith⟩
  mkSurf x0 1 1 (top_mem_surf hx0 ⟨by norm_num, by norm_num⟩ fun _ ⟨_, h1⟩ => by linarith [h1.1]).1
    (top_mem_surf hx0 ⟨by norm_num, by norm_num⟩ fun _ ⟨_, h1⟩ => by linarith [h1.1]).2

private def β_q10 (g : ℕ) (i : Fin g) : Surf g :=
  have hi0 : (0 : ℝ) ≤ (i.val : ℝ) := Nat.cast_nonneg _
  have hig : (i.val : ℝ) + 1 ≤ (g : ℝ) := by exact_mod_cast i.isLt
  let x0 : ℝ := 3 * (i.val : ℝ) + 3 / 2
  have hx0 : x0 ∈ Icc 0 (3 * (g : ℝ) + 1) := ⟨by dsimp only [x0]; linarith, by dsimp only [x0]; linarith⟩
  mkSurf x0 1 0 (bot_mem_surf hx0 ⟨by norm_num, by norm_num⟩ fun _ ⟨_, h1⟩ => by linarith [h1.1]).1
    (bot_mem_surf hx0 ⟨by norm_num, by norm_num⟩ fun _ ⟨_, h1⟩ => by linarith [h1.1]).2

private def β_e1 (g : ℕ) (i : Fin g) : Path (βStart g i) (β_q01 g i) :=
  vertSeg rfl rfl (Or.inr (Or.inr (Or.inl rfl)))

private def β_e2 (g : ℕ) (i : Fin g) : Path (β_q01 g i) (β_q11 g i) :=
  topSeg rfl rfl fun t _ ⟨_, h1⟩ => by
    have ht0 := t.2.1; have ht1 := t.2.2
    change (1 - (t : ℝ)) * 0 + (t : ℝ) * 1 ∈ _ at h1; linarith [h1.1]

private def β_e3 (g : ℕ) (i : Fin g) : Path (β_q11 g i) (β_q10 g i) :=
  vertSeg rfl rfl (Or.inr (Or.inr (Or.inr (Or.inr ⟨i,
    ⟨by change 3 * (i.val : ℝ) + 1 ≤ 3 * (i.val : ℝ) + 3 / 2; linarith,
     by change 3 * (i.val : ℝ) + 3 / 2 ≤ 3 * (i.val : ℝ) + 2; linarith⟩,
    ⟨le_rfl, by change (1 : ℝ) ≤ 2; norm_num⟩⟩))))

private def β_e4 (g : ℕ) (i : Fin g) : Path (β_q10 g i) (β_q00 g i) :=
  botSeg rfl rfl fun t _ ⟨_, h1⟩ => by
    have ht0 := t.2.1; have ht1 := t.2.2
    change (1 - (t : ℝ)) * 1 + (t : ℝ) * 0 ∈ _ at h1; linarith [h1.1]

private def β_e5 (g : ℕ) (i : Fin g) : Path (β_q00 g i) (βStart g i) :=
  vertSeg rfl rfl (Or.inr (Or.inr (Or.inl rfl)))

private def βFree (g : ℕ) (i : Fin g) : Path (βStart g i) (βStart g i) :=
  ((((β_e1 g i).trans (β_e2 g i)).trans (β_e3 g i)).trans (β_e4 g i)).trans (β_e5 g i)

private def toβStart (g : ℕ) (i : Fin g) : Path (basePt g) (βStart g i) :=
  segPath
    (fun t => by
      rw [mem_handlebody_v3]
      have ht0 := t.2.1; have ht1 := t.2.2
      have hi0 : (0 : ℝ) ≤ (i.val : ℝ) := Nat.cast_nonneg _
      have hig : (i.val : ℝ) + 1 ≤ (g : ℝ) := by exact_mod_cast i.isLt
      have h1 : (1 - (t : ℝ)) * (basePt g).1.1 1 + (t : ℝ) * (βStart g i).1.1 1 = 0 := by
        simp [basePt, βStart, mkSurf_1]
      have h2 : (1 - (t : ℝ)) * (basePt g).1.1 2 + (t : ℝ) * (βStart g i).1.1 2 = 1 / 2 := by
        simp [basePt, βStart, mkSurf_2]; ring
      rw [h1, h2]
      refine ⟨⟨?_, ?_⟩, ⟨le_rfl, by norm_num⟩, ⟨by norm_num, by norm_num⟩, fun _ ⟨_, hy⟩ => by linarith [hy.1]⟩
      · simp [basePt, βStart, mkSurf_0]; nlinarith
      · simp [basePt, βStart, mkSurf_0]; nlinarith)
    (fun t => onBoundary_v3.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp [basePt, βStart, mkSurf_1])))))))

private def βLoop (g : ℕ) (i : Fin g) : Path (basePt g) (basePt g) :=
  ((toβStart g i).trans (βFree g i)).trans (toβStart g i).symm

/-! ### Part 6: Surjectivity via Explicit Piecewise-Linear Maps to `AddCircle (1 : ℝ)` -/

private lemma circle_coe_add_int (r : ℝ) (n : ℤ) :
    ((r + (n : ℝ) : ℝ) : Circle1) = (r : Circle1) := by
  rw [QuotientAddGroup.mk_add]
  have hn0 : ((n : ℝ) : Circle1) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.mem_zmultiples_iff.mpr ⟨n, by simp⟩)
  rw [hn0, add_zero]

private lemma monodromy_add_int {x y : Circle1}
    (γ : Path.Homotopic.Quotient x y)
    (e : ((↑) : ℝ → Circle1) ⁻¹' {x}) (n : ℤ) :
    let cov := AddCircle.isCoveringMap_coe (1 : ℝ)
    let e' : ((↑) : ℝ → Circle1) ⁻¹' {x} := ⟨e.1 + (n : ℝ), by
      change ((e.1 + (n : ℝ) : ℝ) : Circle1) = x; rw [circle_coe_add_int]; exact e.2⟩
    (cov.monodromy γ e').1 = (cov.monodromy γ e).1 + (n : ℝ) := by
  intro cov e'
  let ey := cov.monodromy γ e
  let ey' : ((↑) : ℝ → Circle1) ⁻¹' {y} := ⟨ey.1 + (n : ℝ), by
    change ((ey.1 + (n : ℝ) : ℝ) : Circle1) = y; rw [circle_coe_add_int]; exact ey.2⟩
  let shift : C(ℝ, ℝ) := ⟨fun t => t + (n : ℝ), continuous_id.add continuous_const⟩
  let Γ : Path.Homotopic.Quotient e.1 ey.1 := cov.liftPathQuotient γ e
  let Γ' : Path.Homotopic.Quotient e'.1 ey'.1 := Γ.map shift
  let pMap : C(ℝ, Circle1) := ⟨((↑) : ℝ → Circle1), cov.continuous⟩
  have hmap : Γ'.map pMap = γ.cast e'.2 ey'.2 := by
    rw [← Path.Homotopic.Quotient.map_comp]
    have hstep : Γ.map (pMap.comp shift) =
        (Γ.map pMap).cast (circle_coe_add_int e.1 n) (circle_coe_add_int ey.1 n) := by
      induction Γ using Path.Homotopic.Quotient.ind with | mk q =>
      rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_map,
        ← Path.Homotopic.Quotient.mk_cast]
      congr 1; apply Path.ext; funext t; exact circle_coe_add_int (q t) n
    rw [hstep]
    have hlift_eq : Γ.map pMap = γ.cast e.2 ey.2 := cov.map_liftPathQuotient γ e
    rw [hlift_eq]
    induction γ using Path.Homotopic.Quotient.ind with | mk q =>
    change Path.Homotopic.Quotient.mk ((q.cast e.2 ey.2).cast _ _) =
      Path.Homotopic.Quotient.mk (q.cast e'.2 ey'.2)
    congr 1
  have heq : cov.monodromy γ e' = ey' := cov.monodromy_eq_of_map_eq Γ' hmap
  exact congrArg Subtype.val heq

private lemma windingInt_mem (x : Circle1) (e : ((↑) : ℝ → Circle1) ⁻¹' {x})
    (γ : FundamentalGroup Circle1 x) :
    ((AddCircle.isCoveringMap_coe (1 : ℝ)).monodromy γ e).1 - e.1 ∈ AddSubgroup.zmultiples (1 : ℝ) := by
  have hq : QuotientAddGroup.mk (((AddCircle.isCoveringMap_coe (1 : ℝ)).monodromy γ e).1 - e.1) = (0 : Circle1) := by
    rw [QuotientAddGroup.mk_sub, sub_eq_zero]
    exact ((AddCircle.isCoveringMap_coe (1 : ℝ)).monodromy γ e).2.trans e.2.symm
  exact (QuotientAddGroup.eq_zero_iff _).mp hq

private noncomputable def windingInt (x : Circle1) (e : ((↑) : ℝ → Circle1) ⁻¹' {x})
    (γ : FundamentalGroup Circle1 x) : ℤ :=
  (AddSubgroup.mem_zmultiples_iff.mp (windingInt_mem x e γ)).choose

private lemma windingInt_spec (x : Circle1) (e : ((↑) : ℝ → Circle1) ⁻¹' {x})
    (γ : FundamentalGroup Circle1 x) :
    (windingInt x e γ : ℝ) = ((AddCircle.isCoveringMap_coe (1 : ℝ)).monodromy γ e).1 - e.1 := by
  have hs := (AddSubgroup.mem_zmultiples_iff.mp (windingInt_mem x e γ)).choose_spec
  simpa only [windingInt, zsmul_eq_mul, mul_one] using hs

private noncomputable def circleHom (g : ℕ) (f : C(Surf g, Circle1)) :
    FundamentalGroup (Surf g) (basePt g) →* G2 :=
  let x := f (basePt g)
  let e : ((↑) : ℝ → Circle1) ⁻¹' {x} := ⟨Quotient.out x, Quotient.out_eq x⟩
  let toG2 : FundamentalGroup Circle1 x →* G2 :=
    { toFun := fun γ => Multiplicative.ofAdd (windingInt x e γ : ZMod 2)
      map_one' := by
        have h0 : windingInt x e 1 = 0 := by
          have hs := windingInt_spec x e 1
          change (windingInt x e 1 : ℝ) =
            ((AddCircle.isCoveringMap_coe (1 : ℝ)).monodromy (Path.Homotopic.Quotient.refl x) e).1 - e.1 at hs
          rw [(AddCircle.isCoveringMap_coe (1 : ℝ)).monodromy_refl] at hs
          simp only [id_eq, sub_self] at hs
          exact_mod_cast hs
        rw [h0]; rfl
      map_mul' := fun γ₁ γ₂ => by
        let cov := AddCircle.isCoveringMap_coe (1 : ℝ)
        have h1 := windingInt_spec x e γ₁
        have h2 := windingInt_spec x e γ₂
        have h12 := windingInt_spec x e (γ₁ * γ₂)
        have hm : cov.monodromy (γ₁ * γ₂) e = cov.monodromy γ₁ (cov.monodromy γ₂ e) :=
          cov.monodromy_trans_apply γ₂ γ₁ e
        have he2 : cov.monodromy γ₂ e = ⟨e.1 + (windingInt x e γ₂ : ℝ), by
            change ((e.1 + (windingInt x e γ₂ : ℝ) : ℝ) : Circle1) = x
            rw [circle_coe_add_int]; exact e.2⟩ := by
          apply Subtype.ext; dsimp only; linarith
        have hshift := monodromy_add_int γ₁ e (windingInt x e γ₂)
        have hval : (cov.monodromy (γ₁ * γ₂) e).1 = (cov.monodromy γ₁ e).1 + (windingInt x e γ₂ : ℝ) := by
          rw [hm, he2]; exact hshift
        have hreal : (windingInt x e (γ₁ * γ₂) : ℝ) = (windingInt x e γ₁ : ℝ) + (windingInt x e γ₂ : ℝ) := by
          linarith
        have hz : windingInt x e (γ₁ * γ₂) = windingInt x e γ₁ + windingInt x e γ₂ := by
          exact_mod_cast hreal
        rw [hz, Int.cast_add, ofAdd_add] }
  toG2.comp (FundamentalGroup.mapOfEq f rfl)

/-- Key evaluation lemma: if `f ∘ γ` lifts to a continuous path `L : I → ℝ` with `L 1 - L 0 = n`,
then `circleHom g f ⟦γ⟧ = Multiplicative.ofAdd (n : ZMod 2)`. -/
private lemma circleHom_eval_of_lift (g : ℕ) (f : C(Surf g, Circle1))
    (γ : Path (basePt g) (basePt g)) (L : C(I, ℝ)) (n : ℤ)
    (hlift : ∀ t : I, (L t : Circle1) = f (γ t)) (hdiff : L 1 - L 0 = (n : ℝ)) :
    circleHom g f ⟦γ⟧ = Multiplicative.ofAdd (n : ZMod 2) := by
  let x := f (basePt g)
  let cov := AddCircle.isCoveringMap_coe (1 : ℝ)
  let baseLift : ((↑) : ℝ → Circle1) ⁻¹' {x} := ⟨Quotient.out x, Quotient.out_eq x⟩
  have hbase_eq : (L 0 : Circle1) = (baseLift.1 : Circle1) := by
    rw [hlift 0, γ.source, baseLift.2]
  have hshift_zero : ((baseLift.1 - L 0 : ℝ) : Circle1) = 0 := by
    rw [QuotientAddGroup.mk_sub, sub_eq_zero]; exact hbase_eq.symm
  let L' : Path baseLift.1 (baseLift.1 + (n : ℝ)) :=
    { toFun := fun t => L t + (baseLift.1 - L 0)
      continuous_toFun := L.continuous.add continuous_const
      source' := by ring
      target' := by linarith }
  let ey : ((↑) : ℝ → Circle1) ⁻¹' {x} := ⟨baseLift.1 + (n : ℝ), by
    change ((baseLift.1 + (n : ℝ) : ℝ) : Circle1) = x
    rw [circle_coe_add_int]; exact baseLift.2⟩
  let pMap : C(ℝ, Circle1) := ⟨((↑) : ℝ → Circle1), cov.continuous⟩
  have hL'_map : (Path.Homotopic.Quotient.mk L').map pMap =
      ((Path.Homotopic.Quotient.mk γ).map f).cast baseLift.2 ey.2 := by
    rw [← Path.Homotopic.Quotient.mk_map L' pMap, ← Path.Homotopic.Quotient.mk_map γ f]
    have hcast_eq : (Path.Homotopic.Quotient.mk (γ.map f.continuous)).cast baseLift.2 ey.2 =
        Path.Homotopic.Quotient.mk ((γ.map f.continuous).cast baseLift.2 ey.2) := rfl
    rw [hcast_eq]
    congr 1; apply Path.ext; funext t
    change ((L t + (baseLift.1 - L 0) : ℝ) : Circle1) = f (γ t)
    rw [QuotientAddGroup.mk_add, hlift t, hshift_zero, add_zero]
  have hmono : cov.monodromy ((Path.Homotopic.Quotient.mk γ).map f) baseLift = ey :=
    cov.monodromy_eq_of_map_eq (Path.Homotopic.Quotient.mk L') hL'_map
  have hmap : FundamentalGroup.mapOfEq f rfl (Path.Homotopic.Quotient.mk γ) =
      (Path.Homotopic.Quotient.mk γ).map f := by
    have h1 := FundamentalGroup.mapOfEq_apply f rfl (Path.Homotopic.Quotient.mk γ)
    rw [Path.Homotopic.Quotient.cast_rfl_rfl] at h1
    exact h1
  change Multiplicative.ofAdd (windingInt x baseLift (FundamentalGroup.mapOfEq f rfl (Path.Homotopic.Quotient.mk γ)) : ZMod 2) = _
  have hw : windingInt x baseLift (FundamentalGroup.mapOfEq f rfl (Path.Homotopic.Quotient.mk γ)) = n := by
    have hs := windingInt_spec x baseLift (FundamentalGroup.mapOfEq f rfl (Path.Homotopic.Quotient.mk γ))
    change (windingInt x baseLift (FundamentalGroup.mapOfEq f rfl (Path.Homotopic.Quotient.mk γ)) : ℝ) =
      (cov.monodromy (FundamentalGroup.mapOfEq f rfl (Path.Homotopic.Quotient.mk γ)) baseLift).1 - baseLift.1 at hs
    have hmono' : cov.monodromy (FundamentalGroup.mapOfEq f rfl (Path.Homotopic.Quotient.mk γ)) baseLift = ey := by
      rw [hmap]; exact hmono
    rw [hmono'] at hs
    have : (windingInt x baseLift (FundamentalGroup.mapOfEq f rfl (Path.Homotopic.Quotient.mk γ)) : ℝ) = (n : ℝ) := by
      dsimp only [ey] at hs; linarith
    exact_mod_cast this
  rw [hw]

/-- Helper for evaluating `circleHom` on a conjugated loop `r * γ * r⁻¹`: just lift `f ∘ γ`! -/
private lemma circleHom_eval_conj (g : ℕ) (f : C(Surf g, Circle1)) {p : Surf g}
    (r : Path (basePt g) p) (γ : Path p p) (L : C(I, ℝ)) (n : ℤ)
    (hlift : ∀ t : I, (L t : Circle1) = f (γ t)) (hdiff : L 1 - L 0 = (n : ℝ)) :
    circleHom g f ⟦(r.trans γ).trans r.symm⟧ = Multiplicative.ofAdd (n : ZMod 2) := by
  let cov := AddCircle.isCoveringMap_coe (1 : ℝ)
  let R : C(I, ℝ) := cov.liftPath (r.map f.continuous) (Quotient.out (f (basePt g)))
    (by simp [Quotient.out_eq])
  have hR_lift : ∀ t : I, (R t : Circle1) = f (r t) := fun t =>
    congrFun (cov.liftPath_lifts (r.map f.continuous) (Quotient.out (f (basePt g)))
      (by simp [Quotient.out_eq])) t
  have hR1_eq : (R 1 : Circle1) = (L 0 : Circle1) := by
    rw [hR_lift 1, r.target, hlift 0, γ.source]
  have hshift_zero : ((R 1 - L 0 : ℝ) : Circle1) = 0 := by
    rw [QuotientAddGroup.mk_sub, sub_eq_zero]; exact hR1_eq
  let L_path : Path (R 1) (R 1 + (n : ℝ)) :=
    { toFun := fun t => L t + (R 1 - L 0)
      continuous_toFun := L.continuous.add continuous_const
      source' := by ring
      target' := by linarith }
  let R_path : Path (R 0) (R 1) := ⟨R, rfl, rfl⟩
  let R_shift : Path (R 1 + (n : ℝ)) (R 0 + (n : ℝ)) :=
    { toFun := fun t => R (unitInterval.symm t) + (n : ℝ)
      continuous_toFun := (R.continuous.comp unitInterval.continuous_symm).add continuous_const
      source' := by simp
      target' := by simp }
  let full : Path (R 0) (R 0 + (n : ℝ)) := (R_path.trans L_path).trans R_shift
  apply circleHom_eval_of_lift g f ((r.trans γ).trans r.symm) full n
  · intro t
    change (((R_path.trans L_path).trans R_shift) t : Circle1) = f (((r.trans γ).trans r.symm) t)
    rw [Path.trans_apply, Path.trans_apply]
    split_ifs with h1
    · rw [Path.trans_apply, Path.trans_apply]
      split_ifs with h2
      · exact hR_lift _
      · change ((L _ + (R 1 - L 0) : ℝ) : Circle1) = f (γ _)
        rw [QuotientAddGroup.mk_add, hlift _, hshift_zero, add_zero]
    · change ((R _ + (n : ℝ) : ℝ) : Circle1) = f (r _)
      rw [circle_coe_add_int, hR_lift _]
  · change full 1 - full 0 = (n : ℝ)
    rw [full.target, full.source]; ring

/-- First family of `g` continuous maps `f_i : Surf g → AddCircle 1` detecting `α_i`:
supported on the front bridge `U_i = {x₀ ∈ [3i+1, 3i+2], x₁ ∈ [0, 1]}`. -/
private noncomputable def mapFFun (g : ℕ) (i : Fin g) (x : Surf g) : Circle1 :=
  if x.1.1 0 ∈ Icc (3 * (i.val : ℝ) + 1) (3 * (i.val : ℝ) + 2) ∧ x.1.1 1 ≤ 1 then
    ((x.1.1 0 - (3 * (i.val : ℝ) + 1) : ℝ) : Circle1)
  else (0 : Circle1)

private noncomputable def mapF (g : ℕ) (i : Fin g) : C(Surf g, Circle1) :=
  ⟨mapFFun g i, by
    let A : Set (Surf g) := {x | x.1.1 0 ∈ Icc (3 * (i.val : ℝ) + 1) (3 * (i.val : ℝ) + 2) ∧ x.1.1 1 ≤ 1}
    let B : Set (Surf g) := {x | x.1.1 0 ≤ 3 * (i.val : ℝ) + 1 ∨ 3 * (i.val : ℝ) + 2 ≤ x.1.1 0 ∨ 2 ≤ x.1.1 1}
    have hA_closed : IsClosed A :=
      (isClosed_Icc.preimage (coord_continuous 0)).inter (isClosed_le (coord_continuous 1) continuous_const)
    have hB_closed : IsClosed B :=
      (isClosed_le (coord_continuous 0) continuous_const).union
        ((isClosed_le continuous_const (coord_continuous 0)).union
          (isClosed_le continuous_const (coord_continuous 1)))
    have hcov : ∀ x : Surf g, x ∈ A ∨ x ∈ B := by
      intro x
      by_cases h0a : x.1.1 0 ≤ 3 * (i.val : ℝ) + 1
      · exact Or.inr (Or.inl h0a)
      · by_cases h0b : 3 * (i.val : ℝ) + 2 ≤ x.1.1 0
        · exact Or.inr (Or.inr (Or.inl h0b))
        · push Not at h0a h0b
          by_cases h1 : x.1.1 1 ≤ 1
          · exact Or.inl ⟨⟨h0a.le, h0b.le⟩, h1⟩
          · push Not at h1
            have h2 : 2 ≤ x.1.1 1 := by
              by_contra hlt; push Not at hlt
              exact x.1.2.2.2.2 i ⟨⟨h0a, h0b⟩, ⟨h1, hlt⟩⟩
            exact Or.inr (Or.inr (Or.inr h2))
    have hA_cont : ContinuousOn (mapFFun g i) A := by
      have h1 : Continuous (fun x : Surf g => ((x.1.1 0 - (3 * (i.val : ℝ) + 1) : ℝ) : Circle1)) :=
        QuotientAddGroup.continuous_mk.comp ((coord_continuous 0).sub continuous_const)
      exact (h1.continuousOn (s := A)).congr fun x hx => if_pos hx
    have hB_cont : ContinuousOn (mapFFun g i) B := by
      refine (continuousOn_const (c := (0 : Circle1)) (s := B)).congr fun x hx => ?_
      dsimp only [mapFFun]
      split_ifs with hA
      · rcases hx with h0a | h0b | h2
        · have heq : x.1.1 0 = 3 * (i.val : ℝ) + 1 := le_antisymm h0a hA.1.1
          rw [heq, sub_self]; rfl
        · have heq : x.1.1 0 = 3 * (i.val : ℝ) + 2 := le_antisymm hA.1.2 h0b
          have hsub : x.1.1 0 - (3 * (i.val : ℝ) + 1) = 1 := by linarith
          rw [hsub]
          exact (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.mem_zmultiples_iff.mpr ⟨1, by simp⟩)
        · linarith [hA.2]
      · rfl
    have huniv : A ∪ B = univ := eq_univ_of_forall hcov
    exact continuousOn_univ.mp (huniv ▸ hA_cont.union_of_isClosed hB_cont hA_closed hB_closed)⟩

private lemma mapF_apply (g : ℕ) (i : Fin g) (x : Surf g) :
    mapF g i x = if x.1.1 0 ∈ Icc (3 * (i.val : ℝ) + 1) (3 * (i.val : ℝ) + 2) ∧ x.1.1 1 ≤ 1 then
      ((x.1.1 0 - (3 * (i.val : ℝ) + 1) : ℝ) : Circle1) else (0 : Circle1) := rfl

/-- Second family of `g` continuous maps `h_i : Surf g → AddCircle 1` detecting `β_i`:
supported on the inner hole wall `W_i = {x₀ ∈ [3i+1, 3i+2], x₁ ∈ [1, 2]}`. -/
private noncomputable def mapHFun (g : ℕ) (i : Fin g) (x : Surf g) : Circle1 :=
  if x.1.1 0 ∈ Icc (3 * (i.val : ℝ) + 1) (3 * (i.val : ℝ) + 2) ∧ x.1.1 1 ∈ Icc (1 : ℝ) 2 then
    ((x.1.1 2 : ℝ) : Circle1)
  else (0 : Circle1)

private noncomputable def mapH (g : ℕ) (i : Fin g) : C(Surf g, Circle1) :=
  ⟨mapHFun g i, by
    let A : Set (Surf g) := {x | x.1.1 0 ∈ Icc (3 * (i.val : ℝ) + 1) (3 * (i.val : ℝ) + 2) ∧ x.1.1 1 ∈ Icc (1 : ℝ) 2}
    let B : Set (Surf g) := {x | x.1.1 2 = 0 ∨ x.1.1 2 = 1 ∨
      x.1.1 0 = 0 ∨ x.1.1 0 = 3 * (g : ℝ) + 1 ∨ x.1.1 1 = 0 ∨ x.1.1 1 = 3 ∨
      ∃ j : Fin g, j ≠ i ∧ x.1.1 0 ∈ Icc (3 * (j.val : ℝ) + 1) (3 * (j.val : ℝ) + 2) ∧ x.1.1 1 ∈ Icc (1 : ℝ) 2}
    have hA_closed : IsClosed A :=
      (isClosed_Icc.preimage (coord_continuous 0)).inter (isClosed_Icc.preimage (coord_continuous 1))
    have hB_closed : IsClosed B := by
      have h1 : B = ({x : Surf g | x.1.1 2 = 0} ∪ {x | x.1.1 2 = 1} ∪
          {x | x.1.1 0 = 0} ∪ {x | x.1.1 0 = 3 * (g : ℝ) + 1} ∪
          {x | x.1.1 1 = 0} ∪ {x | x.1.1 1 = 3}) ∪
          ⋃ j ∈ ({j : Fin g | j ≠ i} : Set (Fin g)),
            {x : Surf g | x.1.1 0 ∈ Icc (3 * (j.val : ℝ) + 1) (3 * (j.val : ℝ) + 2) ∧ x.1.1 1 ∈ Icc (1 : ℝ) 2} := by
        ext x; simp only [B, mem_ofPred_eq, mem_union, mem_iUnion]; tauto
      rw [h1]
      refine ((((((isClosed_eq (coord_continuous 2) continuous_const).union
        (isClosed_eq (coord_continuous 2) continuous_const)).union
        (isClosed_eq (coord_continuous 0) continuous_const)).union
        (isClosed_eq (coord_continuous 0) continuous_const)).union
        (isClosed_eq (coord_continuous 1) continuous_const)).union
        (isClosed_eq (coord_continuous 1) continuous_const)).union ?_
      exact (Set.toFinite _).isClosed_biUnion fun j _ =>
        (isClosed_Icc.preimage (coord_continuous 0)).inter (isClosed_Icc.preimage (coord_continuous 1))
    have hcov : ∀ x : Surf g, x ∈ A ∨ x ∈ B := by
      intro x
      rcases (mem_handlebodyBoundary_iff g x.1).mp x.2 with h | h | h | h | h | h | ⟨j, h0, h1⟩
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
      · by_cases hji : j = i
        · subst hji; exact Or.inl ⟨h0, h1⟩
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨j, hji, h0, h1⟩))))))
    have hA_cont : ContinuousOn (mapHFun g i) A :=
      ((QuotientAddGroup.continuous_mk.comp (coord_continuous 2)).continuousOn (s := A)).congr fun x hx => if_pos hx
    have hB_cont : ContinuousOn (mapHFun g i) B := by
      refine (continuousOn_const (c := (0 : Circle1)) (s := B)).congr fun x hx => ?_
      dsimp only [mapHFun]
      split_ifs with hA
      · have hi0 : (0 : ℝ) ≤ (i.val : ℝ) := Nat.cast_nonneg _
        have hig : (i.val : ℝ) + 1 ≤ (g : ℝ) := by exact_mod_cast i.isLt
        rcases hx with h20 | h21 | h00 | h0g | h10 | h13 | ⟨j, hji, hj0, _⟩
        · rw [h20]; rfl
        · rw [h21]
          exact (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.mem_zmultiples_iff.mpr ⟨1, by simp⟩)
        · linarith [hA.1.1]
        · linarith [hA.1.2]
        · linarith [hA.2.1]
        · linarith [hA.2.2]
        · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hji) with hlt | hgt
          · have : (j.val : ℝ) + 1 ≤ (i.val : ℝ) := by exact_mod_cast hlt
            linarith [hA.1.1, hj0.2]
          · have : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast hgt
            linarith [hA.1.2, hj0.1]
      · rfl
    have huniv : A ∪ B = univ := eq_univ_of_forall hcov
    exact continuousOn_univ.mp (huniv ▸ hA_cont.union_of_isClosed hB_cont hA_closed hB_closed)⟩

private lemma mapH_apply (g : ℕ) (i : Fin g) (x : Surf g) :
    mapH g i x = if x.1.1 0 ∈ Icc (3 * (i.val : ℝ) + 1) (3 * (i.val : ℝ) + 2) ∧ x.1.1 1 ∈ Icc (1 : ℝ) 2 then
      ((x.1.1 2 : ℝ) : Circle1) else (0 : Circle1) := rfl

/-! ### Part 7: Evaluating `circleHom (mapF i)` and `circleHom (mapH i)` on `αLoop j` and `βLoop j` -/

private lemma mapF_on_α (g : ℕ) (i j : Fin g) :
    circleHom g (mapF g i) ⟦αLoop g j⟧ = if i = j then Multiplicative.ofAdd (1 : ZMod 2) else 1 := by
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl]
    let L : C(I, ℝ) := ⟨fun t => if (t : ℝ) ≤ 1 / 8 then 8 * (t : ℝ) else 1,
      Continuous.if_le (by fun_prop) continuous_const continuous_subtype_val continuous_const
        (fun t ht => by norm_num [ht])⟩
    have h10 : ((1 : ℝ) : Circle1) = 0 :=
      (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.mem_zmultiples_iff.mpr ⟨1, by simp⟩)
    have hlift : ∀ t : I, (L t : Circle1) = mapF g i (αFree g i t) := by
      intro t
      have ht0 := t.2.1; have ht1 := t.2.2
      dsimp only [αFree, L, ContinuousMap.coe_mk]
      by_cases h1 : (t : ℝ) ≤ 1 / 2
      · rw [Path.trans_apply, dif_pos h1]
        by_cases h2 : 2 * (t : ℝ) ≤ 1 / 2
        · rw [Path.trans_apply, dif_pos h2]
          by_cases h3 : 2 * (2 * (t : ℝ)) ≤ 1 / 2
          · rw [Path.trans_apply, dif_pos h3, mapF_apply]
            have ht8 : (t : ℝ) ≤ 1 / 8 := by linarith
            rw [if_pos ht8]
            have hx0 : ∀ s : I, (α_e1 g i s).1.1 0 = 3 * (i.val : ℝ) + 1 + (s : ℝ) := fun s => by
              change (1 - (s : ℝ)) * (3 * (i.val : ℝ) + 1 + 0) +
                (s : ℝ) * (3 * (i.val : ℝ) + 1 + 1) = _; ring
            have hx1 : ∀ s : I, (α_e1 g i s).1.1 1 = 1 := fun s => by
              change (1 - (s : ℝ)) * (1 + 0) + (s : ℝ) * (1 + 0) = 1; ring
            rw [hx0, hx1]
            dsimp only
            rw [if_pos ⟨⟨by linarith, by linarith⟩, le_rfl⟩]
            congr 1; ring
          · rw [Path.trans_apply, dif_neg h3, mapF_apply]
            have ht8 : ¬ (t : ℝ) ≤ 1 / 8 := by linarith
            rw [if_neg ht8, h10]
            have hx0 : ∀ s : I, (α_e2 g i s).1.1 0 = 3 * (i.val : ℝ) + 2 := fun s => by
              change (1 - (s : ℝ)) * (3 * (i.val : ℝ) + 1 + 1) +
                (s : ℝ) * (3 * (i.val : ℝ) + 1 + 1) = _; ring
            rw [hx0]
            split_ifs
            · have : 3 * (i.val : ℝ) + 2 - (3 * (i.val : ℝ) + 1) = 1 := by ring
              rw [this, h10]
            · rfl
        · rw [Path.trans_apply, dif_neg h2, mapF_apply]
          have ht8 : ¬ (t : ℝ) ≤ 1 / 8 := by linarith
          rw [if_neg ht8, h10]
          have hx1 : ∀ s : I, (α_e3 g i s).1.1 1 = 2 := fun s => by
            change (1 - (s : ℝ)) * (1 + 1) + (s : ℝ) * (1 + 1) = 2; ring
          rw [hx1]
          split_ifs with hA
          · exfalso; linarith [hA.2]
          · rfl
      · rw [Path.trans_apply, dif_neg h1, mapF_apply]
        have ht8 : ¬ (t : ℝ) ≤ 1 / 8 := by linarith
        rw [if_neg ht8, h10]
        have hx0 : ∀ s : I, (α_e4 g i s).1.1 0 = 3 * (i.val : ℝ) + 1 := fun s => by
          change (1 - (s : ℝ)) * (3 * (i.val : ℝ) + 1 + 0) +
            (s : ℝ) * (3 * (i.val : ℝ) + 1 + 0) = _; ring
        rw [hx0]
        split_ifs
        · rw [sub_self]; rfl
        · rfl
    have hdiff : L 1 - L 0 = ((1 : ℤ) : ℝ) := by simp [L]; norm_num
    exact circleHom_eval_conj g (mapF g i) (toαStart g i) (αFree g i) L 1 hlift hdiff
  · rw [if_neg hij]
    let L : C(I, ℝ) := ContinuousMap.const I 0
    have hlift : ∀ t : I, (L t : Circle1) = mapF g i (αFree g j t) := by
      intro t
      have hsep : (j.val : ℝ) + 1 ≤ (i.val : ℝ) ∨ (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
        · exact Or.inr (by exact_mod_cast hlt)
        · exact Or.inl (by exact_mod_cast hgt)
      have hx0 : ∀ s : I, (αFree g j s).1.1 0 ∈ Icc (3 * (j.val : ℝ) + 1) (3 * (j.val : ℝ) + 2) := by
        let P : Surf g → Prop := fun x => x.1.1 0 ∈ Icc (3 * (j.val : ℝ) + 1) (3 * (j.val : ℝ) + 2)
        change ∀ s, P (αFree g j s)
        dsimp only [αFree]
        apply forall_trans
        · apply forall_trans
          · apply forall_trans
            · intro s; have h0 := s.2.1; have h1 := s.2.2
              change (1 - (s : ℝ)) * (3 * (j.val : ℝ) + 1 + 0) + (s : ℝ) * (3 * (j.val : ℝ) + 1 + 1) ∈ _
              exact ⟨by nlinarith, by nlinarith⟩
            · intro s; change (1 - (s : ℝ)) * (3 * (j.val : ℝ) + 1 + 1) + (s : ℝ) * (3 * (j.val : ℝ) + 1 + 1) ∈ _
              exact ⟨by linarith, by linarith⟩
          · intro s; have h0 := s.2.1; have h1 := s.2.2
            change (1 - (s : ℝ)) * (3 * (j.val : ℝ) + 1 + 1) + (s : ℝ) * (3 * (j.val : ℝ) + 1 + 0) ∈ _
            exact ⟨by nlinarith, by nlinarith⟩
        · intro s; change (1 - (s : ℝ)) * (3 * (j.val : ℝ) + 1 + 0) + (s : ℝ) * (3 * (j.val : ℝ) + 1 + 0) ∈ _
          exact ⟨by linarith, by linarith⟩
      have hnotA : ¬ ((αFree g j t).1.1 0 ∈ Icc (3 * (i.val : ℝ) + 1) (3 * (i.val : ℝ) + 2) ∧
          (αFree g j t).1.1 1 ≤ 1) := by
        rintro ⟨h0, _⟩
        rcases hsep with h | h <;> linarith [(hx0 t).1, (hx0 t).2, h0.1, h0.2]
      rw [mapF_apply, if_neg hnotA]; rfl
    exact (circleHom_eval_conj g (mapF g i) (toαStart g j) (αFree g j) L 0 hlift (by simp [L])).trans rfl

private lemma mapF_on_β (g : ℕ) (i j : Fin g) :
    circleHom g (mapF g i) ⟦βLoop g j⟧ = 1 := by
  have hx0_all : ∀ s : I, (βFree g j s).1.1 0 = 3 * (j.val : ℝ) + 3 / 2 := by
    let P : Surf g → Prop := fun x => x.1.1 0 = 3 * (j.val : ℝ) + 3 / 2
    change ∀ s, P (βFree g j s)
    dsimp only [βFree]
    apply forall_trans
    · apply forall_trans
      · apply forall_trans
        · apply forall_trans
          · intro s; change (1 - (s : ℝ)) * (3 * (j.val : ℝ) + 3 / 2) + (s : ℝ) * (3 * (j.val : ℝ) + 3 / 2) = _; ring
          · intro s; change (1 - (s : ℝ)) * (3 * (j.val : ℝ) + 3 / 2) + (s : ℝ) * (3 * (j.val : ℝ) + 3 / 2) = _; ring
        · intro s; change (1 - (s : ℝ)) * (3 * (j.val : ℝ) + 3 / 2) + (s : ℝ) * (3 * (j.val : ℝ) + 3 / 2) = _; ring
      · intro s; change (1 - (s : ℝ)) * (3 * (j.val : ℝ) + 3 / 2) + (s : ℝ) * (3 * (j.val : ℝ) + 3 / 2) = _; ring
    · intro s; change (1 - (s : ℝ)) * (3 * (j.val : ℝ) + 3 / 2) + (s : ℝ) * (3 * (j.val : ℝ) + 3 / 2) = _; ring
  by_cases hij : i = j
  · subst hij
    let L : C(I, ℝ) := ContinuousMap.const I (1 / 2)
    have hx1_all : ∀ s : I, (βFree g i s).1.1 1 ≤ 1 := by
      let P : Surf g → Prop := fun x => x.1.1 1 ≤ 1
      change ∀ s, P (βFree g i s)
      dsimp only [βFree]
      apply forall_trans
      · apply forall_trans
        · apply forall_trans
          · apply forall_trans
            · intro s; change (1 - (s : ℝ)) * 0 + (s : ℝ) * 0 ≤ 1; linarith
            · intro s; have h0 := s.2.1; have h1 := s.2.2; change (1 - (s : ℝ)) * 0 + (s : ℝ) * 1 ≤ 1; linarith
          · intro s; change (1 - (s : ℝ)) * 1 + (s : ℝ) * 1 ≤ 1; linarith
        · intro s; have h0 := s.2.1; have h1 := s.2.2; change (1 - (s : ℝ)) * 1 + (s : ℝ) * 0 ≤ 1; linarith
      · intro s; change (1 - (s : ℝ)) * 0 + (s : ℝ) * 0 ≤ 1; linarith
    have hlift : ∀ t : I, (L t : Circle1) = mapF g i (βFree g i t) := by
      intro t
      rw [mapF_apply, if_pos ⟨⟨by linarith [hx0_all t], by linarith [hx0_all t]⟩, hx1_all t⟩]
      change ((1 / 2 : ℝ) : Circle1) = _
      congr 1; linarith [hx0_all t]
    exact (circleHom_eval_conj g (mapF g i) (toβStart g i) (βFree g i) L 0 hlift (by simp [L])).trans rfl
  · let L : C(I, ℝ) := ContinuousMap.const I 0
    have hlift : ∀ t : I, (L t : Circle1) = mapF g i (βFree g j t) := by
      intro t
      have hsep : (j.val : ℝ) + 1 ≤ (i.val : ℝ) ∨ (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
        · exact Or.inr (by exact_mod_cast hlt)
        · exact Or.inl (by exact_mod_cast hgt)
      have hnotA : ¬ ((βFree g j t).1.1 0 ∈ Icc (3 * (i.val : ℝ) + 1) (3 * (i.val : ℝ) + 2) ∧
          (βFree g j t).1.1 1 ≤ 1) := by
        rintro ⟨h0, _⟩
        rcases hsep with h | h <;> linarith [hx0_all t, h0.1, h0.2]
      rw [mapF_apply, if_neg hnotA]; rfl
    exact (circleHom_eval_conj g (mapF g i) (toβStart g j) (βFree g j) L 0 hlift (by simp [L])).trans rfl

private lemma mapH_on_α (g : ℕ) (i j : Fin g) :
    circleHom g (mapH g i) ⟦αLoop g j⟧ = 1 := by
  let L : C(I, ℝ) := ContinuousMap.const I 0
  have hz_all : ∀ s : I, (αFree g j s).1.1 2 = 1 := by
    let P : Surf g → Prop := fun x => x.1.1 2 = 1
    change ∀ s, P (αFree g j s)
    dsimp only [αFree]
    apply forall_trans
    · apply forall_trans
      · apply forall_trans
        · intro s; change (1 - (s : ℝ)) * 1 + (s : ℝ) * 1 = 1; ring
        · intro s; change (1 - (s : ℝ)) * 1 + (s : ℝ) * 1 = 1; ring
      · intro s; change (1 - (s : ℝ)) * 1 + (s : ℝ) * 1 = 1; ring
    · intro s; change (1 - (s : ℝ)) * 1 + (s : ℝ) * 1 = 1; ring
  have hlift : ∀ t : I, (L t : Circle1) = mapH g i (αFree g j t) := by
    intro t
    rw [mapH_apply]
    split_ifs
    · rw [hz_all t]
      exact ((QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.mem_zmultiples_iff.mpr ⟨1, by simp⟩)).symm
    · rfl
  exact (circleHom_eval_conj g (mapH g i) (toαStart g j) (αFree g j) L 0 hlift (by simp [L])).trans rfl

private lemma mapH_on_β (g : ℕ) (i j : Fin g) :
    circleHom g (mapH g i) ⟦βLoop g j⟧ = if i = j then Multiplicative.ofAdd (1 : ZMod 2) else 1 := by
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl]
    let L : C(I, ℝ) :=
      ⟨fun t => if (t : ℝ) ≤ 1 / 8 then 1 else if (t : ℝ) ≤ 1 / 4 then 2 - 8 * (t : ℝ) else 0,
       Continuous.if_le continuous_const
         (Continuous.if_le (by fun_prop) continuous_const continuous_subtype_val continuous_const
           (fun t ht => by norm_num [ht]))
         continuous_subtype_val continuous_const
         (fun t ht => by rw [if_pos (by linarith)]; linarith)⟩
    have h10 : ((1 : ℝ) : Circle1) = 0 :=
      (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.mem_zmultiples_iff.mpr ⟨1, by simp⟩)
    have hlift : ∀ t : I, (L t : Circle1) = mapH g i (βFree g i t) := by
      intro t
      have ht0 := t.2.1; have ht1 := t.2.2
      dsimp only [βFree, L, ContinuousMap.coe_mk]
      by_cases h1 : (t : ℝ) ≤ 1 / 2
      · rw [Path.trans_apply, dif_pos h1]
        by_cases h2 : 2 * (t : ℝ) ≤ 1 / 2
        · rw [Path.trans_apply, dif_pos h2]
          by_cases h3 : 2 * (2 * (t : ℝ)) ≤ 1 / 2
          · rw [Path.trans_apply, dif_pos h3]
            have ht8 : (t : ℝ) ≤ 1 / 8 := by linarith
            rw [if_pos ht8, h10]
            by_cases h4 : 2 * (2 * (2 * (t : ℝ))) ≤ 1 / 2
            · rw [Path.trans_apply, dif_pos h4, mapH_apply]
              have hx1 : ∀ s : I, (β_e1 g i s).1.1 1 = 0 := fun s => by
                change (1 - (s : ℝ)) * 0 + (s : ℝ) * 0 = 0; ring
              rw [hx1]; split_ifs with hA
              · exfalso; linarith [hA.2.1]
              · rfl
            · rw [Path.trans_apply, dif_neg h4, mapH_apply]
              have hx2 : ∀ s : I, (β_e2 g i s).1.1 2 = 1 := fun s => by
                change (1 - (s : ℝ)) * 1 + (s : ℝ) * 1 = 1; ring
              rw [hx2]; split_ifs
              · exact h10.symm
              · rfl
          · rw [Path.trans_apply, dif_neg h3, mapH_apply]
            have ht8 : ¬ (t : ℝ) ≤ 1 / 8 := by linarith
            have ht4 : (t : ℝ) ≤ 1 / 4 := by linarith
            rw [if_neg ht8, if_pos ht4]
            have hx0 : ∀ s : I, (β_e3 g i s).1.1 0 = 3 * (i.val : ℝ) + 3 / 2 := fun s => by
              change (1 - (s : ℝ)) * (3 * (i.val : ℝ) + 3 / 2) +
                (s : ℝ) * (3 * (i.val : ℝ) + 3 / 2) = _; ring
            have hx1 : ∀ s : I, (β_e3 g i s).1.1 1 = 1 := fun s => by
              change (1 - (s : ℝ)) * 1 + (s : ℝ) * 1 = 1; ring
            have hx2 : ∀ s : I, (β_e3 g i s).1.1 2 = 1 - (s : ℝ) := fun s => by
              change (1 - (s : ℝ)) * 1 + (s : ℝ) * 0 = _; ring
            rw [hx0, hx1, hx2]
            dsimp only
            rw [if_pos ⟨⟨by linarith, by linarith⟩, ⟨le_rfl, by norm_num⟩⟩]
            congr 1; ring
        · rw [Path.trans_apply, dif_neg h2, mapH_apply]
          have ht8 : ¬ (t : ℝ) ≤ 1 / 8 := by linarith
          have ht4 : ¬ (t : ℝ) ≤ 1 / 4 := by linarith
          rw [if_neg ht8, if_neg ht4]
          have hx2 : ∀ s : I, (β_e4 g i s).1.1 2 = 0 := fun s => by
            change (1 - (s : ℝ)) * 0 + (s : ℝ) * 0 = 0; ring
          rw [hx2]; split_ifs <;> rfl
      · rw [Path.trans_apply, dif_neg h1, mapH_apply]
        have ht8 : ¬ (t : ℝ) ≤ 1 / 8 := by linarith
        have ht4 : ¬ (t : ℝ) ≤ 1 / 4 := by linarith
        rw [if_neg ht8, if_neg ht4]
        have hx1 : ∀ s : I, (β_e5 g i s).1.1 1 = 0 := fun s => by
          change (1 - (s : ℝ)) * 0 + (s : ℝ) * 0 = 0; ring
        rw [hx1]; split_ifs with hA
        · exfalso; linarith [hA.2.1]
        · rfl
    have hdiff : L 1 - L 0 = ((-1 : ℤ) : ℝ) := by simp [L]; norm_num
    have heval := circleHom_eval_conj g (mapH g i) (toβStart g i) (βFree g i) L (-1) hlift hdiff
    have hneg1 : ((-1 : ℤ) : ZMod 2) = (1 : ZMod 2) := by decide
    rw [hneg1] at heval
    exact heval
  · rw [if_neg hij]
    let L : C(I, ℝ) := ContinuousMap.const I 0
    have hx0_all : ∀ s : I, (βFree g j s).1.1 0 = 3 * (j.val : ℝ) + 3 / 2 := by
      let P : Surf g → Prop := fun x => x.1.1 0 = 3 * (j.val : ℝ) + 3 / 2
      change ∀ s, P (βFree g j s)
      dsimp only [βFree]
      apply forall_trans
      · apply forall_trans
        · apply forall_trans
          · apply forall_trans
            · intro s; change (1 - (s : ℝ)) * (3 * (j.val : ℝ) + 3 / 2) + (s : ℝ) * (3 * (j.val : ℝ) + 3 / 2) = _; ring
            · intro s; change (1 - (s : ℝ)) * (3 * (j.val : ℝ) + 3 / 2) + (s : ℝ) * (3 * (j.val : ℝ) + 3 / 2) = _; ring
          · intro s; change (1 - (s : ℝ)) * (3 * (j.val : ℝ) + 3 / 2) + (s : ℝ) * (3 * (j.val : ℝ) + 3 / 2) = _; ring
        · intro s; change (1 - (s : ℝ)) * (3 * (j.val : ℝ) + 3 / 2) + (s : ℝ) * (3 * (j.val : ℝ) + 3 / 2) = _; ring
      · intro s; change (1 - (s : ℝ)) * (3 * (j.val : ℝ) + 3 / 2) + (s : ℝ) * (3 * (j.val : ℝ) + 3 / 2) = _; ring
    have hlift : ∀ t : I, (L t : Circle1) = mapH g i (βFree g j t) := by
      intro t
      have hsep : (j.val : ℝ) + 1 ≤ (i.val : ℝ) ∨ (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
        · exact Or.inr (by exact_mod_cast hlt)
        · exact Or.inl (by exact_mod_cast hgt)
      have hnotA : ¬ ((βFree g j t).1.1 0 ∈ Icc (3 * (i.val : ℝ) + 1) (3 * (i.val : ℝ) + 2) ∧
          (βFree g j t).1.1 1 ∈ Icc (1 : ℝ) 2) := by
        rintro ⟨h0, _⟩
        rcases hsep with h | h <;> linarith [hx0_all t, h0.1, h0.2]
      rw [mapH_apply, if_neg hnotA]; rfl
    exact (circleHom_eval_conj g (mapH g i) (toβStart g j) (βFree g j) L 0 hlift (by simp [L])).trans rfl

/-! ### Part 8: Injectivity via the 3-Step Van Kampen Decomposition -/

/-- Auxiliary: evaluating `φ` on a loop inside `T_set g` vanishes whenever `φ` vanishes on all `αLoop g i`. -/
private lemma vanish_on_T (g : ℕ) (φ : FundamentalGroup (Surf g) (basePt g) →* G2)
    (hα : ∀ i : Fin g, φ ⟦αLoop g i⟧ = 1)
    (γ : Path (basePt g) (basePt g)) (hγ : ∀ t, γ t ∈ T_set g) :
    φ ⟦γ⟧ = 1 := by
  -- Change basepoint from `basePt g` to `pillarPtTop g 0` (both lie in `T_front g`).
  -- Actually `basePt g` is ALREADY in `T_front g`, and `pillarPtTop g 0` is in `T_front g ∩ T_back g`!
  -- Let `r0` be a path in `T_front g` from `basePt g` to `pillarPtTop g 0`.
  have hbTf : basePt g ∈ T_front g := ⟨by change (0 : ℝ) < 1 / 2; norm_num, by change (0 : ℝ) < 2; norm_num⟩
  have hp0Tf : pillarPtTop g 0 ∈ T_front g := (pillarPtTop_mem g 0).1.1
  have hp0Tb : pillarPtTop g 0 ∈ T_back g := (pillarPtTop_mem g 0).1.2
  obtain ⟨r0, hr0⟩ := (simplyConnected_T_front g).isPathConnected.joinedIn (basePt g) hbTf
    (pillarPtTop g 0) hp0Tf
  let φ' : FundamentalGroup (Surf g) (pillarPtTop g 0) →* G2 := conjHom φ r0
  have hφ'_eq : ∀ (δ : Path (pillarPtTop g 0) (pillarPtTop g 0)),
      φ' ⟦δ⟧ = φ ⟦(r0.trans δ).trans r0.symm⟧ := conjHom_apply φ r0
  have hγ' : ∀ t, ((r0.symm.trans γ).trans r0) t ∈ T_front g ∪ T_back g := by
    intro t
    have hT : ((r0.symm.trans γ).trans r0) t ∈ T_set g :=
      forall_trans (forall_trans (forall_symm fun s => (hr0 s).1) hγ) (fun s => (hr0 s).1) t
    rcases lt_or_ge ((((r0.symm.trans γ).trans r0) t).1.1 1) 2 with h1 | h1
    · exact Or.inl ⟨hT, h1⟩
    · exact Or.inr ⟨hT, by linarith⟩
  have hvan' : φ' ⟦(r0.symm.trans γ).trans r0⟧ = 1 := by
    refine van_kampen_two_open (T_front g) (T_back g) (isOpen_T_front g) (isOpen_T_back g)
      hp0Tf hp0Tb (simplyConnected_T_front g).isPathConnected (simplyConnected_T_back g).isPathConnected
      (pillarTop g) (fun k x hx => hx.1) (pillarTop_cover g) (isPathConnected_pillarTop g)
      (pillarPtTop g) (pillarPtTop_mem g) φ' ?_ ?_ ?_ _ hγ'
    · intro δ hδ
      obtain ⟨F, _⟩ := (isSimplyConnected_iff_exists_homotopy_refl_forall_mem.mp
        (simplyConnected_T_front g)).2 _ δ hδ
      rw [Quotient.sound (⟨F⟩ : Path.Homotopic δ (Path.refl _)), hom_refl]
    · intro δ hδ
      obtain ⟨F, _⟩ := (isSimplyConnected_iff_exists_homotopy_refl_forall_mem.mp
        (simplyConnected_T_back g)).2 _ δ hδ
      rw [Quotient.sound (⟨F⟩ : Path.Homotopic δ (Path.refl _)), hom_refl]
    · -- Induct on k : Fin (g + 1)! Each step k -> k + 1 crosses hole `k` by `αFree g k`!
      have hind : ∀ (k : ℕ) (hk : k < g + 1),
          ∃ (uk vk : Path (pillarPtTop g 0) (pillarPtTop g ⟨k, hk⟩)),
            (∀ t, uk t ∈ T_front g) ∧ (∀ t, vk t ∈ T_back g) ∧ φ' ⟦uk.trans vk.symm⟧ = 1 := by
        intro k
        induction k with
        | zero =>
          intro hk
          have h0 : (⟨0, hk⟩ : Fin (g + 1)) = 0 := Fin.ext rfl
          rw [h0]
          exact ⟨Path.refl _, Path.refl _, fun _ => hp0Tf, fun _ => hp0Tb, by
            rw [hom_trans_mul, hom_symm_inv, hom_refl, inv_one, mul_one]⟩
        | succ k ih =>
          intro hk
          have hkg : k < g := by omega
          let idx : Fin g := ⟨k, hkg⟩
          obtain ⟨uk, vk, huk, hvk, hφk⟩ := ih (by omega)
          -- Construct a path `sf : pillarPtTop k -> pillarPtTop (k+1)` in `T_front g`
          -- and `sb : pillarPtTop k -> pillarPtTop (k+1)` in `T_back g`
          -- whose loop `sf * sb⁻¹` is freely homotopic in `T_set g` (in fact inside `T_front` + `T_back` around hole `k`)
          -- to `αFree g idx`!
          -- Specifically:
          --   pA = (3k+1, 1, 1) = αStart g idx, pB = (3k+2, 1, 1), pC = (3k+2, 2, 1), pD = (3k+1, 2, 1)
          --   Notice: pillarPtTop k = (3k + 1/2, 3/2, 1) connects by straight top segments to pA (in T_front!) and to pD (in T_back!),
          --   and pillarPtTop (k+1) = (3k + 7/2, 3/2, 1) connects by straight top segments to pB (in T_front!) and to pC (in T_back!)!
          --   Even better: pA -> pB is e1 (in T_front!), pD -> pC is e3.symm (in T_back!),
          --   pA -> pD is e4.symm (in pillarTop k ⊆ T_front ∩ T_back? Wait: x₀ = 3k+1, x₁ ∈ [1, 2] hits 1 and 2 at endpoints,
          --   so pA -> pD stays in `x₀ = 3k+1`, which connects to `pillarPtTop k = (3k+1/2, 3/2, 1)` by a triangle in `T_front` + `T_back`!).
          --   EVEN CLEANER: Connect `pillarPtTop k` to `pA = (3k+1, 1, 1)` inside `T_front` via `sL_f` (stays in `x₀ ∈ [3k+1/2, 3k+1], x₁ ∈ [1, 3/2] ⊂ [0, 2)`!),
          --   and connect `pillarPtTop (k+1)` to `pB = (3k+2, 1, 1)` inside `T_front` via `sR_f` (stays in `x₀ ∈ [3k+2, 3k+7/2], x₁ ∈ [1, 3/2] ⊂ [0, 2)`!).
          --   And for `T_back`: connect `pillarPtTop k` to `pD = (3k+1, 2, 1)` inside `T_back` via `sL_b` (`x₁ ∈ [3/2, 2] ⊂ (1, 3]`),
          --   and connect `pillarPtTop (k+1)` to `pC = (3k+2, 2, 1)` inside `T_back` via `sR_b` (`x₁ ∈ [3/2, 2] ⊂ (1, 3]`).
          --   Now look at the loop `L_step = (sL_f * e1 * sR_f⁻¹) * (sL_b * e3⁻¹ * sR_b⁻¹)⁻¹`
          --                                = `sL_f * e1 * sR_f⁻¹ * sR_b * e3 * sL_b⁻¹`!
          --   Compare `sR_f⁻¹ * sR_b` (from `pB = (3k+2, 1, 1)` to `pC = (3k+2, 2, 1)`) with `e2` (the segment from `pB` to `pC`):
          --   THE ENTIRE TRIANGLE `conv{pB, pillarPtTop(k+1), pC}` LIES IN THE TOP FACE `[3k+2, 3k+7/2] × [1, 2] × {1}` (NO HOLES!! CONVEX!!)!
          --   So `sR_f⁻¹ * sR_b` IS PATH-HOMOTOPIC TO `e2` (in 3 lines of straight-line convex homotopy)!!
          --   AND THE ENTIRE TRIANGLE `conv{pD, pillarPtTop k, pA}` LIES IN THE TOP FACE `[3k+1/2, 3k+1] × [1, 2] × {1}` (NO HOLES!! CONVEX!!)!
          --   So `sL_b⁻¹ * sL_f` IS PATH-HOMOTOPIC TO `e4` (in 3 lines of straight-line convex homotopy)!!
          --   THEREFORE `L_step` IS CONJUGATE TO `e1 * e2 * e3 * e4 = αFree g idx`, SO `φ'(L_step) = φ(αLoop g idx) = 1`!!
          let pA := αStart g idx
          let pB := α_p10 g idx
          let pC := α_p11 g idx
          let pD := α_p01 g idx
          have hL_box : ∀ u v : ℝ, u ∈ Icc (3 * (k : ℝ) + 1 / 2) (3 * (k : ℝ) + 1) →
              v ∈ Icc (1 : ℝ) 2 → (v3 (u) (v) (1)) ∈ handlebody g ∧ OnBoundary g (v3 (u) (v) (1)) := by
            intro u v hu hv
            have hk_le : (k : ℝ) + 1 ≤ (g : ℝ) := by exact_mod_cast hkg
            refine top_mem_surf ⟨by linarith [hu.1], by linarith [hu.2]⟩
              ⟨by linarith [hv.1], by linarith [hv.2]⟩ fun j ⟨h0, _⟩ => ?_
            rcases lt_or_ge j.val k with hjk | hkj
            · have : (j.val : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hjk
              linarith [hu.1, h0.2]
            · have : (k : ℝ) ≤ (j.val : ℝ) := by exact_mod_cast hkj
              linarith [hu.2, h0.1]
          have hR_box : ∀ u v : ℝ, u ∈ Icc (3 * (k : ℝ) + 2) (3 * (k : ℝ) + 7 / 2) →
              v ∈ Icc (1 : ℝ) 2 → (v3 (u) (v) (1)) ∈ handlebody g ∧ OnBoundary g (v3 (u) (v) (1)) := by
            intro u v hu hv
            have hk_le : (k : ℝ) + 1 ≤ (g : ℝ) := by exact_mod_cast hkg
            refine top_mem_surf ⟨by linarith [hu.1], by linarith [hu.2]⟩
              ⟨by linarith [hv.1], by linarith [hv.2]⟩ fun j ⟨h0, _⟩ => ?_
            rcases le_or_gt j.val k with hjk | hkj
            · have : (j.val : ℝ) ≤ (k : ℝ) := by exact_mod_cast hjk
              linarith [hu.1, h0.2]
            · have : (k : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast hkj
              linarith [hu.2, h0.1]
          let sLf : Path (pillarPtTop g ⟨k, by omega⟩) pA := topSeg rfl rfl fun t j ⟨h0, h1⟩ => by
            have ht0 := t.2.1; have ht1 := t.2.2
            have hu : (1 - (t : ℝ)) * (3 * (k : ℝ) + 1 / 2) + (t : ℝ) * (3 * (k : ℝ) + 1 + 0) ∈
                Icc (3 * (k : ℝ) + 1 / 2) (3 * (k : ℝ) + 1) := ⟨by nlinarith, by nlinarith⟩
            have hv : (1 - (t : ℝ)) * (3 / 2) + (t : ℝ) * (1 + 0) ∈ Icc (1 : ℝ) 2 := ⟨by nlinarith, by nlinarith⟩
            exact (hL_box _ _ hu hv).1.2.2.2 j ⟨h0, h1⟩
          let sLb : Path (pillarPtTop g ⟨k, by omega⟩) pD := topSeg rfl rfl fun t j ⟨h0, h1⟩ => by
            have ht0 := t.2.1; have ht1 := t.2.2
            have hu : (1 - (t : ℝ)) * (3 * (k : ℝ) + 1 / 2) + (t : ℝ) * (3 * (k : ℝ) + 1 + 0) ∈
                Icc (3 * (k : ℝ) + 1 / 2) (3 * (k : ℝ) + 1) := ⟨by nlinarith, by nlinarith⟩
            have hv : (1 - (t : ℝ)) * (3 / 2) + (t : ℝ) * (1 + 1) ∈ Icc (1 : ℝ) 2 := ⟨by nlinarith, by nlinarith⟩
            exact (hL_box _ _ hu hv).1.2.2.2 j ⟨h0, h1⟩
          let sRf : Path (pillarPtTop g ⟨k + 1, hk⟩) pB := topSeg rfl rfl fun t j ⟨h0, h1⟩ => by
            have ht0 := t.2.1; have ht1 := t.2.2
            have hcast : 3 * (((k + 1 : ℕ) : ℝ)) + 1 / 2 = 3 * (k : ℝ) + 7 / 2 := by push_cast; ring
            have hu : (1 - (t : ℝ)) * (3 * (((k + 1 : ℕ) : ℝ)) + 1 / 2) + (t : ℝ) * (3 * (k : ℝ) + 1 + 1) ∈
                Icc (3 * (k : ℝ) + 2) (3 * (k : ℝ) + 7 / 2) := by rw [hcast]; exact ⟨by nlinarith, by nlinarith⟩
            have hv : (1 - (t : ℝ)) * (3 / 2) + (t : ℝ) * (1 + 0) ∈ Icc (1 : ℝ) 2 := ⟨by nlinarith, by nlinarith⟩
            exact (hR_box _ _ hu hv).1.2.2.2 j ⟨h0, h1⟩
          let sRb : Path (pillarPtTop g ⟨k + 1, hk⟩) pC := topSeg rfl rfl fun t j ⟨h0, h1⟩ => by
            have ht0 := t.2.1; have ht1 := t.2.2
            have hcast : 3 * (((k + 1 : ℕ) : ℝ)) + 1 / 2 = 3 * (k : ℝ) + 7 / 2 := by push_cast; ring
            have hu : (1 - (t : ℝ)) * (3 * (((k + 1 : ℕ) : ℝ)) + 1 / 2) + (t : ℝ) * (3 * (k : ℝ) + 1 + 1) ∈
                Icc (3 * (k : ℝ) + 2) (3 * (k : ℝ) + 7 / 2) := by rw [hcast]; exact ⟨by nlinarith, by nlinarith⟩
            have hv : (1 - (t : ℝ)) * (3 / 2) + (t : ℝ) * (1 + 1) ∈ Icc (1 : ℝ) 2 := ⟨by nlinarith, by nlinarith⟩
            exact (hR_box _ _ hu hv).1.2.2.2 j ⟨h0, h1⟩
          let e1 : Path pA pB := α_e1 g idx
          let e2 : Path pB pC := α_e2 g idx
          let e3 : Path pC pD := α_e3 g idx
          let e4 : Path pD pA := α_e4 g idx
          let sf : Path (pillarPtTop g ⟨k, by omega⟩) (pillarPtTop g ⟨k + 1, hk⟩) :=
            (sLf.trans e1).trans sRf.symm
          let sb : Path (pillarPtTop g ⟨k, by omega⟩) (pillarPtTop g ⟨k + 1, hk⟩) :=
            (sLb.trans e3.symm).trans sRb.symm
          have hsf : ∀ t, sf t ∈ T_front g :=
            forall_trans (forall_trans
              (fun t => ⟨by change (0 : ℝ) < (1 - (t : ℝ)) * 1 + (t : ℝ) * 1; linarith,
                by have ht0 := t.2.1; have ht1 := t.2.2
                   change (1 - (t : ℝ)) * (3 / 2) + (t : ℝ) * (1 + 0) < 2; nlinarith⟩)
              (fun t => ⟨by change (0 : ℝ) < (1 - (t : ℝ)) * 1 + (t : ℝ) * 1; linarith,
                by change (1 - (t : ℝ)) * (1 + 0) + (t : ℝ) * (1 + 0) < 2; linarith⟩))
              (forall_symm fun t => ⟨by change (0 : ℝ) < (1 - (t : ℝ)) * 1 + (t : ℝ) * 1; linarith,
                by have ht0 := t.2.1; have ht1 := t.2.2
                   change (1 - (t : ℝ)) * (3 / 2) + (t : ℝ) * (1 + 0) < 2; nlinarith⟩)
          have hsb : ∀ t, sb t ∈ T_back g :=
            forall_trans (forall_trans
              (fun t => ⟨by change (0 : ℝ) < (1 - (t : ℝ)) * 1 + (t : ℝ) * 1; linarith,
                by have ht0 := t.2.1; have ht1 := t.2.2
                   change 1 < (1 - (t : ℝ)) * (3 / 2) + (t : ℝ) * (1 + 1); nlinarith⟩)
              (forall_symm fun t => ⟨by change (0 : ℝ) < (1 - (t : ℝ)) * 1 + (t : ℝ) * 1; linarith,
                by change 1 < (1 - (t : ℝ)) * (1 + 1) + (t : ℝ) * (1 + 1); linarith⟩))
              (forall_symm fun t => ⟨by change (0 : ℝ) < (1 - (t : ℝ)) * 1 + (t : ℝ) * 1; linarith,
                by have ht0 := t.2.1; have ht1 := t.2.2
                   change 1 < (1 - (t : ℝ)) * (3 / 2) + (t : ℝ) * (1 + 1); nlinarith⟩)
          refine ⟨uk.trans sf, vk.trans sb, forall_trans huk hsf, forall_trans hvk hsb, ?_⟩
          have hstep_eq : φ' ⟦(uk.trans sf).trans (vk.trans sb).symm⟧ =
              φ' ⟦(uk.trans (sf.trans sb.symm)).trans uk.symm⟧ * φ' ⟦uk.trans vk.symm⟧ := by
            have h := hom_telescope_pair φ' uk uk vk (sf.trans sb.symm) (Path.refl _)
            have h1 : (⟦(uk.trans ((sf.trans sb.symm).trans (Path.refl _))).trans vk.symm⟧ :
                FundamentalGroup (Surf g) (pillarPtTop g 0)) = ⟦(uk.trans sf).trans (vk.trans sb).symm⟧ := by
              change Path.Homotopic.Quotient.mk _ = Path.Homotopic.Quotient.mk _
              rw [Path.trans_symm vk sb]
              simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_refl,
                Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_refl,
                Path.Homotopic.Quotient.trans_assoc]
            have h3 : (⟦(uk.trans (Path.refl _)).trans vk.symm⟧ :
                FundamentalGroup (Surf g) (pillarPtTop g 0)) = ⟦uk.trans vk.symm⟧ := by
              change Path.Homotopic.Quotient.mk _ = Path.Homotopic.Quotient.mk _
              simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_refl,
                Path.Homotopic.Quotient.trans_refl]
            rw [h1, h3] at h
            exact h
          rw [hstep_eq, hφk, mul_one]
          have hR_in : ∀ t, (sRf.symm.trans sRb t).1.1 0 ∈ Icc (3 * (k : ℝ) + 2) (3 * (k : ℝ) + 7 / 2) ∧
              (sRf.symm.trans sRb t).1.1 1 ∈ Icc (1 : ℝ) 2 := by
            let P : Surf g → Prop := fun x => x.1.1 0 ∈ Icc (3 * (k : ℝ) + 2) (3 * (k : ℝ) + 7 / 2) ∧
              x.1.1 1 ∈ Icc (1 : ℝ) 2
            change ∀ t, P (sRf.symm.trans sRb t)
            apply forall_trans
            · apply forall_symm
              intro t; have h0 := t.2.1; have h1' := t.2.2
              have hcast : 3 * (((k + 1 : ℕ) : ℝ)) + 1 / 2 = 3 * (k : ℝ) + 7 / 2 := by push_cast; ring
              change (1 - (t : ℝ)) * (3 * (((k + 1 : ℕ) : ℝ)) + 1 / 2) + (t : ℝ) * (3 * (k : ℝ) + 1 + 1) ∈ _ ∧
                (1 - (t : ℝ)) * (3 / 2) + (t : ℝ) * (1 + 0) ∈ _
              rw [hcast]; exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩
            · intro t; have h0 := t.2.1; have h1' := t.2.2
              have hcast : 3 * (((k + 1 : ℕ) : ℝ)) + 1 / 2 = 3 * (k : ℝ) + 7 / 2 := by push_cast; ring
              change (1 - (t : ℝ)) * (3 * (((k + 1 : ℕ) : ℝ)) + 1 / 2) + (t : ℝ) * (3 * (k : ℝ) + 1 + 1) ∈ _ ∧
                (1 - (t : ℝ)) * (3 / 2) + (t : ℝ) * (1 + 1) ∈ _
              rw [hcast]; exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩
          have hR_z : ∀ t, (sRf.symm.trans sRb t).1.1 2 = 1 := by
            let P : Surf g → Prop := fun x => x.1.1 2 = 1
            change ∀ t, P (sRf.symm.trans sRb t)
            apply forall_trans
            · apply forall_symm
              intro t; change (1 - (t : ℝ)) * 1 + (t : ℝ) * 1 = 1; ring
            · intro t; change (1 - (t : ℝ)) * 1 + (t : ℝ) * 1 = 1; ring
          have hR_hom : Path.Homotopic (sRf.symm.trans sRb) e2 := by
            let H : (sRf.symm.trans sRb).Homotopy e2 :=
              { toFun := fun p =>
                  let a := (1 - (p.1 : ℝ)) * (sRf.symm.trans sRb p.2).1.1 0 + (p.1 : ℝ) * (e2 p.2).1.1 0
                  let b := (1 - (p.1 : ℝ)) * (sRf.symm.trans sRb p.2).1.1 1 + (p.1 : ℝ) * (e2 p.2).1.1 1
                  have h1 := hR_in p.2
                  have h2 : (e2 p.2).1.1 0 ∈ Icc (3 * (k : ℝ) + 2) (3 * (k : ℝ) + 7 / 2) ∧
                      (e2 p.2).1.1 1 ∈ Icc (1 : ℝ) 2 := by
                    have h0 := p.2.2.1; have h1' := p.2.2.2
                    change (1 - (p.2 : ℝ)) * (3 * (k : ℝ) + 1 + 1) + (p.2 : ℝ) * (3 * (k : ℝ) + 1 + 1) ∈ _ ∧
                      (1 - (p.2 : ℝ)) * (1 + 0) + (p.2 : ℝ) * (1 + 1) ∈ _
                    exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩
                  have hp0 := p.1.2.1; have hp1 := p.1.2.2
                  have hbox := hR_box a b ⟨by nlinarith [h1.1.1, h2.1.1], by nlinarith [h1.1.2, h2.1.2]⟩
                    ⟨by nlinarith [h1.2.1, h2.2.1], by nlinarith [h1.2.2, h2.2.2]⟩
                  mkSurf a b 1 hbox.1 hbox.2
                continuous_toFun := surf_continuous_mk _ _ _
                  (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
                    ((coord_continuous 0).comp ((sRf.symm.trans sRb).continuous.comp continuous_snd))).add
                   ((continuous_subtype_val.comp continuous_fst).mul
                    ((coord_continuous 0).comp (e2.continuous.comp continuous_snd))))
                  (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
                    ((coord_continuous 1).comp ((sRf.symm.trans sRb).continuous.comp continuous_snd))).add
                   ((continuous_subtype_val.comp continuous_fst).mul
                    ((coord_continuous 1).comp (e2.continuous.comp continuous_snd))))
                  continuous_const _ _
                map_zero_left := fun t => surf_ext (by simp [mkSurf_0]) (by simp [mkSurf_1]) (by
                  change (1 : ℝ) = (sRf.symm.trans sRb t).1.1 2; exact (hR_z t).symm)
                map_one_left := fun t => surf_ext (by simp [mkSurf_0]) (by simp [mkSurf_1]) (by
                  rw [mkSurf_2]; change 1 = (1 - (t : ℝ)) * 1 + (t : ℝ) * 1; ring)
                prop' := fun s t ht => by
                  rcases ht with rfl | rfl
                  · exact surf_ext (by simp [mkSurf_0]; ring) (by simp [mkSurf_1]; ring) (by simp [mkSurf_2]; rfl)
                  · exact surf_ext (by simp [mkSurf_0]; ring) (by simp [mkSurf_1]; ring) (by simp [mkSurf_2]; rfl) }
            exact ⟨H⟩
          have hL_in : ∀ t, (sLb.symm.trans sLf t).1.1 0 ∈ Icc (3 * (k : ℝ) + 1 / 2) (3 * (k : ℝ) + 1) ∧
              (sLb.symm.trans sLf t).1.1 1 ∈ Icc (1 : ℝ) 2 := by
            let P : Surf g → Prop := fun x => x.1.1 0 ∈ Icc (3 * (k : ℝ) + 1 / 2) (3 * (k : ℝ) + 1) ∧
              x.1.1 1 ∈ Icc (1 : ℝ) 2
            change ∀ t, P (sLb.symm.trans sLf t)
            apply forall_trans
            · apply forall_symm
              intro t; have h0 := t.2.1; have h1' := t.2.2
              change (1 - (t : ℝ)) * (3 * (k : ℝ) + 1 / 2) + (t : ℝ) * (3 * (k : ℝ) + 1 + 0) ∈ _ ∧
                (1 - (t : ℝ)) * (3 / 2) + (t : ℝ) * (1 + 1) ∈ _
              exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩
            · intro t; have h0 := t.2.1; have h1' := t.2.2
              change (1 - (t : ℝ)) * (3 * (k : ℝ) + 1 / 2) + (t : ℝ) * (3 * (k : ℝ) + 1 + 0) ∈ _ ∧
                (1 - (t : ℝ)) * (3 / 2) + (t : ℝ) * (1 + 0) ∈ _
              exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩
          have hL_z : ∀ t, (sLb.symm.trans sLf t).1.1 2 = 1 := by
            let P : Surf g → Prop := fun x => x.1.1 2 = 1
            change ∀ t, P (sLb.symm.trans sLf t)
            apply forall_trans
            · apply forall_symm
              intro t; change (1 - (t : ℝ)) * 1 + (t : ℝ) * 1 = 1; ring
            · intro t; change (1 - (t : ℝ)) * 1 + (t : ℝ) * 1 = 1; ring
          have hL_hom : Path.Homotopic (sLb.symm.trans sLf) e4 := by
            let H : (sLb.symm.trans sLf).Homotopy e4 :=
              { toFun := fun p =>
                  let a := (1 - (p.1 : ℝ)) * (sLb.symm.trans sLf p.2).1.1 0 + (p.1 : ℝ) * (e4 p.2).1.1 0
                  let b := (1 - (p.1 : ℝ)) * (sLb.symm.trans sLf p.2).1.1 1 + (p.1 : ℝ) * (e4 p.2).1.1 1
                  have h1 := hL_in p.2
                  have h2 : (e4 p.2).1.1 0 ∈ Icc (3 * (k : ℝ) + 1 / 2) (3 * (k : ℝ) + 1) ∧
                      (e4 p.2).1.1 1 ∈ Icc (1 : ℝ) 2 := by
                    have h0 := p.2.2.1; have h1' := p.2.2.2
                    change (1 - (p.2 : ℝ)) * (3 * (k : ℝ) + 1 + 0) + (p.2 : ℝ) * (3 * (k : ℝ) + 1 + 0) ∈ _ ∧
                      (1 - (p.2 : ℝ)) * (1 + 1) + (p.2 : ℝ) * (1 + 0) ∈ _
                    exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩
                  have hp0 := p.1.2.1; have hp1 := p.1.2.2
                  have hbox := hL_box a b ⟨by nlinarith [h1.1.1, h2.1.1], by nlinarith [h1.1.2, h2.1.2]⟩
                    ⟨by nlinarith [h1.2.1, h2.2.1], by nlinarith [h1.2.2, h2.2.2]⟩
                  mkSurf a b 1 hbox.1 hbox.2
                continuous_toFun := surf_continuous_mk _ _ _
                  (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
                    ((coord_continuous 0).comp ((sLb.symm.trans sLf).continuous.comp continuous_snd))).add
                   ((continuous_subtype_val.comp continuous_fst).mul
                    ((coord_continuous 0).comp (e4.continuous.comp continuous_snd))))
                  (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
                    ((coord_continuous 1).comp ((sLb.symm.trans sLf).continuous.comp continuous_snd))).add
                   ((continuous_subtype_val.comp continuous_fst).mul
                    ((coord_continuous 1).comp (e4.continuous.comp continuous_snd))))
                  continuous_const _ _
                map_zero_left := fun t => surf_ext (by simp [mkSurf_0]) (by simp [mkSurf_1]) (by
                  change (1 : ℝ) = (sLb.symm.trans sLf t).1.1 2; exact (hL_z t).symm)
                map_one_left := fun t => surf_ext (by simp [mkSurf_0]) (by simp [mkSurf_1]) (by
                  rw [mkSurf_2]; change 1 = (1 - (t : ℝ)) * 1 + (t : ℝ) * 1; ring)
                prop' := fun s t ht => by
                  rcases ht with rfl | rfl
                  · exact surf_ext (by simp [mkSurf_0]; ring) (by simp [mkSurf_1]; ring) (by simp [mkSurf_2]; rfl)
                  · exact surf_ext (by simp [mkSurf_0]; ring) (by simp [mkSurf_1]; ring) (by simp [mkSurf_2]; rfl) }
            exact ⟨H⟩
          have hloop_hom : Path.Homotopic (sf.trans sb.symm)
              ((sLf.trans (αFree g idx)).trans sLf.symm) := by
            have hsb_symm : sb.symm = sRb.trans (e3.trans sLb.symm) := by
              dsimp only [sb]; rw [Path.trans_symm, Path.trans_symm, Path.symm_symm, Path.symm_symm]
            have hα_eq : αFree g idx = ((e1.trans e2).trans e3).trans e4 := rfl
            apply Path.Homotopic.Quotient.eq.mp
            rw [Path.Homotopic.Quotient.mk_trans, hsb_symm, hα_eq]
            simp only [sf, Path.Homotopic.Quotient.mk_trans]
            have hR_q : (Path.Homotopic.Quotient.mk sRf.symm).trans (Path.Homotopic.Quotient.mk sRb) =
                Path.Homotopic.Quotient.mk e2 := by
              rw [← Path.Homotopic.Quotient.mk_trans]; exact Path.Homotopic.Quotient.eq.mpr hR_hom
            have hL_q : (Path.Homotopic.Quotient.mk sLb.symm).trans (Path.Homotopic.Quotient.mk sLf) =
                Path.Homotopic.Quotient.mk e4 := by
              rw [← Path.Homotopic.Quotient.mk_trans]; exact Path.Homotopic.Quotient.eq.mpr hL_hom
            have hL_q' : Path.Homotopic.Quotient.mk sLb.symm =
                (Path.Homotopic.Quotient.mk e4).trans (Path.Homotopic.Quotient.mk sLf.symm) := by
              rw [← hL_q, Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.mk_symm sLf,
                Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.trans_refl]
            rw [hL_q']
            simp only [Path.Homotopic.Quotient.trans_assoc]
            rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk sRf.symm) (Path.Homotopic.Quotient.mk sRb),
              hR_q]
          rw [Quotient.sound
            (Path.Homotopic.hcomp (Path.Homotopic.hcomp (Path.Homotopic.refl _) hloop_hom) (Path.Homotopic.refl _))]
          rw [hφ'_eq]
          have hconj : φ ⟦(r0.trans ((uk.trans ((sLf.trans (αFree g idx)).trans sLf.symm)).trans uk.symm)).trans r0.symm⟧ =
              φ ⟦(((r0.trans uk).trans sLf).trans (αFree g idx)).trans ((r0.trans uk).trans sLf).symm⟧ := by
            congr 1
            change Path.Homotopic.Quotient.mk _ = Path.Homotopic.Quotient.mk _
            simp only [Path.trans_symm, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc]
          rw [hconj, hom_conj_eq φ ((r0.trans uk).trans sLf) (toαStart g idx) (αFree g idx)]
          exact hα idx
      intro k
      exact hind k.val k.isLt
  rw [hφ'_eq] at hvan'
  have hcancel : (⟦(r0.trans ((r0.symm.trans γ).trans r0)).trans r0.symm⟧ :
      FundamentalGroup (Surf g) (basePt g)) = ⟦γ⟧ := by
    change Path.Homotopic.Quotient.mk _ = Path.Homotopic.Quotient.mk _
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.trans_assoc]
    rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk r0),
      Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans,
      Path.Homotopic.Quotient.trans_refl]
  rw [hcancel] at hvan'
  exact hvan'

/-- Any loop inside `B_set g` also vanishes whenever `φ` vanishes on all `αLoop g i`:
because `reflectZ g` maps `B_set g` onto `T_set g`, and `reflectZ g (αFree g i)` is freely homotopic
to `αFree g i` along the vertical cylinder wall of hole `i`! -/
private lemma vanish_on_B (g : ℕ) (φ : FundamentalGroup (Surf g) (basePt g) →* G2)
    (hα : ∀ i : Fin g, φ ⟦αLoop g i⟧ = 1)
    (γ : Path (basePt g) (basePt g)) (hγ : ∀ t, γ t ∈ B_set g) :
    φ ⟦γ⟧ = 1 := by
  have hfix : reflectZ g (basePt g) = basePt g :=
    surf_ext rfl rfl (by simp [reflectZ, basePt, mkSurf_2]; norm_num)
  let rZMap : C(Surf g, Surf g) := ⟨reflectZ g, (reflectZ g).continuous⟩
  let φZ : FundamentalGroup (Surf g) (basePt g) →* G2 :=
    φ.comp (FundamentalGroup.mapOfEq rZMap hfix)
  have hαZ : ∀ i : Fin g, φZ ⟦αLoop g i⟧ = 1 := by
    intro i
    let rvert : Path (αStart g i) (reflectZ g (αStart g i)) :=
      vertSeg rfl rfl (Or.inr (Or.inr (Or.inr (Or.inr ⟨i,
        ⟨by change 3 * (i.val : ℝ) + 1 ≤ 3 * (i.val : ℝ) + 1 + 0; linarith,
         by change 3 * (i.val : ℝ) + 1 + 0 ≤ 3 * (i.val : ℝ) + 2; linarith⟩,
        ⟨by change (1 : ℝ) ≤ 1 + 0; linarith, by change (1 : ℝ) + 0 ≤ 2; linarith⟩⟩))))
    have hα_wall : ∀ t, (αFree g i t).1.1 0 ∈ Icc (3 * (i.val : ℝ) + 1) (3 * (i.val : ℝ) + 2) ∧
        (αFree g i t).1.1 1 ∈ Icc (1 : ℝ) 2 := by
      let P : Surf g → Prop := fun x => x.1.1 0 ∈ Icc (3 * (i.val : ℝ) + 1) (3 * (i.val : ℝ) + 2) ∧
        x.1.1 1 ∈ Icc (1 : ℝ) 2
      change ∀ t, P (αFree g i t)
      dsimp only [αFree]
      apply forall_trans
      · apply forall_trans
        · apply forall_trans
          · intro t; have h0 := t.2.1; have h1 := t.2.2
            change (1 - (t : ℝ)) * (3 * (i.val : ℝ) + 1 + 0) + (t : ℝ) * (3 * (i.val : ℝ) + 1 + 1) ∈ _ ∧
              (1 - (t : ℝ)) * (1 + 0) + (t : ℝ) * (1 + 0) ∈ _
            exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by linarith, by linarith⟩⟩
          · intro t; have h0 := t.2.1; have h1 := t.2.2
            change (1 - (t : ℝ)) * (3 * (i.val : ℝ) + 1 + 1) + (t : ℝ) * (3 * (i.val : ℝ) + 1 + 1) ∈ _ ∧
              (1 - (t : ℝ)) * (1 + 0) + (t : ℝ) * (1 + 1) ∈ _
            exact ⟨⟨by linarith, by linarith⟩, ⟨by nlinarith, by nlinarith⟩⟩
        · intro t; have h0 := t.2.1; have h1 := t.2.2
          change (1 - (t : ℝ)) * (3 * (i.val : ℝ) + 1 + 1) + (t : ℝ) * (3 * (i.val : ℝ) + 1 + 0) ∈ _ ∧
            (1 - (t : ℝ)) * (1 + 1) + (t : ℝ) * (1 + 1) ∈ _
          exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by linarith, by linarith⟩⟩
      · intro t; have h0 := t.2.1; have h1 := t.2.2
        change (1 - (t : ℝ)) * (3 * (i.val : ℝ) + 1 + 0) + (t : ℝ) * (3 * (i.val : ℝ) + 1 + 0) ∈ _ ∧
          (1 - (t : ℝ)) * (1 + 1) + (t : ℝ) * (1 + 0) ∈ _
        exact ⟨⟨by linarith, by linarith⟩, ⟨by nlinarith, by nlinarith⟩⟩
    have hα_z : ∀ t, (αFree g i t).1.1 2 = 1 := by
      let P : Surf g → Prop := fun x => x.1.1 2 = 1
      change ∀ t, P (αFree g i t)
      dsimp only [αFree]
      apply forall_trans
      · apply forall_trans
        · apply forall_trans
          · intro t; change (1 - (t : ℝ)) * 1 + (t : ℝ) * 1 = 1; ring
          · intro t; change (1 - (t : ℝ)) * 1 + (t : ℝ) * 1 = 1; ring
        · intro t; change (1 - (t : ℝ)) * 1 + (t : ℝ) * 1 = 1; ring
      · intro t; change (1 - (t : ℝ)) * 1 + (t : ℝ) * 1 = 1; ring
    let H : ContinuousMap.Homotopy (αFree g i).toContinuousMap
        ((αFree g i).map (reflectZ g).continuous).toContinuousMap :=
      { toFun := fun p =>
          mkSurf ((αFree g i p.2).1.1 0) ((αFree g i p.2).1.1 1) (1 - (p.1 : ℝ))
            (mem_handlebody_v3.mpr ⟨(αFree g i p.2).1.2.1, (αFree g i p.2).1.2.2.1,
              ⟨by linarith [p.1.2.2], by linarith [p.1.2.1]⟩, (αFree g i p.2).1.2.2.2.2⟩)
            (onBoundary_v3.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, (hα_wall p.2).1, (hα_wall p.2).2⟩)))))))
        continuous_toFun := surf_continuous_mk _ _ _
          ((coord_continuous 0).comp ((αFree g i).continuous.comp continuous_snd))
          ((coord_continuous 1).comp ((αFree g i).continuous.comp continuous_snd))
          (continuous_const.sub (continuous_subtype_val.comp continuous_fst)) _ _
        map_zero_left := fun t => surf_ext rfl rfl (by
          change 1 - (0 : ℝ) = (αFree g i t).1.1 2
          rw [hα_z t]; ring)
        map_one_left := fun t => surf_ext rfl rfl (by
          change 1 - (1 : ℝ) = 1 - (αFree g i t).1.1 2
          rw [hα_z t]) }
    have hH0 : ∀ s : I, H (s, 0) = rvert s := fun s =>
      surf_ext
        (by change (αFree g i 0).1.1 0 = (1 - (s : ℝ)) * (αStart g i).1.1 0 + (s : ℝ) * (αStart g i).1.1 0
            rw [(αFree g i).source]; ring)
        (by change (αFree g i 0).1.1 1 = (1 - (s : ℝ)) * (αStart g i).1.1 1 + (s : ℝ) * (αStart g i).1.1 1
            rw [(αFree g i).source]; ring)
        (by change 1 - (s : ℝ) = (1 - (s : ℝ)) * 1 + (s : ℝ) * (1 - 1); ring)
    have hH1 : ∀ s : I, H (s, 1) = rvert s := fun s =>
      surf_ext
        (by change (αFree g i 1).1.1 0 = (1 - (s : ℝ)) * (αStart g i).1.1 0 + (s : ℝ) * (αStart g i).1.1 0
            rw [(αFree g i).target]; ring)
        (by change (αFree g i 1).1.1 1 = (1 - (s : ℝ)) * (αStart g i).1.1 1 + (s : ℝ) * (αStart g i).1.1 1
            rw [(αFree g i).target]; ring)
        (by change 1 - (s : ℝ) = (1 - (s : ℝ)) * 1 + (s : ℝ) * (1 - 1); ring)
    let φA : FundamentalGroup (Surf g) (αStart g i) →* G2 := conjHom φ (toαStart g i)
    have hfree := hom_free_homotopy_eq φA rvert (αFree g i)
      ((αFree g i).map (reflectZ g).continuous) H hH0 hH1
    have hmap_eq : φZ ⟦αLoop g i⟧ = φ ⟦(((toαStart g i).map (reflectZ g).continuous).cast hfix.symm rfl |>.trans
        ((αFree g i).map (reflectZ g).continuous)).trans
        (((toαStart g i).map (reflectZ g).continuous).cast hfix.symm rfl).symm⟧ := by
      have h1 := FundamentalGroup.mapOfEq_apply rZMap hfix (Path.Homotopic.Quotient.mk (αLoop g i))
      change φ (FundamentalGroup.mapOfEq rZMap hfix (Path.Homotopic.Quotient.mk (αLoop g i))) = _
      rw [h1]
      congr 1
      change ((Path.Homotopic.Quotient.mk (αLoop g i)).map rZMap).cast hfix.symm hfix.symm =
        Path.Homotopic.Quotient.mk _
      rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
      congr 1
      apply Path.ext; funext t
      change reflectZ g (((toαStart g i).trans (αFree g i)).trans (toαStart g i).symm t) =
        ((((toαStart g i).map (reflectZ g).continuous).cast hfix.symm rfl |>.trans
          ((αFree g i).map (reflectZ g).continuous)).trans
          (((toαStart g i).map (reflectZ g).continuous).cast hfix.symm rfl).symm) t
      simp only [Path.trans_apply]
      by_cases h1 : (t : ℝ) ≤ 1 / 2
      · rw [dif_pos h1, dif_pos h1]
        by_cases h2 : 2 * (t : ℝ) ≤ 1 / 2
        · rw [dif_pos h2, dif_pos h2]; rfl
        · rw [dif_neg h2, dif_neg h2]; rfl
      · rw [dif_neg h1, dif_neg h1]; rfl
    rw [hmap_eq]
    rw [hom_conj_eq φ (((toαStart g i).map (reflectZ g).continuous).cast hfix.symm rfl)
      ((toαStart g i).trans rvert)]
    have hL : φA ⟦αFree g i⟧ = φ ⟦αLoop g i⟧ := conjHom_apply φ (toαStart g i) (αFree g i)
    have hR : φA ⟦(rvert.trans ((αFree g i).map (reflectZ g).continuous)).trans rvert.symm⟧ =
        φ ⟦(((toαStart g i).trans rvert).trans ((αFree g i).map (reflectZ g).continuous)).trans
          ((toαStart g i).trans rvert).symm⟧ := by
      rw [conjHom_apply]
      congr 1
      change Path.Homotopic.Quotient.mk _ = Path.Homotopic.Quotient.mk _
      simp only [Path.trans_symm, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc]
    rw [← hR, ← hfree, hL, hα i]
  have hγZ : ∀ t, ((γ.map (reflectZ g).continuous).cast hfix.symm hfix.symm) t ∈ T_set g := by
    intro t
    have ht : (γ t).1.1 2 < 1 := hγ t
    change 0 < 1 - (γ t).1.1 2
    linarith
  have hvan := vanish_on_T g φZ hαZ ((γ.map (reflectZ g).continuous).cast hfix.symm hfix.symm) hγZ
  have hinv : φZ ⟦(γ.map (reflectZ g).continuous).cast hfix.symm hfix.symm⟧ = φ ⟦γ⟧ := by
    have h1 := FundamentalGroup.mapOfEq_apply rZMap hfix
      (Path.Homotopic.Quotient.mk ((γ.map (reflectZ g).continuous).cast hfix.symm hfix.symm))
    change φ (FundamentalGroup.mapOfEq rZMap hfix
      (Path.Homotopic.Quotient.mk ((γ.map (reflectZ g).continuous).cast hfix.symm hfix.symm))) = φ ⟦γ⟧
    rw [h1]
    congr 1
    change ((Path.Homotopic.Quotient.mk ((γ.map (reflectZ g).continuous).cast hfix.symm hfix.symm)).map
      rZMap).cast hfix.symm hfix.symm = Path.Homotopic.Quotient.mk γ
    rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
    congr 1; apply Path.ext; funext t; exact (reflectZ g).apply_symm_apply (γ t)
  rw [← hinv]
  exact hvan

/-- Main injectivity theorem: if `φ : π₁(Surf g) →* G2` vanishes on all `αLoop g i` and `βLoop g i`,
then `φ = 1`. -/
private lemma vanish_of_α_β (g : ℕ) (φ : FundamentalGroup (Surf g) (basePt g) →* G2)
    (hα : ∀ i : Fin g, φ ⟦αLoop g i⟧ = 1)
    (hβ : ∀ i : Fin g, φ ⟦βLoop g i⟧ = 1) :
    φ = 1 := by
  ext x
  change φ x = 1
  obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective (x₀ := basePt g) (x₁ := basePt g) x
  change φ ⟦γ⟧ = 1
  have hbT : basePt g ∈ T_set g := by change (0 : ℝ) < 1 / 2; norm_num
  have hbB : basePt g ∈ B_set g := by change (1 / 2 : ℝ) < 1; norm_num
  refine van_kampen_two_open (T_set g) (B_set g) (isOpen_T_set g) (isOpen_B_set g)
    hbT hbB (isPathConnected_T_set g) (isPathConnected_B_set g)
    (cyl g) (cyl_sub g) (cyl_cov g) (isPathConnected_cyl g) (cylPt g) (cylPt_mem g)
    φ (vanish_on_T g φ hα) (vanish_on_B g φ hα) ?_ γ (fun t => by
      rcases lt_or_ge (0 : ℝ) ((γ t).1.1 2) with h | h
      · exact Or.inl h
      · exact Or.inr (show (γ t).1.1 2 < 1 by linarith))
  intro k
  by_cases hk : k.val = 0
  · have hpt : cylPt g k = basePt g := by simp [cylPt, hk]
    rw [hpt]
    exact ⟨Path.refl _, Path.refl _, fun _ => hbT, fun _ => hbB, by
      rw [hom_trans_mul, hom_symm_inv, hom_refl, inv_one, mul_one]⟩
  · let i : Fin g := ⟨k.val - 1, by omega⟩
    have hcx : (cylPt g k).1.1 0 = 3 * (i.val : ℝ) + 3 / 2 := by simp [cylPt, hk, i, mkSurf_0]
    have hcy : (cylPt g k).1.1 1 = 1 := by simp [cylPt, hk, mkSurf_1]
    have hcz : (cylPt g k).1.1 2 = 1 / 2 := by simp [cylPt, hk, mkSurf_2]
    let e3a : Path (β_q11 g i) (cylPt g k) := vertSeg (by rw [hcx]; rfl) (by rw [hcy]; rfl)
      (Or.inr (Or.inr (Or.inr (Or.inr ⟨i,
        ⟨by change 3 * (i.val : ℝ) + 1 ≤ 3 * (i.val : ℝ) + 3 / 2; linarith,
         by change 3 * (i.val : ℝ) + 3 / 2 ≤ 3 * (i.val : ℝ) + 2; linarith⟩,
        ⟨le_rfl, by change (1 : ℝ) ≤ 2; norm_num⟩⟩))))
    let e3b : Path (cylPt g k) (β_q10 g i) := vertSeg (by rw [hcx]; rfl) (by rw [hcy]; rfl)
      (Or.inr (Or.inr (Or.inr (Or.inr ⟨i,
        ⟨by rw [hcx]; linarith, by rw [hcx]; linarith⟩,
        ⟨by rw [hcy], by rw [hcy]; norm_num⟩⟩))))
    let uk : Path (basePt g) (cylPt g k) := (toβStart g i).trans (((β_e1 g i).trans (β_e2 g i)).trans e3a)
    let vk : Path (basePt g) (cylPt g k) :=
      (toβStart g i).trans ((β_e5 g i).symm.trans ((β_e4 g i).symm.trans e3b.symm))
    have huk : ∀ t, uk t ∈ T_set g := by
      apply forall_trans
      · intro t; change 0 < (1 - (t : ℝ)) * (1 / 2) + (t : ℝ) * (1 / 2); linarith
      · apply forall_trans
        · apply forall_trans
          · intro t; have h0 := t.2.1; have h1 := t.2.2
            change 0 < (1 - (t : ℝ)) * (1 / 2) + (t : ℝ) * 1; nlinarith
          · intro t; change 0 < (1 - (t : ℝ)) * 1 + (t : ℝ) * 1; linarith
        · intro t; have h0 := t.2.1; have h1 := t.2.2
          change 0 < (1 - (t : ℝ)) * 1 + (t : ℝ) * (cylPt g k).1.1 2; rw [hcz]; nlinarith
    have hvk : ∀ t, vk t ∈ B_set g := by
      apply forall_trans
      · intro t; change (1 - (t : ℝ)) * (1 / 2) + (t : ℝ) * (1 / 2) < 1; linarith
      · apply forall_trans
        · apply forall_symm
          intro t; have h0 := t.2.1; have h1 := t.2.2
          change (1 - (t : ℝ)) * 0 + (t : ℝ) * (1 / 2) < 1; nlinarith
        · apply forall_trans
          · apply forall_symm
            intro t; change (1 - (t : ℝ)) * 0 + (t : ℝ) * 0 < 1; linarith
          · apply forall_symm
            intro t; have h0 := t.2.1; have h1 := t.2.2
            change (1 - (t : ℝ)) * (cylPt g k).1.1 2 + (t : ℝ) * 0 < 1; rw [hcz]; nlinarith
    refine ⟨uk, vk, huk, hvk, ?_⟩
    have he3_eq : e3a.trans e3b = β_e3 g i := by
      apply Path.ext; funext t
      apply surf_ext
      · rw [Path.trans_apply]; split_ifs
        · change (1 - 2 * (t : ℝ)) * (3 * (i.val : ℝ) + 3 / 2) + 2 * (t : ℝ) * (cylPt g k).1.1 0 =
            (1 - (t : ℝ)) * (3 * (i.val : ℝ) + 3 / 2) + (t : ℝ) * (3 * (i.val : ℝ) + 3 / 2)
          rw [hcx]; ring
        · change (1 - (2 * (t : ℝ) - 1)) * (cylPt g k).1.1 0 + (2 * (t : ℝ) - 1) * (3 * (i.val : ℝ) + 3 / 2) =
            (1 - (t : ℝ)) * (3 * (i.val : ℝ) + 3 / 2) + (t : ℝ) * (3 * (i.val : ℝ) + 3 / 2)
          rw [hcx]; ring
      · rw [Path.trans_apply]; split_ifs
        · change (1 - 2 * (t : ℝ)) * 1 + 2 * (t : ℝ) * (cylPt g k).1.1 1 = (1 - (t : ℝ)) * 1 + (t : ℝ) * 1
          rw [hcy]; ring
        · change (1 - (2 * (t : ℝ) - 1)) * (cylPt g k).1.1 1 + (2 * (t : ℝ) - 1) * 1 = (1 - (t : ℝ)) * 1 + (t : ℝ) * 1
          rw [hcy]; ring
      · rw [Path.trans_apply]; split_ifs
        · change (1 - 2 * (t : ℝ)) * 1 + 2 * (t : ℝ) * (cylPt g k).1.1 2 = (1 - (t : ℝ)) * 1 + (t : ℝ) * 0
          rw [hcz]; ring
        · change (1 - (2 * (t : ℝ) - 1)) * (cylPt g k).1.1 2 + (2 * (t : ℝ) - 1) * 0 = (1 - (t : ℝ)) * 1 + (t : ℝ) * 0
          rw [hcz]; ring
    have hloop_hom : (⟦uk.trans vk.symm⟧ : FundamentalGroup (Surf g) (basePt g)) = ⟦βLoop g i⟧ := by
      change Path.Homotopic.Quotient.mk _ = Path.Homotopic.Quotient.mk _
      dsimp only [uk, vk, βLoop, βFree]
      simp only [Path.trans_symm, Path.symm_symm, Path.Homotopic.Quotient.mk_trans,
        Path.Homotopic.Quotient.trans_assoc]
      have hq3 : (Path.Homotopic.Quotient.mk e3a).trans (Path.Homotopic.Quotient.mk e3b) =
          Path.Homotopic.Quotient.mk (β_e3 g i) := by
        rw [← Path.Homotopic.Quotient.mk_trans, he3_eq]
      rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk e3a) (Path.Homotopic.Quotient.mk e3b),
        hq3]
    rw [hloop_hom, hβ i]

/-! ### Part 9: Bijection `Hom(π₁(Surf g), G2) ≃ (Fin g → ZMod 2) × (Fin g → ZMod 2)` and Genus Invariance -/

private noncomputable def evalEquiv (g : ℕ) :
    (FundamentalGroup (Surf g) (basePt g) →* G2) ≃ (Fin g → ZMod 2) × (Fin g → ZMod 2) :=
  Equiv.ofBijective
    (fun φ => (fun i => Multiplicative.toAdd (φ ⟦αLoop g i⟧),
               fun i => Multiplicative.toAdd (φ ⟦βLoop g i⟧)))
    ⟨by
      -- Injectivity
      intro φ₁ φ₂ hEq
      have hα : ∀ i : Fin g, (φ₁ * φ₂⁻¹) ⟦αLoop g i⟧ = 1 := by
        intro i
        have hi : Multiplicative.toAdd (φ₁ ⟦αLoop g i⟧) = Multiplicative.toAdd (φ₂ ⟦αLoop g i⟧) :=
          congrFun (congrArg Prod.fst hEq) i
        have h' : φ₁ ⟦αLoop g i⟧ = φ₂ ⟦αLoop g i⟧ := Multiplicative.toAdd.injective hi
        change φ₁ ⟦αLoop g i⟧ * (φ₂ ⟦αLoop g i⟧)⁻¹ = 1
        rw [h', mul_inv_cancel]
      have hβ : ∀ i : Fin g, (φ₁ * φ₂⁻¹) ⟦βLoop g i⟧ = 1 := by
        intro i
        have hi : Multiplicative.toAdd (φ₁ ⟦βLoop g i⟧) = Multiplicative.toAdd (φ₂ ⟦βLoop g i⟧) :=
          congrFun (congrArg Prod.snd hEq) i
        have h' : φ₁ ⟦βLoop g i⟧ = φ₂ ⟦βLoop g i⟧ := Multiplicative.toAdd.injective hi
        change φ₁ ⟦βLoop g i⟧ * (φ₂ ⟦βLoop g i⟧)⁻¹ = 1
        rw [h', mul_inv_cancel]
      have htriv : φ₁ * φ₂⁻¹ = 1 := vanish_of_α_β g (φ₁ * φ₂⁻¹) hα hβ
      exact eq_of_mul_inv_eq_one htriv,
     by
      -- Surjectivity
      rintro ⟨u, v⟩
      let φ : FundamentalGroup (Surf g) (basePt g) →* G2 :=
        (∏ i : Fin g, (if u i = 1 then circleHom g (mapF g i) else 1)) *
        (∏ i : Fin g, (if v i = 1 then circleHom g (mapH g i) else 1))
      refine ⟨φ, Prod.ext ?_ ?_⟩
      · funext j
        have hprod : ∀ (S : Finset (Fin g)) (F : Fin g → (FundamentalGroup (Surf g) (basePt g) →* G2))
            (x : FundamentalGroup (Surf g) (basePt g)),
            (∏ i ∈ S, F i) x = ∏ i ∈ S, F i x := by
          intro S F x
          classical
          induction S using Finset.induction_on with
          | empty => simp
          | insert a s ha ih => simp [Finset.prod_insert ha, ih]
        let xα : FundamentalGroup (Surf g) (basePt g) := Path.Homotopic.Quotient.mk (αLoop g j)
        change Multiplicative.toAdd (φ xα) = u j
        dsimp only [φ]
        rw [MonoidHom.mul_apply, hprod, hprod]
        have hH1 : (∏ i : Fin g, (if v i = 1 then circleHom g (mapH g i) else 1) xα) = 1 := by
          refine Finset.prod_eq_one fun i _ => ?_
          split_ifs
          · exact mapH_on_α g i j
          · rfl
        rw [hH1, mul_one]
        rw [Finset.prod_eq_single j]
        · split_ifs with huj
          · have hf : circleHom g (mapF g j) xα = Multiplicative.ofAdd (1 : ZMod 2) := by
              simpa [xα] using mapF_on_α g j j
            rw [hf, huj]; rfl
          · have huj0 : u j = 0 := (by decide : ∀ a : ZMod 2, a ≠ 1 → a = 0) (u j) huj
            rw [huj0]; rfl
        · intro i _ hij
          split_ifs
          · have hf : circleHom g (mapF g i) xα = 1 := by
              simpa [xα, if_neg hij] using mapF_on_α g i j
            exact hf
          · rfl
        · intro hj; exact (hj (Finset.mem_univ j)).elim
      · funext j
        have hprod : ∀ (S : Finset (Fin g)) (F : Fin g → (FundamentalGroup (Surf g) (basePt g) →* G2))
            (x : FundamentalGroup (Surf g) (basePt g)),
            (∏ i ∈ S, F i) x = ∏ i ∈ S, F i x := by
          intro S F x
          classical
          induction S using Finset.induction_on with
          | empty => simp
          | insert a s ha ih => simp [Finset.prod_insert ha, ih]
        let xβ : FundamentalGroup (Surf g) (basePt g) := Path.Homotopic.Quotient.mk (βLoop g j)
        change Multiplicative.toAdd (φ xβ) = v j
        dsimp only [φ]
        rw [MonoidHom.mul_apply, hprod, hprod]
        have hF1 : (∏ i : Fin g, (if u i = 1 then circleHom g (mapF g i) else 1) xβ) = 1 := by
          refine Finset.prod_eq_one fun i _ => ?_
          split_ifs
          · exact mapF_on_β g i j
          · rfl
        rw [hF1, one_mul]
        rw [Finset.prod_eq_single j]
        · split_ifs with hvj
          · have hh : circleHom g (mapH g j) xβ = Multiplicative.ofAdd (1 : ZMod 2) := by
              simpa [xβ] using mapH_on_β g j j
            rw [hh, hvj]; rfl
          · have hvj0 : v j = 0 := (by decide : ∀ a : ZMod 2, a ≠ 1 → a = 0) (v j) hvj
            rw [hvj0]; rfl
        · intro i _ hij
          split_ifs
          · have hh : circleHom g (mapH g i) xβ = 1 := by
              simpa [xβ, if_neg hij] using mapH_on_β g i j
            exact hh
          · rfl
        · intro hj; exact (hj (Finset.mem_univ j)).elim⟩

private lemma fundamentalGroup_iso_of_homeomorph {g h : ℕ} (e : Surf g ≃ₜ Surf h) :
    Nonempty (FundamentalGroup (Surf g) (basePt g) ≃* FundamentalGroup (Surf h) (basePt h)) := by
  have : PathConnectedSpace (Surf h) := isPathConnected_surf h
  let p : Path (e (basePt g)) (basePt h) := PathConnectedSpace.somePath (e (basePt g)) (basePt h)
  let eMap : C(Surf g, Surf h) := ⟨e, e.continuous⟩
  let eInvMap : C(Surf h, Surf g) := ⟨e.symm, e.symm.continuous⟩
  let eq1 : FundamentalGroup (Surf g) (basePt g) ≃* FundamentalGroup (Surf h) (e (basePt g)) :=
    { toFun := FundamentalGroup.mapOfEq eMap rfl
      invFun := FundamentalGroup.mapOfEq eInvMap (e.symm_apply_apply (basePt g))
      left_inv := fun x => by
        obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective (x₀ := basePt g) (x₁ := basePt g) x
        simp only [FundamentalGroup.mapOfEq_apply, Path.Homotopic.Quotient.cast_rfl_rfl]
        rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_map,
          ← Path.Homotopic.Quotient.mk_cast]
        congr 1; apply Path.ext; funext t; exact e.symm_apply_apply (γ t)
      right_inv := fun x => by
        obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective (x₀ := e (basePt g)) (x₁ := e (basePt g)) x
        simp only [FundamentalGroup.mapOfEq_apply, Path.Homotopic.Quotient.cast_rfl_rfl]
        rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast,
          ← Path.Homotopic.Quotient.mk_map]
        congr 1; apply Path.ext; funext t; exact e.apply_symm_apply (γ t)
      map_mul' := (FundamentalGroup.mapOfEq eMap rfl).map_mul }
  exact ⟨eq1.trans (FundamentalGroup.fundamentalGroupMulEquivOfPath p)⟩

theorem handlebody_genus_unique (g h : ℕ) (he : Nonempty (Surf g ≃ₜ Surf h)) : g = h := by
  rcases he with ⟨e⟩
  rcases fundamentalGroup_iso_of_homeomorph e with ⟨iso⟩
  let homEquiv : (FundamentalGroup (Surf g) (basePt g) →* G2) ≃
      (FundamentalGroup (Surf h) (basePt h) →* G2) :=
    { toFun := fun φ => φ.comp iso.symm.toMonoidHom
      invFun := fun ψ => ψ.comp iso.toMonoidHom
      left_inv := fun φ => by ext x; simp
      right_inv := fun ψ => by ext x; simp }
  let finEquiv : ((Fin g → ZMod 2) × (Fin g → ZMod 2)) ≃
      ((Fin h → ZMod 2) × (Fin h → ZMod 2)) :=
    (evalEquiv g).symm.trans (homEquiv.trans (evalEquiv h))
  have hcard : Fintype.card ((Fin g → ZMod 2) × (Fin g → ZMod 2)) =
      Fintype.card ((Fin h → ZMod 2) × (Fin h → ZMod 2)) :=
    Fintype.card_congr finEquiv
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card, ← pow_add] at hcard
  have heq : g + g = h + h := Nat.pow_right_injective (by norm_num : 1 < 2) hcard
  omega

end

end OMA.HandlebodyGenus

theorem OMA.solution : OMA.R_opg_rank_vs_genus_R1_H1_R1.H3 :=
  OMA.HandlebodyGenus.handlebody_genus_unique
