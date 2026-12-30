import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1

/-!
# Proof of `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H4.R1.H3.R1.H3.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2`

Closes `|P| <= 3`, `WL = 7`, and `WL = 8 (K1)` peeling branches for `n = 13, n_4 = 5, n_3 = 6`.
-/

section

open Finset E19H43Core E19L1H1Core E19L1H1H2
open scoped Classical

namespace E19L1H1H2_H2

structure CtxH2 where
  L : Finset (Finset (Fin 13))
  hsize : ∀ a ∈ L, 2 ≤ a.card
  hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1
  hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e
  hW12 : 12 ≤ ((L.filter fun b => 3 ≤ b.card).biUnion id).card
  hb4 : ∀ b ∈ L, b.card ≤ 4
  hn4 : (L.filter fun b => b.card = 4).card = 5
  hn3_eq : (L.filter fun b => b.card = 3).card = 6
  c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7
  hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B
  S : Fin 7 → Finset (Fin 13)
  hS_def : ∀ c, S c = ((L.filter fun b => 3 ≤ b.card).attach.filter fun A => c3 A = c).biUnion fun A => A.1
  a : Fin 7 → ℕ
  b : Fin 7 → ℕ
  w : Fin 7 → ℕ
  ha_def : ∀ c, a c = ((L.filter fun b => 3 ≤ b.card).attach.filter fun A => c3 A = c ∧ A.1.card = 4).card
  hb_def : ∀ c, b c = ((L.filter fun b => 3 ≤ b.card).attach.filter fun A => c3 A = c ∧ A.1.card = 3).card
  hw_def : ∀ c, w c = (S c).card
  hw_ab : ∀ c, w c = 4 * a c + 3 * b c
  hcnt_ab : ∀ c, ((L.filter fun b => 3 ≤ b.card).attach.filter fun A => c3 A = c).card = a c + b c
  ha_le2 : ∀ c, a c ≤ 2
  hsum_a : ∑ c : Fin 7, a c = 5
  hsum_b : ∑ c : Fin 7, b c = 6
  hw_ge3 : ∀ c, 3 ≤ w c
  hw_split : ∀ c, w c ≤ 4 ∨ 6 ≤ w c
  hH_le4 : (univ.filter fun c : Fin 7 => 6 ≤ w c).card ≤ 4
  hL_ge3 : 3 ≤ (univ.filter fun c : Fin 7 => w c ≤ 4).card
  h11_le2 : (univ.filter fun c : Fin 7 => 11 ≤ w c).card ≤ 2
  h11_pair : ∀ c₁ c₂ : Fin 7, c₁ ≠ c₂ → 11 ≤ w c₁ → 11 ≤ w c₂ →
    w c₁ = 11 ∧ w c₂ = 11 ∧ a c₁ = 2 ∧ a c₂ = 2 ∧ b c₁ = 1 ∧ b c₂ = 1 ∧
    (∀ c : Fin 7, c ≠ c₁ → c ≠ c₂ → w c ≤ 4)
  hinter_all : ∀ c₁ c₂ : Fin 7, c₁ ≠ c₂ → (S c₁ ∩ S c₂).Nonempty
  hw2min : ∀ (c₁ c₂ : Fin 7) (A : ↑(L.filter fun b => 3 ≤ b.card)),
    c3 A = c₁ → w c₂ + A.1.card < w c₁ → (A.1 ∩ S c₂).Nonempty
  hlight_sing : ∀ c, w c ≤ 4 → ((L.filter fun b => 3 ≤ b.card).attach.filter fun A => c3 A = c).card = 1
  s : Fin 13
  P : Finset (Fin 13)
  F : Finset (Fin 13)
  hP_def : P = univ.filter fun v : Fin 13 =>
    2 * (L.filter fun b => b.card = 4 ∧ v ∈ b).card + (L.filter fun b => b.card = 3 ∧ v ∈ b).card ≤ 3
  hsF : s ∈ F
  hFsub : F ⊆ P
  hsmax : ∀ v ∈ P, (L.filter fun e => e.card = 2 ∧ v ∈ e).card ≤ (L.filter fun e => e.card = 2 ∧ s ∈ e).card
  hF_ge2 : 4 ≤ P.card → 2 ≤ F.card
  hF_q2 : (∃ u ∈ P.erase s, 2 ≤ 2 * (L.filter fun b => b.card = 4 ∧ u ∈ b).card +
    (L.filter fun b => b.card = 3 ∧ u ∈ b).card) → 2 ≤ F.card
  hF_blk3 : ∀ b ∈ L.filter fun b => 3 ≤ b.card,
    2 ≤ (b ∩ (P.filter fun v => 2 ≤ 2 * (L.filter fun b => b.card = 4 ∧ v ∈ b).card +
      (L.filter fun b => b.card = 3 ∧ v ∈ b).card)).card →
    F.card = P.card ∨ (b ∩ (P.filter fun v => 2 ≤ 2 * (L.filter fun b => b.card = 4 ∧ v ∈ b).card +
      (L.filter fun b => b.card = 3 ∧ v ∈ b).card)).card + 1 ≤ F.card
  hF_blk : ∀ b ∈ L.filter fun b => b.card = 4, 2 ≤ (b ∩ P).card → F.card = P.card ∨ (b ∩ P).card + 1 ≤ F.card
  hP_le6 : P.card ≤ 6
  need : Fin 13 → ℕ
  hneed_def : ∀ v, need v = if v ∈ P then
    (if v ∈ F then (L.filter fun e => e.card = 2 ∧ v ∈ e).card - 6 else (L.filter fun e => e.card = 2 ∧ v ∈ e).card - 5) else 0
  A : Fin 7 → Finset (Fin 13)
  hAsub : ∀ c, A c ⊆ P
  hAval : ∀ c, ∀ v ∈ A c, v ∉ S c ∧ 1 ≤ ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S c)).card
  hAdeg : ∀ v ∈ P, (univ.filter fun c : Fin 7 => v ∈ A c).card = need v
  hmove : ∀ c₁ c₂ : Fin 7, ∀ v ∈ A c₁, v ∉ S c₂ → v ∉ A c₂ →
    1 ≤ ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S c₂)).card →
    (w c₁ + (A c₁).card ≤ w c₂ + (A c₂).card + 1) ∧
    (6 ≤ w c₁ → w c₂ ≤ 4 → w c₁ + (A c₁).card ≤ w c₂ + (A c₂).card) ∧
    (w c₁ ≤ 4 → w c₂ ≤ 4 → w c₁ + (A c₁).card = w c₂ + (A c₂).card + 1 → v ∉ F →
      w c₁ + (A c₁ \ F).card ≤ w c₂ + (A c₂ \ F).card + 1)
  hswap2 : ∀ c₁ c₂ : Fin 7, w c₁ ≤ 4 → w c₂ ≤ 4 →
    ∀ v ∈ A c₁, v ∉ F → v ∉ S c₂ → v ∉ A c₂ →
      1 ≤ ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S c₂)).card →
    ∀ f ∈ A c₂, f ∈ F → f ∉ S c₁ → f ∉ A c₁ →
      1 ≤ ((L.filter fun e => e.card = 2 ∧ f ∈ e).filter fun e => Disjoint e (S c₁)).card →
    w c₁ + (A c₁ \ F).card ≤ w c₂ + (A c₂ \ F).card + 1
  hsumW_P4 : P.card = 4 → ∑ c : Fin 7, (w c + (A c).card) ≤ 52
  hsumW_P5 : 5 ≤ P.card → ∑ c : Fin 7, (w c + (A c).card) ≤ 51

namespace CtxH2

abbrev L3 (ctx : CtxH2) : Finset (Finset (Fin 13)) := ctx.L.filter fun b => 3 ≤ b.card
def d4 (ctx : CtxH2) (v : Fin 13) : ℕ := (ctx.L.filter fun b => b.card = 4 ∧ v ∈ b).card
def d3 (ctx : CtxH2) (v : Fin 13) : ℕ := (ctx.L.filter fun b => b.card = 3 ∧ v ∈ b).card
def d2 (ctx : CtxH2) (v : Fin 13) : ℕ := (ctx.L.filter fun e => e.card = 2 ∧ v ∈ e).card
def W (ctx : CtxH2) (c : Fin 7) : ℕ := ctx.w c + (ctx.A c).card
def Wnf (ctx : CtxH2) (c : Fin 7) : ℕ := ctx.w c + (ctx.A c \ ctx.F).card
def avail (ctx : CtxH2) (v : Fin 13) (c : Fin 7) : ℕ :=
  ((ctx.L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (ctx.S c)).card
def Active (ctx : CtxH2) : Finset (Fin 7) := univ.filter fun c => (ctx.A c).Nonempty
def Light (ctx : CtxH2) : Finset (Fin 7) := univ.filter fun c => ctx.w c ≤ 4
def Heavy (ctx : CtxH2) : Finset (Fin 7) := univ.filter fun c => 6 ≤ ctx.w c

lemma sumW_P4 (ctx : CtxH2) (h : ctx.P.card = 4) : ∑ c : Fin 7, ctx.W c ≤ 52 := ctx.hsumW_P4 h
lemma sumW_P5 (ctx : CtxH2) (h : 5 ≤ ctx.P.card) : ∑ c : Fin 7, ctx.W c ≤ 51 := ctx.hsumW_P5 h
lemma move1 (ctx : CtxH2) {c₁ c₂ : Fin 7} {v : Fin 13} (hv1 : v ∈ ctx.A c₁)
    (hvS2 : v ∉ ctx.S c₂) (hvA2 : v ∉ ctx.A c₂) (hav2 : 1 ≤ ctx.avail v c₂) :
    ctx.W c₁ ≤ ctx.W c₂ + 1 := (ctx.hmove c₁ c₂ v hv1 hvS2 hvA2 hav2).1
lemma moveH (ctx : CtxH2) {c₁ c₂ : Fin 7} {v : Fin 13} (hv1 : v ∈ ctx.A c₁)
    (hvS2 : v ∉ ctx.S c₂) (hvA2 : v ∉ ctx.A c₂) (hav2 : 1 ≤ ctx.avail v c₂)
    (h1 : 6 ≤ ctx.w c₁) (h2 : ctx.w c₂ ≤ 4) :
    ctx.W c₁ ≤ ctx.W c₂ := (ctx.hmove c₁ c₂ v hv1 hvS2 hvA2 hav2).2.1 h1 h2
lemma moveNF (ctx : CtxH2) {c₁ c₂ : Fin 7} {v : Fin 13} (hv1 : v ∈ ctx.A c₁)
    (hvS2 : v ∉ ctx.S c₂) (hvA2 : v ∉ ctx.A c₂) (hav2 : 1 ≤ ctx.avail v c₂)
    (h1 : ctx.w c₁ ≤ 4) (h2 : ctx.w c₂ ≤ 4) (hEq : ctx.W c₁ = ctx.W c₂ + 1) (hvnF : v ∉ ctx.F) :
    ctx.Wnf c₁ ≤ ctx.Wnf c₂ + 1 := (ctx.hmove c₁ c₂ v hv1 hvS2 hvA2 hav2).2.2 h1 h2 hEq hvnF
lemma swap2NF (ctx : CtxH2) {c₁ c₂ : Fin 7} (h1 : ctx.w c₁ ≤ 4) (h2 : ctx.w c₂ ≤ 4)
    {v : Fin 13} (hv1 : v ∈ ctx.A c₁) (hvnF : v ∉ ctx.F) (hvS2 : v ∉ ctx.S c₂) (hvA2 : v ∉ ctx.A c₂)
    (hav2 : 1 ≤ ctx.avail v c₂)
    {f : Fin 13} (hf2 : f ∈ ctx.A c₂) (hfF : f ∈ ctx.F) (hfS1 : f ∉ ctx.S c₁) (hfA1 : f ∉ ctx.A c₁)
    (haf1 : 1 ≤ ctx.avail f c₁) :
    ctx.Wnf c₁ ≤ ctx.Wnf c₂ + 1 :=
  ctx.hswap2 c₁ c₂ h1 h2 v hv1 hvnF hvS2 hvA2 hav2 f hf2 hfF hfS1 hfA1 haf1

def pastA (ctx : CtxH2) (U : Finset (Fin 7)) (c : Fin 7) (v : Fin 13) : ℕ :=
  (U.filter fun c' => c' ≠ c ∧ v ∈ ctx.A c').card

def prevFree (ctx : CtxH2) (U : Finset (Fin 7)) (c : Fin 7) (v : Fin 13) : ℕ :=
  (U.filter fun c' => c' ≠ c ∧ v ∉ ctx.S c').card

def loss (ctx : CtxH2) (U : Finset (Fin 7)) (c : Fin 7) (v : Fin 13) : ℕ :=
  min (ctx.prevFree U c v) (ctx.pastA U c v)

def score (ctx : CtxH2) (U : Finset (Fin 7)) (c : Fin 7) (v : Fin 13) : ℕ :=
  ctx.avail v c - ctx.loss U c v

def saved (ctx : CtxH2) (U : Finset (Fin 7)) (v : Fin 13) : ℕ :=
  (univ.filter fun c' => c' ∉ U ∧ v ∈ ctx.A c').card

-- Multi-block bonus H(v, c): blocks b ∈ L3 containing v whose intersection with S c is nonempty!
def Hbonus (ctx : CtxH2) (v : Fin 13) (c : Fin 7) : ℕ :=
  (ctx.L.filter fun b => 3 ≤ b.card ∧ v ∈ b ∧ (b ∩ ctx.S c).Nonempty).card

-- Sufficient condition for c to peel last from U (matching the 4 engines of build_precover_dynamic_future_tutte!)
def CanLast (ctx : CtxH2) (U : Finset (Fin 7)) (c : Fin 7) : Prop :=
  (∀ b : ℕ, ((ctx.A c).filter fun v => ctx.score U c v ≤ b).card ≤ b) ∨
  (ctx.w c = 11 ∧ ∀ v ∈ ctx.A c, 1 + ctx.loss U c v ≤ ctx.avail v c) ∨
  (ctx.w c ≤ 4 ∧ (ctx.A c).card = 4 ∧
    (∀ v ∈ ctx.A c, (ctx.L.filter fun b => 3 ≤ b.card ∧ v ∈ b).card ≤ 2) ∧
    (∀ v ∈ ctx.A c, 2 + ctx.loss U c v ≤ ctx.avail v c) ∧
    (3 ≤ ((ctx.A c).filter fun v => 3 + ctx.loss U c v ≤ ctx.avail v c).card) ∧
    (3 ≤ ((ctx.A c).filter fun v => ctx.pastA U c v = 0).card)) ∨
  (ctx.w c = 3 ∧ (ctx.A c).card = 5 ∧
    (∀ v ∈ ctx.A c, (ctx.L.filter fun b => 3 ≤ b.card ∧ v ∈ b).card ≤ 2) ∧
    (∀ v ∈ ctx.A c, 4 + ctx.loss U c v ≤ ctx.avail v c) ∧
    (∀ v ∈ ctx.A c, ctx.pastA U c v = 0))

lemma deg12 (ctx : CtxH2) (v : Fin 13) :
    ctx.d2 v + 3 * ctx.d4 v + 2 * ctx.d3 v = 12 :=
  deg_eq_12_gen ctx.L ctx.hsize ctx.hlin ctx.hcov ctx.hb4 v

lemma P_q_le3 (ctx : CtxH2) {v : Fin 13} (hv : v ∈ ctx.P) :
    2 * ctx.d4 v + ctx.d3 v ≤ 3 := by
  rw [ctx.hP_def] at hv; exact (mem_filter.mp hv).2

lemma P_d2_ge6 (ctx : CtxH2) {v : Fin 13} (hv : v ∈ ctx.P) : 6 ≤ ctx.d2 v := by
  have := ctx.P_q_le3 hv; have := ctx.deg12 v; omega

lemma dL3_eq (ctx : CtxH2) (v : Fin 13) :
    (ctx.L.filter fun b => 3 ≤ b.card ∧ v ∈ b).card = ctx.d4 v + ctx.d3 v := by
  have hu : (ctx.L.filter fun b => 3 ≤ b.card ∧ v ∈ b) =
      (ctx.L.filter fun b => b.card = 4 ∧ v ∈ b) ∪ (ctx.L.filter fun b => b.card = 3 ∧ v ∈ b) := by
    ext b; simp only [mem_filter, mem_union]; constructor
    · rintro ⟨hbL, hb3, hvb⟩; have := ctx.hb4 b hbL
      by_cases h4 : b.card = 4; exact Or.inl ⟨hbL, h4, hvb⟩; exact Or.inr ⟨hbL, by omega, hvb⟩
    · rintro (⟨hbL, h4, hvb⟩ | ⟨hbL, h3, hvb⟩) <;> exact ⟨hbL, by omega, hvb⟩
  have hd : Disjoint (ctx.L.filter fun b => b.card = 4 ∧ v ∈ b) (ctx.L.filter fun b => b.card = 3 ∧ v ∈ b) :=
    disjoint_left.mpr fun b h1 h2 => by have := (mem_filter.mp h1).2.1; have := (mem_filter.mp h2).2.1; omega
  rw [hu, card_union_of_disjoint hd]; rfl

lemma avail_ge_H (ctx : CtxH2) {v : Fin 13} {c : Fin 7} (hvS : v ∉ ctx.S c) :
    ctx.d2 v + ctx.Hbonus v c ≤ ctx.avail v c + ctx.w c := by
  rw [ctx.hw_def c]
  exact avail_ge_with_multibonus ctx.L ctx.hlin v (ctx.S c) hvS

lemma avail_light_ge2 (ctx : CtxH2) {v : Fin 13} (hvP : v ∈ ctx.P) {c : Fin 7}
    (hw4 : ctx.w c ≤ 4) (hvS : v ∉ ctx.S c) : 2 ≤ ctx.avail v c := by
  have h1 := ctx.avail_ge_H hvS; have h2 := ctx.P_d2_ge6 hvP; omega

lemma pastA_add_saved (ctx : CtxH2) {U : Finset (Fin 7)} {c : Fin 7} (hcU : c ∈ U)
    {v : Fin 13} (hvA : v ∈ ctx.A c) :
    ctx.pastA U c v + 1 + ctx.saved U v = ctx.need v := by
  have hvP : v ∈ ctx.P := ctx.hAsub c hvA
  have htot := ctx.hAdeg v hvP
  let S1 := U.filter fun c' => c' ≠ c ∧ v ∈ ctx.A c'
  let S2 := univ.filter fun c' => c' ∉ U ∧ v ∈ ctx.A c'
  have hu : (univ.filter fun c' : Fin 7 => v ∈ ctx.A c') = insert c (S1 ∪ S2) := by
    ext c'; simp only [S1, S2, mem_filter, mem_univ, true_and, mem_insert, mem_union]
    by_cases h1 : c' = c
    · subst h1; simp [hvA]
    · by_cases h2 : c' ∈ U <;> simp [h1, h2]
  have hc_not : c ∉ S1 ∪ S2 := by simp [S1, S2, hcU]
  have hd : Disjoint S1 S2 := disjoint_left.mpr fun c' h1 h2 =>
    (mem_filter.mp h2).2.1 (mem_filter.mp h1).1
  rw [hu, card_insert_of_notMem hc_not, card_union_of_disjoint hd] at htot
  change S1.card + 1 + S2.card = ctx.need v; omega

lemma pastA_le_prevFree (ctx : CtxH2) (U : Finset (Fin 7)) (c : Fin 7) (v : Fin 13) :
    ctx.pastA U c v ≤ ctx.prevFree U c v :=
  card_le_card fun c' hc' =>
    mem_filter.mpr ⟨(mem_filter.mp hc').1, (mem_filter.mp hc').2.1, (ctx.hAval c' v (mem_filter.mp hc').2.2).1⟩

lemma loss_eq_pastA (ctx : CtxH2) (U : Finset (Fin 7)) (c : Fin 7) (v : Fin 13) :
    ctx.loss U c v = ctx.pastA U c v :=
  min_eq_right (ctx.pastA_le_prevFree U c v)

-- Master score inequality: w c + score U c v >= 6 + Hbonus v c + 1_{v in F} + saved U v!
lemma master_score (ctx : CtxH2) {U : Finset (Fin 7)} {c : Fin 7} (hcU : c ∈ U)
    {v : Fin 13} (hvA : v ∈ ctx.A c) :
    6 + ctx.Hbonus v c + (if v ∈ ctx.F then 1 else 0) + ctx.saved U v ≤ ctx.w c + ctx.score U c v := by
  have hvP : v ∈ ctx.P := ctx.hAsub c hvA
  have hvS : v ∉ ctx.S c := (ctx.hAval c v hvA).1
  have hav := ctx.avail_ge_H hvS
  have hps := ctx.pastA_add_saved hcU hvA
  have hloss : ctx.loss U c v = ctx.pastA U c v := ctx.loss_eq_pastA U c v
  have hnd := ctx.hneed_def v
  rw [if_pos hvP] at hnd
  change ctx.need v = if v ∈ ctx.F then ctx.d2 v - 6 else ctx.d2 v - 5 at hnd
  have hd6 := ctx.P_d2_ge6 hvP
  dsimp only [score]; rw [hloss]; split_ifs at hnd ⊢ <;> omega

-- Hbonus lower bound from Light/w2min colors containing v!
lemma Hbonus_ge_light_and_heavy (ctx : CtxH2) (v : Fin 13) (c : Fin 7) :
    (univ.filter fun c' : Fin 7 => c' ≠ c ∧ v ∈ ctx.S c' ∧
      (ctx.w c' ≤ 4 ∨ ∃ A : ↑ctx.L3, ctx.c3 A = c' ∧ v ∈ A.1 ∧ ctx.w c + A.1.card < ctx.w c')).card ≤
    ctx.Hbonus v c := by
  let Cgood := univ.filter fun c' : Fin 7 => c' ≠ c ∧ v ∈ ctx.S c' ∧
    (ctx.w c' ≤ 4 ∨ ∃ A : ↑ctx.L3, ctx.c3 A = c' ∧ v ∈ A.1 ∧ ctx.w c + A.1.card < ctx.w c')
  have hex_b : ∀ c' ∈ Cgood, ∃ b ∈ ctx.L.filter (fun b => 3 ≤ b.card ∧ v ∈ b ∧ (b ∩ ctx.S c).Nonempty),
      ∃ hL3 : b ∈ ctx.L3, ctx.c3 ⟨b, hL3⟩ = c' := fun c' hc' => by
    obtain ⟨_, hne, hvS', hcond⟩ := mem_filter.mp hc'
    rcases hcond with hlight | ⟨A, hAc', hvA, hlt⟩
    · have hvS'_bi := ctx.hS_def c' ▸ hvS'
      obtain ⟨A, hAF, hvA⟩ := mem_biUnion.mp hvS'_bi
      have hAc' : ctx.c3 A = c' := (mem_filter.mp hAF).2
      have hS_eq : ctx.S c' = A.1 := by
        have h1 := ctx.hlight_sing c' hlight
        have hsing : (ctx.L3.attach.filter fun B => ctx.c3 B = c') = {A} := by
          obtain ⟨B, hBeq⟩ := card_eq_one.mp h1
          have hAB : A = B := mem_singleton.mp (hBeq ▸ mem_filter.mpr ⟨mem_attach _ _, hAc'⟩)
          exact hAB ▸ hBeq
        rw [ctx.hS_def c', hsing, singleton_biUnion]
      have hinter : (A.1 ∩ ctx.S c).Nonempty := hS_eq ▸ ctx.hinter_all c' c hne
      exact ⟨A.1, mem_filter.mpr ⟨(mem_filter.mp A.2).1, (mem_filter.mp A.2).2, hvA, hinter⟩, A.2, hAc'⟩
    · have hinter : (A.1 ∩ ctx.S c).Nonempty := ctx.hw2min c' c A hAc' hlt
      exact ⟨A.1, mem_filter.mpr ⟨(mem_filter.mp A.2).1, (mem_filter.mp A.2).2, hvA, hinter⟩, A.2, hAc'⟩
  let f : {c' : Fin 7 // c' ∈ Cgood} →
      {b : Finset (Fin 13) // b ∈ ctx.L.filter (fun b => 3 ≤ b.card ∧ v ∈ b ∧ (b ∩ ctx.S c).Nonempty)} :=
    fun x => ⟨(hex_b x.1 x.2).choose, (hex_b x.1 x.2).choose_spec.1⟩
  have hfinj : Function.Injective f := fun x y hxy => by
    apply Subtype.ext
    have hbx : (f x).1 = (f y).1 := congrArg Subtype.val hxy
    obtain ⟨hxL3, hxc⟩ := (hex_b x.1 x.2).choose_spec.2
    obtain ⟨hyL3, hyc⟩ := (hex_b y.1 y.2).choose_spec.2
    have hsub_eq : (⟨(f x).1, hxL3⟩ : ↑ctx.L3) = ⟨(f y).1, hyL3⟩ := Subtype.ext hbx
    rw [← hxc, ← hyc, hsub_eq]
  have hle := Fintype.card_le_of_injective f hfinj
  rw [Fintype.card_coe, Fintype.card_coe] at hle; exact hle

-- The c_out Double-Bonus Lemma!
-- Every Light c_out ∉ U with W(c_out) + 2 <= W(c) (or c Heavy and W(c_out) + 1 <= W(c))
-- contributes +1 to Hbonus v c + saved U v for EVERY v in A c!
lemma double_bonus_of_light_out (ctx : CtxH2) {U : Finset (Fin 7)} {c : Fin 7} (hcU : c ∈ U)
    {v : Fin 13} (hvA : v ∈ ctx.A c) :
    (univ.filter fun c' : Fin 7 => c' ∉ U ∧ ctx.w c' ≤ 4 ∧
      (ctx.W c' + 2 ≤ ctx.W c ∨ (6 ≤ ctx.w c ∧ ctx.W c' + 1 ≤ ctx.W c))).card ≤
    ctx.Hbonus v c + ctx.saved U v := by
  let GoodOut := univ.filter fun c' : Fin 7 => c' ∉ U ∧ ctx.w c' ≤ 4 ∧
    (ctx.W c' + 2 ≤ ctx.W c ∨ (6 ≤ ctx.w c ∧ ctx.W c' + 1 ≤ ctx.W c))
  let HitS := univ.filter fun c' : Fin 7 => c' ≠ c ∧ v ∈ ctx.S c' ∧
    (ctx.w c' ≤ 4 ∨ ∃ A : ↑ctx.L3, ctx.c3 A = c' ∧ v ∈ A.1 ∧ ctx.w c + A.1.card < ctx.w c')
  let HitA := univ.filter fun c' : Fin 7 => c' ∉ U ∧ v ∈ ctx.A c'
  have hsub : GoodOut ⊆ HitS ∪ HitA := fun c' hc' => by
    obtain ⟨_, hc'U, hw4, hWcond⟩ := mem_filter.mp hc'
    have hne : c' ≠ c := fun h => hc'U (h ▸ hcU)
    by_cases hvS' : v ∈ ctx.S c'
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ c', hne, hvS', Or.inl hw4⟩)
    · by_cases hvA' : v ∈ ctx.A c'
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ c', hc'U, hvA'⟩)
      · exfalso
        have hav' : 1 ≤ ctx.avail v c' := by have := ctx.avail_light_ge2 (ctx.hAsub c hvA) hw4 hvS'; omega
        have hm := ctx.hmove c c' v hvA hvS' hvA' hav'
        rcases hWcond with h2 | ⟨hH, h1⟩
        · have := hm.1; dsimp only [W] at h2; omega
        · have := hm.2.1 hH hw4; dsimp only [W] at h1; omega
  have h1 := (card_le_card hsub).trans (card_union_le HitS HitA)
  have h2 : HitS.card ≤ ctx.Hbonus v c := ctx.Hbonus_ge_light_and_heavy v c
  change GoodOut.card ≤ ctx.Hbonus v c + HitA.card; omega

-- If c in U has w c <= 10 and ¬ CanLast U c, then 7 <= W c!
lemma W_ge_7_of_stuck (ctx : CtxH2) {U : Finset (Fin 7)} {c : Fin 7} (hcU : c ∈ U)
    (hst : ¬ ctx.CanLast U c) : 7 ≤ ctx.W c := by
  by_contra hlt
  refine hst (Or.inl fun b => ?_)
  by_cases hbr : (ctx.A c).card ≤ b
  · exact (card_le_card (filter_subset _ _)).trans hbr
  · have h0 : ((ctx.A c).filter fun v => ctx.score U c v ≤ b).card = 0 := by
      rw [card_eq_zero, eq_empty_iff_forall_notMem]
      intro v hv
      have hms := ctx.master_score hcU (mem_filter.mp hv).1
      have hle := (mem_filter.mp hv).2
      dsimp only [W] at hlt; omega
    omega

-- Characterization of a stuck W(c) = 7 color in U!
lemma stuck_W7_char (ctx : CtxH2) {U : Finset (Fin 7)} {c : Fin 7} (hcU : c ∈ U)
    (hW7 : ctx.W c = 7) (hst : ¬ ctx.CanLast U c) :
    ∀ v ∈ ctx.A c, ctx.Hbonus v c = 0 ∧ v ∉ ctx.F ∧ ctx.saved U v = 0 ∧
      ctx.score U c v = (ctx.A c).card - 1 := by
  have hall_ge : ∀ v ∈ ctx.A c, (ctx.A c).card - 1 ≤ ctx.score U c v := fun v hv => by
    have hms := ctx.master_score hcU hv; dsimp only [W] at hW7; omega
  have hall_eq : ∀ v ∈ ctx.A c, ctx.score U c v = (ctx.A c).card - 1 := by
    by_contra hex; push Not at hex
    obtain ⟨v0, hv0A, hv0ne⟩ := hex
    have hv0ge : (ctx.A c).card ≤ ctx.score U c v0 := by have := hall_ge v0 hv0A; omega
    refine hst (Or.inl fun b => ?_)
    by_cases hbr : (ctx.A c).card ≤ b
    · exact (card_le_card (filter_subset _ _)).trans hbr
    · by_cases hbe : b = (ctx.A c).card - 1
      · have hsub : (ctx.A c).filter (fun v => ctx.score U c v ≤ b) ⊆ (ctx.A c).erase v0 := fun v hv => by
          refine mem_erase.mpr ⟨fun h => ?_, (mem_filter.mp hv).1⟩
          subst h; have := (mem_filter.mp hv).2; omega
        have hc := card_le_card hsub; rw [card_erase_of_mem hv0A] at hc; omega
      · have h0 : ((ctx.A c).filter fun v => ctx.score U c v ≤ b).card = 0 := by
          rw [card_eq_zero, eq_empty_iff_forall_notMem]
          intro v hv; have := hall_ge v (mem_filter.mp hv).1; have := (mem_filter.mp hv).2; omega
        omega
  intro v hv
  have hApos : 1 ≤ (ctx.A c).card := card_pos.mpr ⟨v, hv⟩
  have hms := ctx.master_score hcU hv
  have heq := hall_eq v hv
  dsimp only [W] at hW7
  have h1 : ctx.Hbonus v c = 0 := by split_ifs at hms <;> omega
  have h2 : v ∉ ctx.F := by intro hvF; rw [if_pos hvF] at hms; omega
  have h3 : ctx.saved U v = 0 := by rw [if_neg h2] at hms; omega
  exact ⟨h1, h2, h3, heq⟩

-- Helper: Light + Heavy partition Fin 7
lemma light_add_heavy (ctx : CtxH2) : ctx.Light.card + ctx.Heavy.card = 7 := by
  have hu : ctx.Light ∪ ctx.Heavy = univ := by
    ext c; simp only [Light, Heavy, mem_union, mem_filter, mem_univ, true_and, iff_true]
    exact ctx.hw_split c
  have hd : Disjoint ctx.Light ctx.Heavy := disjoint_left.mpr fun c h1 h2 => by
    have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  rw [← card_union_of_disjoint hd, hu, card_univ, Fintype.card_fin]

-- Helper: W c >= 7 for every c ∈ U if no c ∈ U can peel last!
lemma all_W_ge7 (ctx : CtxH2) {U : Finset (Fin 7)}
    (hno : ∀ c ∈ U, ¬ ctx.CanLast U c) : ∀ c ∈ U, 7 ≤ ctx.W c := fun c hcU =>
  ctx.W_ge_7_of_stuck hcU (hno c hcU)

-- Helper: every color containing v in S c' contributes to d4 v + d3 v
lemma card_S_mem_eq_dL3 (ctx : CtxH2) (v : Fin 13) :
    (univ.filter fun c : Fin 7 => v ∈ ctx.S c).card = ctx.d4 v + ctx.d3 v := by
  let Bv := ctx.L3.attach.filter fun A => v ∈ A.1
  have himg : univ.filter (fun c : Fin 7 => v ∈ ctx.S c) = Bv.image ctx.c3 := by
    ext c; simp only [Bv, mem_filter, mem_univ, true_and, mem_image, mem_attach]
    rw [ctx.hS_def c]; simp only [mem_biUnion, mem_filter, mem_attach, true_and]
    exact ⟨fun ⟨A, hAc, hvA⟩ => ⟨A, hvA, hAc⟩, fun ⟨A, hvA, hAc⟩ => ⟨A, hAc, hvA⟩⟩
  rw [himg, card_image_of_injOn (fun A hA B hB hEq => by
    by_contra hne
    exact ctx.hc3 A B hne ⟨v, mem_inter.mpr ⟨(mem_filter.mp (mem_coe.mp hA)).2, (mem_filter.mp (mem_coe.mp hB)).2⟩⟩ hEq)]
  have h1 : Bv.card = (ctx.L.filter fun b => 3 ≤ b.card ∧ v ∈ b).card :=
    card_bij (fun A _ => A.1) (fun A hA => mem_filter.mpr ⟨(mem_filter.mp A.2).1, (mem_filter.mp A.2).2, (mem_filter.mp hA).2⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun b hb => ⟨⟨b, mem_filter.mpr ⟨(mem_filter.mp hb).1, (mem_filter.mp hb).2.1⟩⟩,
        mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp hb).2.2⟩, rfl⟩)
  rw [h1, ctx.dL3_eq v]

-- Helper: sumW <= 52 whenever 4 <= P.card
lemma sumW_le52_of_P4_old (ctx : CtxH2) (hP4 : 4 ≤ ctx.P.card) :
    ∑ c : Fin 7, ctx.W c ≤ 52 := by
  by_cases h4 : ctx.P.card = 4
  · exact ctx.sumW_P4 h4
  · have := ctx.sumW_P5 (by omega); omega

-- Helper: score lower bound using U.card (prevFree <= U.card - 1)
lemma score_ge_of_Ucard (ctx : CtxH2) {U : Finset (Fin 7)} {c : Fin 7} (hcU : c ∈ U)
    {v : Fin 13} (hvA : v ∈ ctx.A c) :
    ctx.d2 v + ctx.Hbonus v c + 1 ≤ ctx.w c + ctx.score U c v + U.card := by
  have hvS : v ∉ ctx.S c := (ctx.hAval c v hvA).1
  have hav := ctx.avail_ge_H hvS
  have hls : ctx.loss U c v ≤ U.card - 1 := by
    have h1 : ctx.loss U c v ≤ ctx.prevFree U c v := min_le_left _ _
    have h2 : ctx.prevFree U c v ≤ (U.erase c).card :=
      card_le_card fun c' hc' => mem_erase.mpr ⟨(mem_filter.mp hc').2.1, (mem_filter.mp hc').1⟩
    rw [card_erase_of_mem hcU] at h2; omega
  have hUpos : 1 ≤ U.card := card_pos.mpr ⟨c, hcU⟩
  dsimp only [score]; omega

-- Helper: if 4 <= P.card and (A c).card >= 1 and W c = 7 is stuck, NO v ∈ A c has d2 v = 12!
lemma W_le_13 (ctx : CtxH2) (c : Fin 7) : ctx.W c ≤ 13 := by
  have hd : Disjoint (ctx.S c) (ctx.A c) := disjoint_right.mpr fun v hvA => (ctx.hAval c v hvA).1
  have hc := (card_le_card (subset_univ (ctx.S c ∪ ctx.A c))).trans (by rw [card_univ, Fintype.card_fin])
  rw [card_union_of_disjoint hd, ← ctx.hw_def c] at hc; exact hc

-- Helper: Hbonus v c <= d4 v + d3 v
lemma Hbonus_le_dL3 (ctx : CtxH2) (v : Fin 13) (c : Fin 7) :
    ctx.Hbonus v c ≤ ctx.d4 v + ctx.d3 v := by
  rw [← ctx.dL3_eq v]
  exact card_le_card fun b hb => by
    obtain ⟨hbL, hb3, hvb, _⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨hbL, hb3, hvb⟩

-- Helper: Hbonus v c >= (d4 v + d3 v) - (Heavy.erase c).card whenever v ∉ S c!
lemma Hbonus_ge_dL3_sub_heavy (ctx : CtxH2) {v : Fin 13} {c : Fin 7} (hvS : v ∉ ctx.S c) :
    ctx.d4 v + ctx.d3 v ≤ ctx.Hbonus v c + (ctx.Heavy.erase c).card := by
  let Smem := univ.filter fun c' : Fin 7 => v ∈ ctx.S c'
  let SLight := Smem.filter fun c' => ctx.w c' ≤ 4
  have hsub : Smem ⊆ SLight ∪ ctx.Heavy.erase c := fun c' hc' => by
    have hvS' := (mem_filter.mp hc').2
    have hne : c' ≠ c := fun h => hvS (h ▸ hvS')
    rcases ctx.hw_split c' with h4 | h6
    · exact mem_union_left _ (mem_filter.mpr ⟨hc', h4⟩)
    · exact mem_union_right _ (mem_erase.mpr ⟨hne, mem_filter.mpr ⟨mem_univ c', h6⟩⟩)
  have hc1 := (card_le_card hsub).trans (card_union_le SLight (ctx.Heavy.erase c))
  rw [ctx.card_S_mem_eq_dL3 v] at hc1
  have hSL_le : SLight.card ≤ ctx.Hbonus v c := by
    have hs : SLight ⊆ univ.filter fun c' : Fin 7 => c' ≠ c ∧ v ∈ ctx.S c' ∧
        (ctx.w c' ≤ 4 ∨ ∃ A : ↑ctx.L3, ctx.c3 A = c' ∧ v ∈ A.1 ∧ ctx.w c + A.1.card < ctx.w c') :=
      fun c' hc' => by
        have h1 := mem_filter.mp (mem_filter.mp hc').1
        exact mem_filter.mpr ⟨mem_univ c', fun h => hvS (h ▸ h1.2), h1.2, Or.inl (mem_filter.mp hc').2⟩
    exact (card_le_card hs).trans (ctx.Hbonus_ge_light_and_heavy v c)
  omega

-- Section 5E: Case U ⊆ Heavy with 4 <= P.card and all c ∈ U having 8 <= W c!

lemma sumW_le52_of_P4 (ctx : CtxH2) (h : 4 ≤ ctx.P.card) : ∑ c : Fin 7, ctx.W c ≤ 52 := by
  by_cases h4 : ctx.P.card = 4
  · exact ctx.sumW_P4 h4
  · have := ctx.sumW_P5 (by omega); omega

lemma heavy_le4 (ctx : CtxH2) : ctx.Heavy.card ≤ 4 := ctx.hH_le4
lemma light_ge3 (ctx : CtxH2) : 3 ≤ ctx.Light.card := ctx.hL_ge3

lemma w_le11_of_active (ctx : CtxH2) {c : Fin 7} (hcA : c ∈ ctx.Active) : ctx.w c ≤ 11 := by
  obtain ⟨v, hvA⟩ := (mem_filter.mp hcA).2
  have hvS : v ∉ ctx.S c := (ctx.hAval c v hvA).1
  have hav1 : 1 ≤ ctx.avail v c := (ctx.hAval c v hvA).2
  obtain ⟨e, he⟩ := card_pos.mp hav1
  obtain ⟨he2v, hedisj⟩ := mem_filter.mp he
  obtain ⟨_, he2, hve⟩ := mem_filter.mp he2v
  obtain ⟨u, huv⟩ := exists_mem_ne (by omega : 1 < e.card) v
  have hue : u ∈ e := huv.1
  have hne : u ≠ v := huv.2
  have huS : u ∉ ctx.S c := disjoint_left.mp hedisj hue
  have hsub : ctx.S c ⊆ (univ.erase v).erase u := fun x hx =>
    mem_erase.mpr ⟨fun h => huS (h ▸ hx), mem_erase.mpr ⟨fun h => hvS (h ▸ hx), mem_univ x⟩⟩
  have hc := card_le_card hsub
  rw [card_erase_of_mem (mem_erase.mpr ⟨hne, mem_univ u⟩), card_erase_of_mem (mem_univ v),
      card_univ, Fintype.card_fin] at hc
  rw [ctx.hw_def c]; omega

lemma eq_s_of_d2_12 (ctx : CtxH2) {v : Fin 13} (hvP : v ∈ ctx.P) (hd12 : ctx.d2 v = 12) : v = ctx.s := by
  have hs12 : ctx.d2 ctx.s = 12 := by
    have h1 := ctx.hsmax v hvP; change ctx.d2 v ≤ ctx.d2 ctx.s at h1
    have h2 := ctx.deg12 ctx.s; omega
  by_contra hne
  have hnotU : ∀ x : Fin 13, ctx.d2 x = 12 → x ∉ ctx.L3.biUnion id := fun x hx12 hxU => by
    obtain ⟨b, hbL3, hxb⟩ := mem_biUnion.mp hxU
    have hbL := (mem_filter.mp hbL3).1
    have hb3 := (mem_filter.mp hbL3).2
    have hb4 := ctx.hb4 b hbL
    have h12 := ctx.deg12 x
    by_cases h4 : b.card = 4
    · have : 1 ≤ ctx.d4 x := card_pos.mpr ⟨b, mem_filter.mpr ⟨hbL, h4, hxb⟩⟩; omega
    · have h3 : b.card = 3 := by omega
      have : 1 ≤ ctx.d3 x := card_pos.mpr ⟨b, mem_filter.mpr ⟨hbL, h3, hxb⟩⟩; omega
  have hsub : ctx.L3.biUnion id ⊆ (univ.erase v).erase ctx.s := fun x hx =>
    mem_erase.mpr ⟨fun h => hnotU ctx.s hs12 (h ▸ hx), mem_erase.mpr ⟨fun h => hnotU v hd12 (h ▸ hx), mem_univ x⟩⟩
  have hc := card_le_card hsub
  rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm hne, mem_univ ctx.s⟩), card_erase_of_mem (mem_univ v),
      card_univ, Fintype.card_fin] at hc
  have := ctx.hW12; change 12 ≤ (ctx.L3.biUnion id).card at this; omega

lemma W0W1_a2_le9 (ctx : CtxH2) :
    3 * (univ.filter fun v : Fin 13 => ctx.d4 v = 0).card +
    (univ.filter fun v : Fin 13 => ctx.d4 v = 1).card +
    (univ.filter fun c : Fin 7 => ctx.a c = 2).card ≤ 9 := by
  have h := magic_w0_w1_a2_bound ctx.L ctx.hsize ctx.hlin ctx.hcov ctx.hb4 ctx.hn4 ctx.c3 ctx.hc3
  have ha : (univ.filter fun c : Fin 7 => ctx.a c = 2) =
      (univ.filter fun c : Fin 7 => ((ctx.L.filter fun b => 3 ≤ b.card).attach.filter fun A => ctx.c3 A = c ∧ A.1.card = 4).card = 2) := by
    ext c; simp only [mem_filter, mem_univ, true_and, ctx.ha_def c]
  rw [ha]; exact h

lemma sum_w_eq_38 (ctx : CtxH2) : ∑ c : Fin 7, ctx.w c = 38 := by
  calc ∑ c : Fin 7, ctx.w c = ∑ c : Fin 7, (4 * ctx.a c + 3 * ctx.b c) := sum_congr rfl fun c _ => ctx.hw_ab c
    _ = 4 * ∑ c : Fin 7, ctx.a c + 3 * ∑ c : Fin 7, ctx.b c := by rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    _ = 38 := by rw [ctx.hsum_a, ctx.hsum_b]

lemma two_W0P_add_P_le9 (ctx : CtxH2) :
    2 * (ctx.P.filter fun v => ctx.d4 v = 0).card + ctx.P.card ≤ 9 := by
  have h9 := ctx.W0W1_a2_le9
  have hu : (ctx.P.filter fun v => ctx.d4 v = 0) ∪ (ctx.P.filter fun v => ctx.d4 v = 1) = ctx.P := by
    ext v; simp only [mem_union, mem_filter]; constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hv; have hq := ctx.P_q_le3 hv
      by_cases h0 : ctx.d4 v = 0; exact Or.inl ⟨hv, h0⟩; exact Or.inr ⟨hv, by omega⟩
  have hd : Disjoint (ctx.P.filter fun v => ctx.d4 v = 0) (ctx.P.filter fun v => ctx.d4 v = 1) :=
    disjoint_left.mpr fun v h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hPsp : (ctx.P.filter fun v => ctx.d4 v = 0).card + (ctx.P.filter fun v => ctx.d4 v = 1).card = ctx.P.card := by
    rw [← card_union_of_disjoint hd, hu]
  have hle0 : (ctx.P.filter fun v => ctx.d4 v = 0).card ≤ (univ.filter fun v : Fin 13 => ctx.d4 v = 0).card :=
    card_le_card fun v hv => mem_filter.mpr ⟨mem_univ v, (mem_filter.mp hv).2⟩
  have hle1 : (ctx.P.filter fun v => ctx.d4 v = 1).card ≤ (univ.filter fun v : Fin 13 => ctx.d4 v = 1).card :=
    card_le_card fun v hv => mem_filter.mpr ⟨mem_univ v, (mem_filter.mp hv).2⟩
  omega

lemma sumW_eq_need (ctx : CtxH2) : ∑ c : Fin 7, ctx.W c = 38 + ∑ v ∈ ctx.P, ctx.need v := by
  have h1 : ∑ c : Fin 7, ctx.W c = ∑ c : Fin 7, ctx.w c + ∑ c : Fin 7, (ctx.A c).card := by
    dsimp only [W]; exact sum_add_distrib
  have h2 : ∑ c : Fin 7, (ctx.A c).card = ∑ v ∈ ctx.P, ctx.need v := by
    calc ∑ c : Fin 7, (ctx.A c).card
        = ∑ c : Fin 7, ∑ v ∈ ctx.P, (if v ∈ ctx.A c then 1 else 0) :=
          sum_congr rfl fun c _ => by
            rw [sum_boole, Nat.cast_id]; congr 1; ext v
            simp only [mem_filter, iff_and_self]; exact fun h => ctx.hAsub c h
      _ = ∑ v ∈ ctx.P, ∑ c : Fin 7, (if v ∈ ctx.A c then 1 else 0) := sum_comm
      _ = ∑ v ∈ ctx.P, ctx.need v := sum_congr rfl fun v hv => by rw [sum_boole, Nat.cast_id]; exact ctx.hAdeg v hv
  rw [h1, ctx.sum_w_eq_38, h2]

lemma heavy_profile_6 (ctx : CtxH2) :
    2 ≤ ctx.Heavy.card ∧
    (ctx.Heavy.card = 2 → 18 ≤ ∑ c ∈ ctx.Heavy, ctx.w c) ∧
    (ctx.Heavy.card = 3 → ∑ c ∈ ctx.Heavy, ctx.w c = 21 + ∑ c ∈ ctx.Heavy, ctx.a c ∧ 1 ≤ ∑ c ∈ ctx.Heavy, ctx.a c) ∧
    (ctx.Heavy.card = 4 → ∑ c ∈ ctx.Heavy, ctx.w c = 24 + ∑ c ∈ ctx.Heavy, ctx.a c ∧ 2 ≤ ∑ c ∈ ctx.Heavy, ctx.a c ∧
      ∀ c ∈ ctx.Heavy, ctx.a c + ctx.b c = 2 ∧ ctx.w c = 6 + ctx.a c ∧ ctx.w c ≤ 8) := by
  have hu : ctx.Light ∪ ctx.Heavy = univ := by
    ext c; simp only [Light, Heavy, mem_union, mem_filter, mem_univ, true_and, iff_true]; exact ctx.hw_split c
  have hd : Disjoint ctx.Light ctx.Heavy := disjoint_left.mpr fun c h1 h2 => by
    have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hsum : ∑ c ∈ ctx.Light, ctx.w c + ∑ c ∈ ctx.Heavy, ctx.w c = 38 := by
    rw [← sum_union hd, hu]; exact ctx.sum_w_eq_38
  have hL_ub : ∑ c ∈ ctx.Light, ctx.w c ≤ 4 * ctx.Light.card := by
    calc _ ≤ ∑ _c ∈ ctx.Light, 4 := sum_le_sum fun c hc => (mem_filter.mp hc).2
      _ = 4 * ctx.Light.card := by simp [mul_comm]
  have hLH7 := ctx.light_add_heavy
  have hH_ge2 : 2 ≤ ctx.Heavy.card := by
    by_contra hlt
    by_cases h0 : ctx.Heavy.card = 0
    · rw [card_eq_zero.mp h0, sum_empty] at hsum; omega
    · have h1 : ctx.Heavy.card = 1 := by omega
      obtain ⟨cH, hcHeq⟩ := card_eq_one.mp h1
      rw [hcHeq, sum_singleton] at hsum
      have hw13 : ctx.w cH ≤ 13 := by rw [ctx.hw_def cH]; exact (card_le_univ _).trans (by simp)
      omega
  have hcnt_sum : ∑ c : Fin 7, (ctx.a c + ctx.b c) = 11 := by rw [sum_add_distrib, ctx.hsum_a, ctx.hsum_b]
  have hLab : ∑ c ∈ ctx.Light, (ctx.a c + ctx.b c) = ctx.Light.card := by
    calc _ = ∑ _c ∈ ctx.Light, 1 := sum_congr rfl fun c hc => by
          have := ctx.hlight_sing c (mem_filter.mp hc).2; have := ctx.hcnt_ab c; omega
      _ = ctx.Light.card := by simp
  have hHab : ∑ c ∈ ctx.Heavy, (ctx.a c + ctx.b c) = 11 - ctx.Light.card := by
    rw [← hu, sum_union hd] at hcnt_sum; omega
  have hH_w_eq : ∑ c ∈ ctx.Heavy, ctx.w c = 3 * (11 - ctx.Light.card) + ∑ c ∈ ctx.Heavy, ctx.a c := by
    rw [← hHab, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun c _ => by have := ctx.hw_ab c; omega
  have haL_le : ∑ c ∈ ctx.Light, ctx.a c ≤ ctx.Light.card := by
    calc _ ≤ ∑ c ∈ ctx.Light, (ctx.a c + ctx.b c) := sum_le_sum fun c _ => by omega
      _ = ctx.Light.card := hLab
  have ha_split : ∑ c ∈ ctx.Light, ctx.a c + ∑ c ∈ ctx.Heavy, ctx.a c = 5 := by
    rw [← sum_union hd, hu]; exact ctx.hsum_a
  refine ⟨hH_ge2, fun h2 => by omega, fun h3 => ⟨by omega, by omega⟩, fun h4 => ⟨by omega, by omega, fun c hcH => ?_⟩⟩
  have hge2 : ∀ x ∈ ctx.Heavy, 2 ≤ ctx.a x + ctx.b x := fun x hx => by
    have := (mem_filter.mp hx).2; have := ctx.hw_ab x; omega
  have hsp := add_sum_erase ctx.Heavy (fun x => ctx.a x + ctx.b x) hcH
  have her : 2 * (ctx.Heavy.erase c).card ≤ ∑ x ∈ ctx.Heavy.erase c, (ctx.a x + ctx.b x) := by
    calc _ = ∑ _x ∈ ctx.Heavy.erase c, 2 := by simp [mul_comm]
      _ ≤ _ := sum_le_sum fun x hx => hge2 x (mem_of_mem_erase hx)
  rw [card_erase_of_mem hcH, h4] at her
  have hc2 := hge2 c hcH; have hw := ctx.hw_ab c
  exact ⟨by omega, by omega, by omega⟩

lemma peel_all_w11 (ctx : CtxH2) {U : Finset (Fin 7)} (hUsub : U ⊆ ctx.Active)
    (hUne : U.Nonempty) (hall11 : ∀ c ∈ U, ctx.w c = 11) : ∃ c ∈ U, ctx.CanLast U c := by
  have hU_le2 : U.card ≤ 2 :=
    (card_le_card fun c hc => mem_filter.mpr ⟨mem_univ c, (hall11 c hc).ge⟩).trans ctx.h11_le2
  by_cases hU1 : U.card = 1
  · obtain ⟨c0, hc0eq⟩ := card_eq_one.mp hU1
    have hc0U : c0 ∈ U := hc0eq ▸ mem_singleton_self c0
    refine ⟨c0, hc0U, Or.inr (Or.inl ⟨hall11 c0 hc0U, fun v hv => ?_⟩)⟩
    have hp0 : ctx.pastA U c0 v = 0 := by
      dsimp only [pastA]; rw [card_eq_zero, eq_empty_iff_forall_notMem]
      intro c hc; exact (mem_filter.mp hc).2.1 (mem_singleton.mp (hc0eq ▸ (mem_filter.mp hc).1))
    have hl0 : ctx.loss U c0 v = 0 := by dsimp only [loss]; omega
    have hav1 : 1 ≤ ctx.avail v c0 := (ctx.hAval c0 v hv).2
    omega
  · have hU2 : U.card = 2 := by have := card_pos.mpr hUne; omega
    obtain ⟨c0, hc0U, c1, hc1U, hne01⟩ := one_lt_card.mp (by omega : 1 < U.card)
    have hUpair : U = {c0, c1} := (eq_of_subset_of_card_le (insert_subset hc0U (singleton_subset_iff.mpr hc1U)) (by rw [card_pair hne01, hU2])).symm
    obtain ⟨hw0, hw1, _, _, _, _, hotherL⟩ := ctx.h11_pair c0 c1 hne01 (hall11 c0 hc0U).ge (hall11 c1 hc1U).ge
    -- Show Disjoint (A c0) (A c1) (then loss = 0 on A c0, so c0 peels!)
    have hdisj : Disjoint (ctx.A c0) (ctx.A c1) := disjoint_left.mpr fun v hv0 hv1 => by
      have hvP := ctx.hAsub c0 hv0
      have hW0_12 : 12 ≤ ctx.W c0 := by dsimp only [W]; have := card_pos.mpr ⟨v, hv0⟩; omega
      have hL5 : ctx.Light.card = 5 := by
        have hEq : ctx.Light = (univ.erase c0).erase c1 := by
          ext c; simp only [Light, mem_filter, mem_univ, true_and, mem_erase]
          constructor
          · intro h4; exact ⟨fun h => by subst h; omega, fun h => by subst h; omega, trivial⟩
          · rintro ⟨h1, h0, _⟩; exact hotherL c h0 h1
        rw [hEq, card_erase_of_mem (mem_erase.mpr ⟨hne01.symm, mem_univ c1⟩), card_erase_of_mem (mem_univ c0), card_univ, Fintype.card_fin]
      -- Every Light color cL has v ∈ S cL ∨ v ∈ A cL (by moveH from c0, since W cL <= 4 + 6 = 10 < 12 <= W c0!)
      have hcovL : ctx.Light ⊆ (ctx.Light.filter fun cL => v ∈ ctx.S cL) ∪ (ctx.Light.filter fun cL => v ∈ ctx.A cL) := fun cL hcL => by
        by_cases hvS : v ∈ ctx.S cL; exact mem_union_left _ (mem_filter.mpr ⟨hcL, hvS⟩)
        by_cases hvA : v ∈ ctx.A cL; exact mem_union_right _ (mem_filter.mpr ⟨hcL, hvA⟩)
        exfalso
        have hwL4 := (mem_filter.mp hcL).2
        have hav := ctx.avail_light_ge2 hvP hwL4 hvS
        have hm := ctx.moveH hv0 hvS hvA (by omega) (by omega) hwL4
        have hWL10 : ctx.W cL ≤ 10 := by dsimp only [W]; have := (card_le_card (ctx.hAsub cL)).trans ctx.hP_le6; omega
        omega
      have hcu := (card_le_card hcovL).trans (card_union_le _ _)
      have hS_le : (ctx.Light.filter fun cL => v ∈ ctx.S cL).card ≤ ctx.d4 v + ctx.d3 v := by
        rw [← ctx.card_S_mem_eq_dL3 v]
        exact card_le_card fun cL hcL => mem_filter.mpr ⟨mem_univ cL, (mem_filter.mp hcL).2⟩
      have hA_ge : 2 + (ctx.Light.filter fun cL => v ∈ ctx.A cL).card ≤ ctx.need v := by
        rw [← ctx.hAdeg v hvP]
        have hsub : {c0, c1} ∪ (ctx.Light.filter fun cL => v ∈ ctx.A cL) ⊆ univ.filter fun c : Fin 7 => v ∈ ctx.A c :=
          union_subset (insert_subset (mem_filter.mpr ⟨mem_univ c0, hv0⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ c1, hv1⟩)))
            (fun cL hcL => mem_filter.mpr ⟨mem_univ cL, (mem_filter.mp hcL).2⟩)
        have hdj : Disjoint ({c0, c1} : Finset (Fin 7)) (ctx.Light.filter fun cL => v ∈ ctx.A cL) :=
          disjoint_left.mpr fun c hc1' hc2' => by
            have h4 := (mem_filter.mp (mem_filter.mp hc2').1).2
            rcases mem_insert.mp hc1' with rfl | h'
            · omega
            · rw [mem_singleton.mp h'] at h4; omega
        have := card_le_card hsub; rw [card_union_of_disjoint hdj, card_pair hne01] at this; exact this
      have h12 := ctx.deg12 v; have hnd := ctx.hneed_def v; rw [if_pos hvP] at hnd
      change ctx.need v = if v ∈ ctx.F then ctx.d2 v - 6 else ctx.d2 v - 5 at hnd
      have hd12 : ctx.d2 v = 12 := by split_ifs at hnd <;> omega
      have hvs : v = ctx.s := ctx.eq_s_of_d2_12 hvP hd12
      rw [if_pos (hvs ▸ ctx.hsF)] at hnd; omega
    refine ⟨c0, hc0U, Or.inr (Or.inl ⟨hw0, fun v hv => ?_⟩)⟩
    have hp0 : ctx.pastA U c0 v = 0 := by
      dsimp only [pastA]; rw [card_eq_zero, eq_empty_iff_forall_notMem]
      intro c hc; obtain ⟨hcU, hne, hvAc⟩ := mem_filter.mp hc
      rw [hUpair, mem_insert, mem_singleton] at hcU
      rcases hcU with rfl | rfl
      · exact hne rfl
      · exact disjoint_left.mp hdisj hv hvAc
    have hl0 : ctx.loss U c0 v = 0 := by dsimp only [loss]; omega
    have hav1 : 1 ≤ ctx.avail v c0 := (ctx.hAval c0 v hv).2
    omega

lemma no_d3_0_of_empty_w6 (ctx : CtxH2) {c0 cH : Fin 7} {v : Fin 13}
    (hvA : v ∈ ctx.A c0) (hW0_8 : 8 ≤ ctx.W c0)
    (hwH6 : ctx.w cH = 6) (hAH : ctx.A cH = ∅)
    (hd3_0 : ctx.d3 v = 0) (hd2_7 : 7 ≤ ctx.d2 v) : False := by
  have ha0 : ctx.a cH = 0 := by have := ctx.hw_ab cH; omega
  have hv_notSH : v ∉ ctx.S cH := fun hvS => by
    rw [ctx.hS_def cH] at hvS
    obtain ⟨B, hB, hvB⟩ := mem_biUnion.mp hvS
    have hBc := (mem_filter.mp hB).2
    have hB34 : B.1.card = 3 ∨ B.1.card = 4 := by
      have h3 := (mem_filter.mp B.2).2; have h4 := ctx.hb4 B.1 (mem_filter.mp B.2).1; omega
    rcases hB34 with hB3 | hB4
    · have hpos : 1 ≤ ctx.d3 v := card_pos.mpr ⟨B.1, mem_filter.mpr ⟨(mem_filter.mp B.2).1, hB3, hvB⟩⟩
      omega
    · have hpos : 1 ≤ ctx.a cH := by
        rw [ctx.ha_def cH]; exact card_pos.mpr ⟨B, mem_filter.mpr ⟨mem_attach _ _, hBc, hB4⟩⟩
      omega
  have hv_notAH : v ∉ ctx.A cH := by rw [hAH]; exact notMem_empty v
  have hav : 1 ≤ ctx.avail v cH := by have := ctx.avail_ge_H hv_notSH; omega
  have hm := ctx.move1 hvA hv_notSH hv_notAH hav
  have hWH6 : ctx.W cH = 6 := by dsimp only [W]; rw [hAH, card_empty, add_zero]; exact hwH6
  omega

lemma no_d4_1_of_two_empty_w6 (ctx : CtxH2) {c0 cH1 cH2 : Fin 7} (hne : cH1 ≠ cH2)
    (hW0_8 : 8 ≤ ctx.W c0) (hw1 : ctx.w cH1 = 6) (hA1 : ctx.A cH1 = ∅)
    (hw2 : ctx.w cH2 = 6) (hA2 : ctx.A cH2 = ∅)
    {v : Fin 13} (hvA : v ∈ ctx.A c0) (hd4 : ctx.d4 v = 1) : False := by
  have hd2_7 : 7 ≤ ctx.d2 v := by have := ctx.deg12 v; have := ctx.P_q_le3 (ctx.hAsub c0 hvA); omega
  have ha1 : ctx.a cH1 = 0 := by have := ctx.hw_ab cH1; omega
  have ha2 : ctx.a cH2 = 0 := by have := ctx.hw_ab cH2; omega
  have hS : ∀ cH : Fin 7, ctx.w cH = 6 → ctx.A cH = ∅ → v ∈ ctx.S cH := fun cH hw hA => by
    by_contra hv_notS
    have hav : 1 ≤ ctx.avail v cH := by have := ctx.avail_ge_H hv_notS; omega
    have hv_notA : v ∉ ctx.A cH := by rw [hA]; exact notMem_empty v
    have hm := ctx.move1 hvA hv_notS hv_notA hav
    have hWH6 : ctx.W cH = 6 := by dsimp only [W]; rw [hA, card_empty, add_zero]; exact hw
    omega
  have hvS1 := hS cH1 hw1 hA1
  have hvS2 := hS cH2 hw2 hA2
  have hex3 : ∀ cH : Fin 7, ctx.a cH = 0 → v ∈ ctx.S cH →
      ∃ b ∈ ctx.L.filter fun b => b.card = 3 ∧ v ∈ b, ∃ B : ↑ctx.L3, B.1 = b ∧ ctx.c3 B = cH := fun cH ha hvS => by
    rw [ctx.hS_def cH] at hvS
    obtain ⟨B, hB, hvB⟩ := mem_biUnion.mp hvS
    have hBc := (mem_filter.mp hB).2
    have hB3 : B.1.card = 3 := by
      have h3 := (mem_filter.mp B.2).2; have h4 := ctx.hb4 B.1 (mem_filter.mp B.2).1
      by_contra hne3
      have hB4 : B.1.card = 4 := by omega
      have hpos : 1 ≤ ctx.a cH := by rw [ctx.ha_def cH]; exact card_pos.mpr ⟨B, mem_filter.mpr ⟨mem_attach _ _, hBc, hB4⟩⟩
      omega
    exact ⟨B.1, mem_filter.mpr ⟨(mem_filter.mp B.2).1, hB3, hvB⟩, B, rfl, hBc⟩
  obtain ⟨b1, hb1, B1, hB1eq, hB1c⟩ := hex3 cH1 ha1 hvS1
  obtain ⟨b2, hb2, B2, hB2eq, hB2c⟩ := hex3 cH2 ha2 hvS2
  have hbne : b1 ≠ b2 := fun hEq => by
    have hBEq : B1 = B2 := Subtype.ext (hB1eq.trans (hEq.trans hB2eq.symm))
    exact hne (hB1c.symm.trans ((congrArg ctx.c3 hBEq).trans hB2c))
  have hd3_2 : 2 ≤ ctx.d3 v := by
    have hsub : ({b1, b2} : Finset (Finset (Fin 13))) ⊆ ctx.L.filter fun b => b.card = 3 ∧ v ∈ b :=
      insert_subset hb1 (singleton_subset_iff.mpr hb2)
    have := card_le_card hsub; rw [card_pair hbne] at this; exact this
  have hq := ctx.P_q_le3 (ctx.hAsub c0 hvA); omega

lemma Hbonus_w66_ge1 (ctx : CtxH2) {c1 c2 : Fin 7} (hne : c1 ≠ c2)
    (hw1 : ctx.w c1 = 6) (hw2 : ctx.w c2 = 6) {v : Fin 13}
    (hv1 : v ∈ ctx.A c1) (hv2 : v ∈ ctx.A c2) (hd2_le7 : ctx.d2 v ≤ 7) :
    1 ≤ ctx.Hbonus v c1 + ctx.Hbonus v c2 := by
  have hvP := ctx.hAsub c1 hv1
  have h12 := ctx.deg12 v; have hq := ctx.P_q_le3 hvP
  -- d4 v = 1 and d3 v = 1 (since 2*d4 + d3 <= 3 and 12 - 3*d4 - 2*d3 <= 7)!
  -- Wait: could d4 v = 0, d3 v = 3 (d2 v = 6)?
  by_contra h0
  have hHb1 : ctx.Hbonus v c1 = 0 := by omega
  have hHb2 : ctx.Hbonus v c2 = 0 := by omega
  have hdisj1 : ∀ x ∈ ctx.S c1, ∃ e ∈ ctx.L.filter fun e => e.card = 2 ∧ v ∈ e, x ∈ e := fun x hx => by
    have hne_xv : x ≠ v := fun h => (ctx.hAval c1 v hv1).1 (h ▸ hx)
    obtain ⟨e, heL, hve, hxe⟩ := ctx.hcov v x hne_xv.symm
    by_cases he2 : e.card = 2
    · exact ⟨e, mem_filter.mpr ⟨heL, he2, hve⟩, hxe⟩
    · exfalso
      have he3 : 3 ≤ e.card := by have := ctx.hsize e heL; omega
      have hpos : 1 ≤ ctx.Hbonus v c1 := card_pos.mpr ⟨e, mem_filter.mpr ⟨heL, he3, hve, ⟨x, mem_inter.mpr ⟨hxe, hx⟩⟩⟩⟩
      omega
  have hdisj2 : ∀ x ∈ ctx.S c2, ∃ e ∈ ctx.L.filter fun e => e.card = 2 ∧ v ∈ e, x ∈ e := fun x hx => by
    have hne_xv : x ≠ v := fun h => (ctx.hAval c2 v hv2).1 (h ▸ hx)
    obtain ⟨e, heL, hve, hxe⟩ := ctx.hcov v x hne_xv.symm
    by_cases he2 : e.card = 2
    · exact ⟨e, mem_filter.mpr ⟨heL, he2, hve⟩, hxe⟩
    · exfalso
      have he3 : 3 ≤ e.card := by have := ctx.hsize e heL; omega
      have hpos : 1 ≤ ctx.Hbonus v c2 := card_pos.mpr ⟨e, mem_filter.mpr ⟨heL, he3, hve, ⟨x, mem_inter.mpr ⟨hxe, hx⟩⟩⟩⟩
      omega
  -- So S c1 ∪ S c2 ⊆ N2(v), which has size d2 v <= 7!
  let N2v := (ctx.L.filter fun e => e.card = 2 ∧ v ∈ e).biUnion fun e => e.erase v
  have hN2_card : N2v.card ≤ ctx.d2 v := by
    calc N2v.card ≤ ∑ e ∈ ctx.L.filter (fun e => e.card = 2 ∧ v ∈ e), (e.erase v).card := card_biUnion_le
      _ = ∑ _e ∈ ctx.L.filter (fun e => e.card = 2 ∧ v ∈ e), 1 := sum_congr rfl fun e he => by
          rw [card_erase_of_mem (mem_filter.mp he).2.2, (mem_filter.mp he).2.1]
      _ = ctx.d2 v := by simp [d2]
  have hu_sub : ctx.S c1 ∪ ctx.S c2 ⊆ N2v := union_subset
    (fun x hx => by obtain ⟨e, he, hxe⟩ := hdisj1 x hx; exact mem_biUnion.mpr ⟨e, he, mem_erase.mpr ⟨fun h => (ctx.hAval c1 v hv1).1 (h ▸ hx), hxe⟩⟩)
    (fun x hx => by obtain ⟨e, he, hxe⟩ := hdisj2 x hx; exact mem_biUnion.mpr ⟨e, he, mem_erase.mpr ⟨fun h => (ctx.hAval c2 v hv2).1 (h ▸ hx), hxe⟩⟩)
  have hu_le7 : (ctx.S c1 ∪ ctx.S c2).card ≤ 7 := (card_le_card hu_sub).trans (hN2_card.trans hd2_le7)
  have hinter_ge5 : 5 ≤ (ctx.S c1 ∩ ctx.S c2).card := by
    have := card_union_add_card_inter (ctx.S c1) (ctx.S c2)
    rw [← ctx.hw_def c1, ← ctx.hw_def c2] at this; omega
  have hmul := card_inter_S_le_mul ctx.L ctx.hlin ctx.c3 hne
  dsimp only at hmul
  rw [← ctx.hS_def c1, ← ctx.hS_def c2, ctx.hcnt_ab c1, ctx.hcnt_ab c2] at hmul
  have hab1 : ctx.a c1 + ctx.b c1 = 2 := by have := ctx.hw_ab c1; omega
  have hab2 : ctx.a c2 + ctx.b c2 = 2 := by have := ctx.hw_ab c2; omega
  rw [hab1, hab2] at hmul; omega

lemma heavy_a_le1_F_lb (ctx : CtxH2) {T : Finset (Fin 13)}
    (hTP : T ⊆ ctx.P) (hTF : Disjoint T ctx.F)
    (hT_notSL : ∀ v ∈ T, ∀ cL ∈ ctx.Light, v ∉ ctx.S cL) :
    (∑ c ∈ ctx.Heavy, ctx.a c = 0 → (T.filter fun v => ctx.d4 v = 1).card = 0) ∧
    (∑ c ∈ ctx.Heavy, ctx.a c = 1 → 2 ≤ (T.filter fun v => ctx.d4 v = 1).card →
      (T.filter fun v => ctx.d4 v = 1).card + 1 ≤ ctx.F.card) := by
  let L4H := ctx.L3.attach.filter fun A => ctx.c3 A ∈ ctx.Heavy ∧ A.1.card = 4
  have hL4H_card : L4H.card = ∑ c ∈ ctx.Heavy, ctx.a c := by
    have hbi : L4H = ctx.Heavy.biUnion fun c => ctx.L3.attach.filter fun A => ctx.c3 A = c ∧ A.1.card = 4 := by
      ext A; simp only [L4H, mem_filter, mem_attach, true_and, mem_biUnion]
      exact ⟨fun ⟨hH, h4⟩ => ⟨ctx.c3 A, hH, rfl, h4⟩, fun ⟨c, hcH, hEq, h4⟩ => ⟨hEq ▸ hcH, h4⟩⟩
    have hpw : (ctx.Heavy : Set (Fin 7)).PairwiseDisjoint fun c => ctx.L3.attach.filter fun A => ctx.c3 A = c ∧ A.1.card = 4 :=
      fun c₁ _ c₂ _ hne => disjoint_left.mpr fun A h1 h2 => hne (((mem_filter.mp h1).2.1).symm.trans (mem_filter.mp h2).2.1)
    rw [hbi, card_biUnion hpw]
    exact sum_congr rfl fun c _ => (ctx.ha_def c).symm
  have hv_in_L4H : ∀ v ∈ T.filter fun v => ctx.d4 v = 1, ∃ A ∈ L4H, v ∈ A.1 := fun v hv => by
    obtain ⟨hvT, hd41⟩ := mem_filter.mp hv
    obtain ⟨blk, hblk⟩ := card_pos.mp (by omega : 0 < ctx.d4 v)
    obtain ⟨hblkL, hblk4, hvblk⟩ := mem_filter.mp hblk
    let A : ↑ctx.L3 := ⟨blk, mem_filter.mpr ⟨hblkL, by omega⟩⟩
    have hcH : ctx.c3 A ∈ ctx.Heavy := by
      rcases ctx.hw_split (ctx.c3 A) with h4 | h6
      · exfalso
        have hvS : v ∈ ctx.S (ctx.c3 A) := by
          rw [ctx.hS_def]; exact mem_biUnion.mpr ⟨A, mem_filter.mpr ⟨mem_attach _ _, rfl⟩, hvblk⟩
        exact hT_notSL v hvT (ctx.c3 A) (mem_filter.mpr ⟨mem_univ _, h4⟩) hvS
      · exact mem_filter.mpr ⟨mem_univ _, h6⟩
    exact ⟨A, mem_filter.mpr ⟨mem_attach _ _, hcH, hblk4⟩, hvblk⟩
  constructor
  · intro h0
    rw [card_eq_zero, eq_empty_iff_forall_notMem]
    intro v hv
    obtain ⟨A, hA, _⟩ := hv_in_L4H v hv
    have hpos : 0 < L4H.card := card_pos.mpr ⟨A, hA⟩; omega
  · intro h1 h2
    obtain ⟨A, hAeq⟩ := card_eq_one.mp (hL4H_card.trans h1)
    have hAm : A ∈ L4H := hAeq ▸ mem_singleton_self A
    have hA4 : A.1.card = 4 := (mem_filter.mp hAm).2.2
    have hAL4 : A.1 ∈ ctx.L.filter fun b => b.card = 4 := mem_filter.mpr ⟨(mem_filter.mp A.2).1, hA4⟩
    have hsub : T.filter (fun v => ctx.d4 v = 1) ⊆ A.1 ∩ ctx.P := fun v hv => by
      obtain ⟨B, hB, hvB⟩ := hv_in_L4H v hv
      have hBA : B = A := mem_singleton.mp (hAeq ▸ hB)
      exact mem_inter.mpr ⟨hBA ▸ hvB, hTP (mem_filter.mp hv).1⟩
    have hle := card_le_card hsub
    have hFne : ctx.F.card ≠ ctx.P.card := by
      obtain ⟨v0, hv0⟩ := card_pos.mp (by omega : 0 < (T.filter fun v => ctx.d4 v = 1).card)
      have hv0T := (mem_filter.mp hv0).1
      have hsubF : ctx.F ⊆ ctx.P.erase v0 := fun x hx =>
        mem_erase.mpr ⟨fun h => disjoint_left.mp hTF hv0T (h ▸ hx), ctx.hFsub hx⟩
      have hPpos : 0 < ctx.P.card := card_pos.mpr ⟨v0, hTP hv0T⟩
      have hc := card_le_card hsubF; rw [card_erase_of_mem (hTP hv0T)] at hc; omega
    rcases ctx.hF_blk A.1 hAL4 (h2.trans hle) with heq | hge
    · exact absurd heq hFne
    · omega

lemma heavy_a_le2_F_lb (ctx : CtxH2) {T : Finset (Fin 13)}
    (hTP : T ⊆ ctx.P) (hTF : Disjoint T ctx.F)
    (hT_notSL : ∀ v ∈ T, ∀ cL ∈ ctx.Light, v ∉ ctx.S cL)
    (haH2 : ∑ c ∈ ctx.Heavy, ctx.a c = 2) (h3 : 3 ≤ (T.filter fun v => ctx.d4 v = 1).card) :
    3 ≤ ctx.F.card := by
  let L4H := ctx.L3.attach.filter fun A => ctx.c3 A ∈ ctx.Heavy ∧ A.1.card = 4
  have hL4H_2 : L4H.card = 2 := by
    have hbi : L4H = ctx.Heavy.biUnion fun c => ctx.L3.attach.filter fun A => ctx.c3 A = c ∧ A.1.card = 4 := by
      ext A; simp only [L4H, mem_filter, mem_attach, true_and, mem_biUnion]
      exact ⟨fun ⟨hH, h4⟩ => ⟨ctx.c3 A, hH, rfl, h4⟩, fun ⟨c, hcH, hEq, h4⟩ => ⟨hEq ▸ hcH, h4⟩⟩
    have hpw : (ctx.Heavy : Set (Fin 7)).PairwiseDisjoint fun c => ctx.L3.attach.filter fun A => ctx.c3 A = c ∧ A.1.card = 4 :=
      fun c₁ _ c₂ _ hne => disjoint_left.mpr fun A h1 h2 => hne (((mem_filter.mp h1).2.1).symm.trans (mem_filter.mp h2).2.1)
    rw [hbi, card_biUnion hpw, ← haH2]
    exact sum_congr rfl fun c _ => (ctx.ha_def c).symm
  have hsum_L4H : 3 ≤ ∑ A ∈ L4H, (A.1 ∩ ctx.P).card := by
    have hsub_bi : (T.filter fun v => ctx.d4 v = 1) ⊆ L4H.biUnion fun A => A.1 ∩ ctx.P := fun v hv => by
      obtain ⟨hvT, hd41⟩ := mem_filter.mp hv
      obtain ⟨blk, hblk⟩ := card_pos.mp (by omega : 0 < ctx.d4 v)
      obtain ⟨hblkL, hblk4, hvblk⟩ := mem_filter.mp hblk
      let B : ↑ctx.L3 := ⟨blk, mem_filter.mpr ⟨hblkL, by omega⟩⟩
      have hcH : ctx.c3 B ∈ ctx.Heavy := by
        rcases ctx.hw_split (ctx.c3 B) with h4 | h6
        · exfalso
          have hvS : v ∈ ctx.S (ctx.c3 B) := by rw [ctx.hS_def]; exact mem_biUnion.mpr ⟨B, mem_filter.mpr ⟨mem_attach _ _, rfl⟩, hvblk⟩
          exact hT_notSL v hvT (ctx.c3 B) (mem_filter.mpr ⟨mem_univ _, h4⟩) hvS
        · exact mem_filter.mpr ⟨mem_univ _, h6⟩
      exact mem_biUnion.mpr ⟨B, mem_filter.mpr ⟨mem_attach _ _, hcH, hblk4⟩, mem_inter.mpr ⟨hvblk, hTP hvT⟩⟩
    exact h3.trans ((card_le_card hsub_bi).trans card_biUnion_le)
  have hex2 : ∃ A ∈ L4H, 2 ≤ (A.1 ∩ ctx.P).card := by
    by_contra hall; push Not at hall
    have : ∑ A ∈ L4H, (A.1 ∩ ctx.P).card ≤ ∑ _A ∈ L4H, 1 := sum_le_sum fun A hA => by have := hall A hA; omega
    simp only [sum_const, smul_eq_mul, hL4H_2] at this; omega
  obtain ⟨AH, hAH, hAH2⟩ := hex2
  have hP3 : 3 ≤ ctx.P.card := h3.trans (card_le_card ((filter_subset _ _).trans hTP))
  rcases ctx.hF_blk AH.1 (mem_filter.mpr ⟨(mem_filter.mp AH.2).1, (mem_filter.mp hAH).2.2⟩) hAH2 with heq | hge <;> omega

lemma heavy4_two_w6_of_a2 (ctx : CtxH2) (hH4 : ctx.Heavy.card = 4)
    (haH2 : ∑ c ∈ ctx.Heavy, ctx.a c = 2) :
    2 ≤ (ctx.Heavy.filter fun c => ctx.w c = 6).card := by
  have hprof := (ctx.heavy_profile_6.2.2.2 hH4).2.2
  have hle2 : (ctx.Heavy.filter fun c => 1 ≤ ctx.a c).card ≤ 2 := by
    calc _ = ∑ _c ∈ ctx.Heavy.filter (fun c => 1 ≤ ctx.a c), 1 := by simp
      _ ≤ ∑ c ∈ ctx.Heavy.filter (fun c => 1 ≤ ctx.a c), ctx.a c := sum_le_sum fun c hc => (mem_filter.mp hc).2
      _ ≤ ∑ c ∈ ctx.Heavy, ctx.a c := sum_le_sum_of_subset (filter_subset _ _)
      _ = 2 := haH2
  have hu : (ctx.Heavy.filter fun c => ctx.w c = 6) ∪ (ctx.Heavy.filter fun c => 1 ≤ ctx.a c) = ctx.Heavy := by
    ext c; simp only [mem_union, mem_filter]; constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hc; have hw := (hprof c hc).2.1
      by_cases h0 : ctx.a c = 0; exact Or.inl ⟨hc, by omega⟩; exact Or.inr ⟨hc, by omega⟩
  have hd : Disjoint (ctx.Heavy.filter fun c => ctx.w c = 6) (ctx.Heavy.filter fun c => 1 ≤ ctx.a c) :=
    disjoint_left.mpr fun c h1 h2 => by
      have hw := (hprof c (mem_filter.mp h1).1).2.1
      have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hsp := card_union_of_disjoint hd; rw [hu, hH4] at hsp; omega

lemma heavy4_one_w6_of_a3 (ctx : CtxH2) (hH4 : ctx.Heavy.card = 4)
    (haH3 : ∑ c ∈ ctx.Heavy, ctx.a c = 3) :
    1 ≤ (ctx.Heavy.filter fun c => ctx.w c = 6).card := by
  have hprof := (ctx.heavy_profile_6.2.2.2 hH4).2.2
  by_contra h0
  have hall1 : ∀ c ∈ ctx.Heavy, 1 ≤ ctx.a c := fun c hc => by
    have hw := (hprof c hc).2.1
    by_contra hlt; exact h0 (card_pos.mpr ⟨c, mem_filter.mpr ⟨hc, by omega⟩⟩)
  have hge4 : 4 ≤ ∑ c ∈ ctx.Heavy, ctx.a c := by
    calc 4 = ∑ _c ∈ ctx.Heavy, 1 := by simp [hH4]
      _ ≤ _ := sum_le_sum hall1
  omega

lemma no_two_empty_w6_of_A3 (ctx : CtxH2) (hP4 : 4 ≤ ctx.P.card)
    {c0 : Fin 7} (hW0_8 : 8 ≤ ctx.W c0) (hA0_3 : 3 ≤ (ctx.A c0).card)
    (h2w6 : 2 ≤ (ctx.Heavy.filter fun c => ctx.w c = 6 ∧ ctx.A c = ∅).card) : False := by
  obtain ⟨cH1, hcH1, cH2, hcH2, hne⟩ := one_lt_card.mp (by omega : 1 < (ctx.Heavy.filter fun c => ctx.w c = 6 ∧ ctx.A c = ∅).card)
  have hW0_2 := ctx.two_W0P_add_P_le9
  have hsubW0 : ctx.A c0 ⊆ ctx.P.filter fun v => ctx.d4 v = 0 := fun v hv => by
    refine mem_filter.mpr ⟨ctx.hAsub c0 hv, ?_⟩
    by_contra hne0
    have hd4 : ctx.d4 v = 1 := by have := ctx.P_q_le3 (ctx.hAsub c0 hv); omega
    exact ctx.no_d4_1_of_two_empty_w6 hne hW0_8 (mem_filter.mp hcH1).2.1 (mem_filter.mp hcH1).2.2
      (mem_filter.mp hcH2).2.1 (mem_filter.mp hcH2).2.2 hv hd4
  have hc3 := hA0_3.trans (card_le_card hsubW0); omega


-- ============================================================================
-- Section 2: peel_P_le3 (n3 = 6, P.card <= 3)
-- ============================================================================
set_option maxHeartbeats 1200000 in
lemma peel_P_le3 (ctx : CtxH2) {U : Finset (Fin 7)} (hUsub : U ⊆ ctx.Active)
    (hUne : U.Nonempty) (hP3 : ctx.P.card ≤ 3) (hno : ∀ c ∈ U, ¬ ctx.CanLast U c) : False := by
  have hLH7 := ctx.light_add_heavy
  have hH_le4 := ctx.heavy_le4
  obtain ⟨hH_ge2, hH2_18, hH3_f, hH4_f⟩ := ctx.heavy_profile_6
  -- Step 1: U ⊆ Heavy (no Light color in U).
  have hU_sub_H : U ⊆ ctx.Heavy := fun c hcU => by
    rcases ctx.hw_split c with hw4 | hw6
    · exfalso
      have hW7 := ctx.W_ge_7_of_stuck hcU (hno c hcU)
      have hAc3 : 3 ≤ (ctx.A c).card := by dsimp only [W] at hW7; omega
      have hAc_leP : (ctx.A c).card ≤ ctx.P.card := card_le_card (ctx.hAsub c)
      have hAc_eqP : ctx.A c = ctx.P := eq_of_subset_of_card_le (ctx.hAsub c) (by omega)
      have hW7eq : ctx.W c = 7 := by dsimp only [W] at hW7 ⊢; omega
      exact (ctx.stuck_W7_char hcU hW7eq (hno c hcU) ctx.s (hAc_eqP.symm ▸ ctx.hFsub ctx.hsF)).2.1 ctx.hsF
    · exact mem_filter.mpr ⟨mem_univ c, hw6⟩
  -- Step 2: Every c ∈ U has 8 ≤ W c.
  have hU_W8 : ∀ c ∈ U, 8 ≤ ctx.W c := fun c hcU => by
    have h7 := ctx.W_ge_7_of_stuck hcU (hno c hcU)
    by_contra hlt
    have hW7 : ctx.W c = 7 := by omega
    obtain ⟨v0, hv0A⟩ := (mem_filter.mp (hUsub hcU)).2
    have hst := ctx.stuck_W7_char hcU hW7 (hno c hcU) v0 hv0A
    obtain ⟨cL, hcL⟩ := card_pos.mp (by omega : 0 < ctx.Light.card)
    have hwL4 : ctx.w cL ≤ 4 := (mem_filter.mp hcL).2
    have hcLU : cL ∉ U := fun hU => by
      have := (mem_filter.mp (hU_sub_H hU)).2; omega
    have hv0_notSL : v0 ∉ ctx.S cL := fun hvS => by
      have hne : cL ≠ c := fun h => hcLU (h ▸ hcU)
      have h1 : 1 ≤ (univ.filter fun c' : Fin 7 => c' ≠ c ∧ v0 ∈ ctx.S c' ∧
          (ctx.w c' ≤ 4 ∨ ∃ A : ↑ctx.L3, ctx.c3 A = c' ∧ v0 ∈ A.1 ∧ ctx.w c + A.1.card < ctx.w c')).card :=
        card_pos.mpr ⟨cL, mem_filter.mpr ⟨mem_univ cL, hne, hvS, Or.inl hwL4⟩⟩
      have hHb := ctx.Hbonus_ge_light_and_heavy v0 c; omega
    have hv0_notAL : v0 ∉ ctx.A cL := fun hvA => by
      have h1 : 1 ≤ ctx.saved U v0 := card_pos.mpr ⟨cL, mem_filter.mpr ⟨mem_univ cL, hcLU, hvA⟩⟩
      omega
    have havL := ctx.avail_light_ge2 (ctx.hAsub c hv0A) hwL4 hv0_notSL
    have hm := ctx.moveH hv0A hv0_notSL hv0_notAL (by omega) (mem_filter.mp (hU_sub_H hcU)).2 hwL4
    have hsub : ctx.A cL ⊆ ctx.P.erase v0 := fun x hx =>
      mem_erase.mpr ⟨fun h => hv0_notAL (h ▸ hx), ctx.hAsub cL hx⟩
    have hc := card_le_card hsub; rw [card_erase_of_mem (ctx.hAsub c hv0A)] at hc
    dsimp only [W] at hm hW7; omega
  -- Step 3: For every c ∈ U and v ∈ A c: Light ⊆ S/A at v, so Light.card <= Hbonus + saved,
  -- hence 6 + Light.card + [v ∈ F] <= w c + score U c v.
  have hLight_cov : ∀ c ∈ U, ∀ v ∈ ctx.A c, ∀ cL ∈ ctx.Light, v ∈ ctx.S cL ∨ v ∈ ctx.A cL :=
    fun c hcU v hvA cL hcL => by
      by_contra hneither; push Not at hneither
      have hwL4 : ctx.w cL ≤ 4 := (mem_filter.mp hcL).2
      have hav := ctx.avail_light_ge2 (ctx.hAsub c hvA) hwL4 hneither.1
      have hm := ctx.moveH hvA hneither.1 hneither.2 (by omega) (mem_filter.mp (hU_sub_H hcU)).2 hwL4
      have hW8 := hU_W8 c hcU
      have hWL7 : ctx.W cL ≤ 7 := by
        have := card_le_card (ctx.hAsub cL); dsimp only [W]; omega
      omega
  have hU_bonus_geL : ∀ c ∈ U, ∀ v ∈ ctx.A c, ctx.Light.card ≤ ctx.Hbonus v c + ctx.saved U v :=
    fun c hcU v hvA => by
      have hsub : ctx.Light ⊆ univ.filter fun c' : Fin 7 => c' ∉ U ∧ ctx.w c' ≤ 4 ∧
          (ctx.W c' + 2 ≤ ctx.W c ∨ (6 ≤ ctx.w c ∧ ctx.W c' + 1 ≤ ctx.W c)) := fun cL hcL => by
        have hwL4 : ctx.w cL ≤ 4 := (mem_filter.mp hcL).2
        have hcLU : cL ∉ U := fun hU => by have := (mem_filter.mp (hU_sub_H hU)).2; omega
        have hW8 := hU_W8 c hcU
        have hWL7 : ctx.W cL ≤ 7 := by have := card_le_card (ctx.hAsub cL); dsimp only [W]; omega
        exact mem_filter.mpr ⟨mem_univ cL, hcLU, hwL4, Or.inr ⟨(mem_filter.mp (hU_sub_H hcU)).2, by omega⟩⟩
      exact (card_le_card hsub).trans (ctx.double_bonus_of_light_out hcU hvA)
  have hU_score_lb : ∀ c ∈ U, ∀ v ∈ ctx.A c,
      6 + ctx.Light.card + (if v ∈ ctx.F then 1 else 0) ≤ ctx.w c + ctx.score U c v := fun c hcU v hvA => by
    have hms := ctx.master_score hcU hvA
    have hbl := hU_bonus_geL c hcU v hvA
    omega
  -- Helper: Hall succeeds if score >= 2 + [v in F] on all v in A c!
  have hHall_2F : ∀ c ∈ U, (∀ v ∈ ctx.A c, 2 + (if v ∈ ctx.F then 1 else 0) ≤ ctx.score U c v) → False :=
    fun c hcU hsc => hno c hcU (Or.inl fun b => by
      by_cases hbr : (ctx.A c).card ≤ b
      · exact (card_le_card (filter_subset _ _)).trans hbr
      · by_cases hb1 : b ≤ 1
        · have h0 : ((ctx.A c).filter fun v => ctx.score U c v ≤ b).card = 0 := by
            rw [card_eq_zero, eq_empty_iff_forall_notMem]
            intro v hv; have := hsc v (mem_filter.mp hv).1; have := (mem_filter.mp hv).2; omega
          omega
        · have hb2 : b = 2 := by have := card_le_card (ctx.hAsub c); omega
          have hAc3 : (ctx.A c).card = 3 := by have := card_le_card (ctx.hAsub c); omega
          have hAc_eqP : ctx.A c = ctx.P := eq_of_subset_of_card_le (ctx.hAsub c) (by omega)
          have hsA : ctx.s ∈ ctx.A c := hAc_eqP.symm ▸ ctx.hFsub ctx.hsF
          have hsub : (ctx.A c).filter (fun v => ctx.score U c v ≤ b) ⊆ (ctx.A c).erase ctx.s := fun v hv => by
            refine mem_erase.mpr ⟨fun h => ?_, (mem_filter.mp hv).1⟩
            subst h; have h1 := hsc ctx.s hsA; rw [if_pos ctx.hsF] at h1
            have := (mem_filter.mp hv).2; omega
          have hc := card_le_card hsub; rw [card_erase_of_mem hsA] at hc; omega)
  -- Helper: Hall succeeds if score >= 1 on A c, |A c| = 2, and some v0 in A c has score >= 2!
  have hHall_12 : ∀ c ∈ U, (ctx.A c).card = 2 → (∀ v ∈ ctx.A c, 1 ≤ ctx.score U c v) →
      (∃ v0 ∈ ctx.A c, 2 ≤ ctx.score U c v0) → False :=
    fun c hcU hAc2 h1 ⟨v0, hv0A, hv0sc⟩ => hno c hcU (Or.inl fun b => by
      by_cases hbr : (ctx.A c).card ≤ b
      · exact (card_le_card (filter_subset _ _)).trans hbr
      · by_cases hb0 : b = 0
        · have h0 : ((ctx.A c).filter fun v => ctx.score U c v ≤ b).card = 0 := by
            rw [card_eq_zero, eq_empty_iff_forall_notMem]
            intro v hv; have := h1 v (mem_filter.mp hv).1; have := (mem_filter.mp hv).2; omega
          omega
        · have hb1 : b = 1 := by omega
          have hsub : (ctx.A c).filter (fun v => ctx.score U c v ≤ b) ⊆ (ctx.A c).erase v0 := fun v hv => by
            refine mem_erase.mpr ⟨fun h => ?_, (mem_filter.mp hv).1⟩
            subst h; have := (mem_filter.mp hv).2; omega
          have hc := card_le_card hsub; rw [card_erase_of_mem hv0A] at hc; omega)
  -- Helper: Hall succeeds if score >= 1 on A c and |A c| = 1!
  have hHall_11 : ∀ c ∈ U, (ctx.A c).card = 1 → (∀ v ∈ ctx.A c, 1 ≤ ctx.score U c v) → False :=
    fun c hcU hAc1 h1 => hno c hcU (Or.inl fun b => by
      by_cases hbr : (ctx.A c).card ≤ b
      · exact (card_le_card (filter_subset _ _)).trans hbr
      · have hb0 : b = 0 := by omega
        have h0 : ((ctx.A c).filter fun v => ctx.score U c v ≤ b).card = 0 := by
          rw [card_eq_zero, eq_empty_iff_forall_notMem]
          intro v hv; have := h1 v (mem_filter.mp hv).1; have := (mem_filter.mp hv).2; omega
        omega)
  -- Helper: For any v ∈ P, (d4 v + d3 v) + need v = 7 - (2*d4 v + d3 v) - [v ∈ F]!
  have hSA_eq : ∀ v ∈ ctx.P,
      ctx.d4 v + ctx.d3 v + ctx.need v + (2 * ctx.d4 v + ctx.d3 v) + (if v ∈ ctx.F then 1 else 0) = 7 := fun v hvP => by
    have h12 := ctx.deg12 v; have hq := ctx.P_q_le3 hvP
    have hnd := ctx.hneed_def v; rw [if_pos hvP] at hnd
    change ctx.need v = if v ∈ ctx.F then ctx.d2 v - 6 else ctx.d2 v - 5 at hnd
    split_ifs at hnd ⊢ <;> omega
  -- Helper: If F = {s} and P.card = 3, then every v ∈ P has d4 v = 0 (so W0 = 3 => a c <= 1 for all c)!
  have hF1_a_le1 : ctx.P.card = 3 → ctx.F.card = 1 →
      (∀ v ∈ ctx.P.erase ctx.s, ctx.d4 v = 0 ∧ ctx.d3 v = 1 ∧ ctx.d2 v = 10 ∧ ctx.need v = 5) ∧
      (ctx.d4 ctx.s = 0 ∧ ctx.d3 ctx.s ≤ 1 ∧ 10 ≤ ctx.d2 ctx.s) ∧
      (∀ c : Fin 7, ctx.a c ≤ 1) := fun hP3eq hF1 => by
    have hFeq : ctx.F = {ctx.s} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr ctx.hsF) (by rw [card_singleton]; omega)).symm
    have her_q : ∀ v ∈ ctx.P.erase ctx.s, 2 * ctx.d4 v + ctx.d3 v ≤ 1 := fun v hv => by
      by_contra h2
      have := ctx.hF_q2 ⟨v, hv, by change 2 ≤ 2 * ctx.d4 v + ctx.d3 v; omega⟩; omega
    have her_char : ∀ v ∈ ctx.P.erase ctx.s, ctx.d4 v = 0 ∧ ctx.d3 v = 1 ∧ ctx.d2 v = 10 ∧ ctx.need v = 5 := fun v hv => by
      have hvP := mem_of_mem_erase hv; have hvne := (mem_erase.mp hv).1
      have hq1 := her_q v hv; have h12 := ctx.deg12 v
      have hdne12 : ctx.d2 v ≠ 12 := fun h12v => hvne (ctx.eq_s_of_d2_12 hvP h12v)
      have hd4 : ctx.d4 v = 0 := by omega
      have hd3 : ctx.d3 v = 1 := by omega
      have hd2 : ctx.d2 v = 10 := by omega
      have hvnF : v ∉ ctx.F := by rw [hFeq]; exact notMem_singleton.mpr hvne
      have hnd := ctx.hneed_def v; rw [if_pos hvP, if_neg hvnF] at hnd
      change ctx.need v = ctx.d2 v - 5 at hnd
      exact ⟨hd4, hd3, hd2, by omega⟩
    obtain ⟨u0, hu0⟩ := card_pos.mp (by rw [card_erase_of_mem (ctx.hFsub ctx.hsF), hP3eq]; omega : 0 < (ctx.P.erase ctx.s).card)
    have hds10 : 10 ≤ ctx.d2 ctx.s := by
      have h1 := ctx.hsmax u0 (mem_of_mem_erase hu0); change ctx.d2 u0 ≤ ctx.d2 ctx.s at h1
      have := (her_char u0 hu0).2.2.1; omega
    have hs_char : ctx.d4 ctx.s = 0 ∧ ctx.d3 ctx.s ≤ 1 ∧ 10 ≤ ctx.d2 ctx.s := by
      have h12 := ctx.deg12 ctx.s; exact ⟨by omega, by omega, hds10⟩
    have hP_W0 : ctx.P ⊆ univ.filter fun v : Fin 13 => ctx.d4 v = 0 := fun v hvP => by
      by_cases hvs : v = ctx.s
      · subst hvs; exact mem_filter.mpr ⟨mem_univ _, hs_char.1⟩
      · exact mem_filter.mpr ⟨mem_univ _, (her_char v (mem_erase.mpr ⟨hvs, hvP⟩)).1⟩
    have hW0_3 : 3 ≤ (univ.filter fun v : Fin 13 => ctx.d4 v = 0).card := by
      have := card_le_card hP_W0; omega
    have h9 := ctx.W0W1_a2_le9
    have ha_le1 : ∀ c : Fin 7, ctx.a c ≤ 1 := fun c => by
      by_contra hgt
      have ha2 : ctx.a c = 2 := by have := ctx.ha_le2 c; omega
      have hpos : 1 ≤ (univ.filter fun x : Fin 7 => ctx.a x = 2).card :=
        card_pos.mpr ⟨c, mem_filter.mpr ⟨mem_univ c, ha2⟩⟩
      omega
    exact ⟨her_char, hs_char, ha_le1⟩
  -- Helper: From a vertex v ∈ A c0 (c0 ∈ U), if we know Light.card + 1 + |Extra| > (d4 v + d3 v) + need v:
  -- Specifically, count distinct colors in (S c ∨ A c) at v!
  have hSA_card : ∀ v ∈ ctx.P,
      (univ.filter fun c : Fin 7 => v ∈ ctx.S c ∨ v ∈ ctx.A c).card = ctx.d4 v + ctx.d3 v + ctx.need v := fun v hvP => by
    have hu : (univ.filter fun c : Fin 7 => v ∈ ctx.S c ∨ v ∈ ctx.A c) =
        (univ.filter fun c : Fin 7 => v ∈ ctx.S c) ∪ (univ.filter fun c : Fin 7 => v ∈ ctx.A c) := by
      ext c; simp only [mem_filter, mem_union, mem_univ, true_and]
    have hd : Disjoint (univ.filter fun c : Fin 7 => v ∈ ctx.S c) (univ.filter fun c : Fin 7 => v ∈ ctx.A c) :=
      disjoint_left.mpr fun c h1 h2 => (ctx.hAval c v (mem_filter.mp h2).2).1 (mem_filter.mp h1).2
    rw [hu, card_union_of_disjoint hd, ctx.card_S_mem_eq_dL3 v, ctx.hAdeg v hvP]
  -- Pick c0 ∈ U with w c0 <= 10 (cannot all be 11 by peel_all_w11).
  have hex_le10 : ∃ c0 ∈ U, ctx.w c0 ≤ 10 := by
    by_contra hnone; push Not at hnone
    obtain ⟨c, hcU, hcan⟩ := ctx.peel_all_w11 hUsub hUne (fun c hc => by have := hnone c hc; have := ctx.w_le11_of_active (hUsub hc); omega)
    exact hno c hcU hcan
  obtain ⟨c0, hc0U, hw0_le10⟩ := hex_le10
  have hc0H : c0 ∈ ctx.Heavy := hU_sub_H hc0U
  have hA0_pos : 1 ≤ (ctx.A c0).card := card_pos.mpr (mem_filter.mp (hUsub hc0U)).2
  have hA0_leP : (ctx.A c0).card ≤ ctx.P.card := card_le_card (ctx.hAsub c0)
  have hA0_le3 : (ctx.A c0).card ≤ 3 := hA0_leP.trans hP3
  -- Every c ∈ U has 4 + Light.card + 1 <= w c (Wait: if w c <= 4 + Light.card, score >= 2 + [v in F] => Hall!).
  have hU_w_lb : ∀ c ∈ U, 5 + ctx.Light.card ≤ ctx.w c := fun c hcU => by
    by_contra hlt
    exact hHall_2F c hcU fun v hvA => by have := hU_score_lb c hcU v hvA; omega
  -- Now split on Heavy.card ∈ {4, 3, 2}!
  by_cases hH4 : ctx.Heavy.card = 4
  · -- Case 1: Heavy.card = 4, Light.card = 3, every c ∈ U has w c = 8 (a c = 2, b c = 0)!
    have hL3 : ctx.Light.card = 3 := by omega
    obtain ⟨hHsum, haH2, hHchar⟩ := hH4_f hH4
    have hU_w8 : ∀ c ∈ U, ctx.w c = 8 ∧ ctx.a c = 2 := fun c hcU => by
      have h1 := hU_w_lb c hcU
      have h2 := hHchar c (hU_sub_H hcU); omega
    have hw0_8 : ctx.w c0 = 8 := (hU_w8 c0 hc0U).1
    have ha0_2 : ctx.a c0 = 2 := (hU_w8 c0 hc0U).2
    have hsc1 : ∀ v ∈ ctx.A c0, 1 + (if v ∈ ctx.F then 1 else 0) ≤ ctx.score U c0 v := fun v hvA => by
      have := hU_score_lb c0 hc0U v hvA; omega
    -- Cannot have |A c0| = 1:
    have hA0_ge2 : 2 ≤ (ctx.A c0).card := by
      by_contra hlt; exact hHall_11 c0 hc0U (by omega) fun v hv => by have := hsc1 v hv; omega
    -- Cannot have F.card = 1 and P.card = 3 (would force a c <= 1, contradicting a c0 = 2):
    have hF_ge2_of_P3 : ctx.P.card = 3 → 2 ≤ ctx.F.card := fun hP3eq => by
      by_contra hlt
      have hF1 : ctx.F.card = 1 := by have : 1 ≤ ctx.F.card := card_pos.mpr ⟨ctx.s, ctx.hsF⟩; omega
      have := (hF1_a_le1 hP3eq hF1).2.2 c0; omega
    -- Cannot have |A c0| = 2:
    have hA0_eq3 : (ctx.A c0).card = 3 := by
      by_contra hne
      have hA0_2 : (ctx.A c0).card = 2 := by omega
      have hAF_ne : (ctx.A c0 ∩ ctx.F).Nonempty := by
        by_cases hP2 : ctx.P.card = 2
        · have hEq : ctx.A c0 = ctx.P := eq_of_subset_of_card_le (ctx.hAsub c0) (by omega)
          exact ⟨ctx.s, mem_inter.mpr ⟨hEq.symm ▸ ctx.hFsub ctx.hsF, ctx.hsF⟩⟩
        · have hP3eq : ctx.P.card = 3 := by omega
          have hF2 := hF_ge2_of_P3 hP3eq
          by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
          have hd : Disjoint (ctx.A c0) ctx.F := disjoint_iff_inter_eq_empty.mpr hemp
          have hle := card_le_card (union_subset (ctx.hAsub c0) ctx.hFsub)
          rw [card_union_of_disjoint hd] at hle; omega
      obtain ⟨f0, hf0⟩ := hAF_ne
      exact hHall_12 c0 hc0U hA0_2 (fun v hv => by have := hsc1 v hv; omega)
        ⟨f0, (mem_inter.mp hf0).1, by have h := hsc1 f0 (mem_inter.mp hf0).1; rw [if_pos (mem_inter.mp hf0).2] at h; omega⟩
    -- So |A c0| = 3, P.card = 3, A c0 = P, W c0 = 11, F.card >= 2!
    have hP3eq : ctx.P.card = 3 := by omega
    have hA0_eqP : ctx.A c0 = ctx.P := eq_of_subset_of_card_le (ctx.hAsub c0) (by omega)
    have hF2 := hF_ge2_of_P3 hP3eq
    have hW0_11 : ctx.W c0 = 11 := by dsimp only [W]; omega
    -- U.card <= 2 (since sum a = 5 and every c ∈ U has a c = 2)!
    have hU_le2 : U.card ≤ 2 := by
      have h2U : 2 * U.card = ∑ c ∈ U, ctx.a c := by
        calc 2 * U.card = ∑ _c ∈ U, 2 := by simp [mul_comm]
          _ = ∑ c ∈ U, ctx.a c := sum_congr rfl fun c hc => (hU_w8 c hc).2.symm
      have hle5 : ∑ c ∈ U, ctx.a c ≤ 5 := by
        rw [← ctx.hsum_a]; exact sum_le_sum_of_subset (subset_univ U)
      omega
    -- So Heavy \ U has card >= 2, giving two distinct c2, c3 in Heavy \ U with w <= 7!
    have hHU_ge2 : 2 ≤ (ctx.Heavy \ U).card := by
      rw [card_sdiff_of_subset hU_sub_H]; omega
    obtain ⟨c2, hc2⟩ := card_pos.mp (by omega : 0 < (ctx.Heavy \ U).card)
    obtain ⟨c3, hc3, hne32⟩ := exists_mem_ne (by omega : 1 < (ctx.Heavy \ U).card) c2
    have hc2H := (mem_sdiff.mp hc2).1; have hc2U := (mem_sdiff.mp hc2).2
    have hc3H := (mem_sdiff.mp hc3).1; have hc3U := (mem_sdiff.mp hc3).2
    -- Wait: can c2 or c3 have w = 8? At most ONE of {c2, c3} if U.card = 1!
    -- Better: EVERY c ∈ Heavy \ U has w c <= 8, and since a c0 = 2 and sum a = 5,
    -- AT MOST ONE color in Heavy.erase c0 has a = 2 (w = 8), so at least ONE of c2, c3 has w <= 7,
    -- AND wait: if |U| = 2, BOTH c2, c3 have w <= 7; if |U| = 1, can one of c2, c3 have w = 8?
    -- Check! Even if w c2 = 8: for s ∈ F, we only need w c2 <= 7 OR d2 s >= 9!
    -- Wait: if w c2 = 8, then c0, c2 have a = 2, so the OTHER TWO colors c3, c4 in Heavy \ {c0, c2} BOTH have a <= 1 => w <= 7 and ∉ U!
    -- So in ALL cases there exist TWO distinct c2', c3' in Heavy \ U with w c2' <= 7 and w c3' <= 7!!
    have hHU7_ge2 : 2 ≤ ((ctx.Heavy \ U).filter fun c => ctx.w c ≤ 7).card := by
      have ha2_le2 : (univ.filter fun c : Fin 7 => ctx.a c = 2).card ≤ 2 := by
        have h1 : 2 * (univ.filter fun c : Fin 7 => ctx.a c = 2).card = ∑ c ∈ univ.filter (fun c : Fin 7 => ctx.a c = 2), ctx.a c := by
          calc _ = ∑ _c ∈ univ.filter (fun c : Fin 7 => ctx.a c = 2), 2 := by simp [mul_comm]
            _ = _ := sum_congr rfl fun c hc => (mem_filter.mp hc).2.symm
        have h2 : ∑ c ∈ univ.filter (fun c : Fin 7 => ctx.a c = 2), ctx.a c ≤ 5 := by
          rw [← ctx.hsum_a]; exact sum_le_sum_of_subset (subset_univ _)
        omega
      have hsub : ctx.Heavy \ (univ.filter fun c : Fin 7 => ctx.a c = 2) ⊆ (ctx.Heavy \ U).filter fun c => ctx.w c ≤ 7 := fun c hc => by
        obtain ⟨hcH, hna2⟩ := mem_sdiff.mp hc
        have hcU : c ∉ U := fun hU => hna2 (mem_filter.mpr ⟨mem_univ c, (hU_w8 c hU).2⟩)
        have ha1 : ctx.a c ≤ 1 := by
          have := ctx.ha_le2 c; have hne2 : ctx.a c ≠ 2 := fun h => hna2 (mem_filter.mpr ⟨mem_univ c, h⟩); omega
        have hw7 : ctx.w c ≤ 7 := by have := (hHchar c hcH).2.1; omega
        exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hcH, hcU⟩, hw7⟩
      have hcard := card_le_card hsub
      have hsd := card_sdiff_add_card_inter ctx.Heavy (univ.filter fun c : Fin 7 => ctx.a c = 2)
      have hinter_le : (ctx.Heavy ∩ univ.filter fun c : Fin 7 => ctx.a c = 2).card ≤ 2 :=
        (card_le_card inter_subset_right).trans ha2_le2
      omega
    obtain ⟨d2c, hd2c⟩ := card_pos.mp (by omega : 0 < ((ctx.Heavy \ U).filter fun c => ctx.w c ≤ 7).card)
    obtain ⟨d3c, hd3c, hne32'⟩ := exists_mem_ne (by omega : 1 < ((ctx.Heavy \ U).filter fun c => ctx.w c ≤ 7).card) d2c
    have hd2H := (mem_sdiff.mp (mem_filter.mp hd2c).1).1; have hd2U := (mem_sdiff.mp (mem_filter.mp hd2c).1).2
    have hd2w := (mem_filter.mp hd2c).2
    have hd3H := (mem_sdiff.mp (mem_filter.mp hd3c).1).1; have hd3U := (mem_sdiff.mp (mem_filter.mp hd3c).1).2
    have hd3w := (mem_filter.mp hd3c).2
    -- Since c0 fails Hall on A c0 = P (|P|=3) and F.card >= 2 (each f in F has score >= 2, others >= 1),
    -- EVERY f in F must have score U c0 f = 2!
    have hs_sc2 : ctx.score U c0 ctx.s = 2 := by
      have hge2 : 2 ≤ ctx.score U c0 ctx.s := by have := hsc1 ctx.s (hA0_eqP.symm ▸ ctx.hFsub ctx.hsF); rw [if_pos ctx.hsF] at this; omega
      by_contra hne
      have hge3 : 3 ≤ ctx.score U c0 ctx.s := by omega
      exact hno c0 hc0U (Or.inl fun b => by
        by_cases hbr : 3 ≤ b
        · exact (card_le_card (filter_subset _ _)).trans (by omega)
        · by_cases hb0 : b = 0
          · have h0 : ((ctx.A c0).filter fun v => ctx.score U c0 v ≤ b).card = 0 := by
              rw [card_eq_zero, eq_empty_iff_forall_notMem]
              intro v hv; have := hsc1 v (mem_filter.mp hv).1; have := (mem_filter.mp hv).2; omega
            omega
          · by_cases hb1 : b = 1
            · have hsub : (ctx.A c0).filter (fun v => ctx.score U c0 v ≤ b) ⊆ ctx.P \ ctx.F := fun v hv => by
                refine mem_sdiff.mpr ⟨ctx.hAsub c0 (mem_filter.mp hv).1, fun hvF => ?_⟩
                have h := hsc1 v (mem_filter.mp hv).1; rw [if_pos hvF] at h
                have := (mem_filter.mp hv).2; omega
              have hc := card_le_card hsub; rw [card_sdiff_of_subset ctx.hFsub] at hc; omega
            · have hb2 : b = 2 := by omega
              have hsub : (ctx.A c0).filter (fun v => ctx.score U c0 v ≤ b) ⊆ (ctx.A c0).erase ctx.s := fun v hv => by
                refine mem_erase.mpr ⟨fun h => ?_, (mem_filter.mp hv).1⟩
                subst h; have := (mem_filter.mp hv).2; omega
              have hc := card_le_card hsub; rw [card_erase_of_mem (hA0_eqP.symm ▸ ctx.hFsub ctx.hsF)] at hc; omega)
    -- From score U c0 s = 2: Hbonus s c0 + saved U s = 3 = Light.card!
    have hsA0 : ctx.s ∈ ctx.A c0 := hA0_eqP.symm ▸ ctx.hFsub ctx.hsF
    have hs_bs3 : ctx.Hbonus ctx.s c0 + ctx.saved U ctx.s = 3 := by
      have h1 := ctx.master_score hc0U hsA0; rw [if_pos ctx.hsF] at h1
      have h2 := hU_bonus_geL c0 hc0U ctx.s hsA0; omega
    -- Hence s ∉ A d2c and s ∉ A d3c (since every Light cL already uses 1 of Hbonus + saved)!
    have hs_notA_outH : ∀ cH ∈ ctx.Heavy, cH ∉ U → ctx.s ∉ ctx.A cH := fun cH hcHH hcHU hsA => by
      have h1 : (ctx.Light.filter fun cL => ctx.s ∈ ctx.S cL).card ≤ ctx.Hbonus ctx.s c0 := by
        have hsub : ctx.Light.filter (fun cL => ctx.s ∈ ctx.S cL) ⊆
            univ.filter fun c' : Fin 7 => c' ≠ c0 ∧ ctx.s ∈ ctx.S c' ∧
              (ctx.w c' ≤ 4 ∨ ∃ A : ↑ctx.L3, ctx.c3 A = c' ∧ ctx.s ∈ A.1 ∧ ctx.w c0 + A.1.card < ctx.w c') := fun cL hcL => by
          obtain ⟨hcLm, hsS⟩ := mem_filter.mp hcL
          have hwL := (mem_filter.mp hcLm).2
          exact mem_filter.mpr ⟨mem_univ cL, fun h => by subst h; omega, hsS, Or.inl hwL⟩
        exact (card_le_card hsub).trans (ctx.Hbonus_ge_light_and_heavy ctx.s c0)
      have h2 : (ctx.Light.filter fun cL => ctx.s ∈ ctx.A cL).card + 1 ≤ ctx.saved U ctx.s := by
        have hsub : insert cH (ctx.Light.filter fun cL => ctx.s ∈ ctx.A cL) ⊆
            univ.filter fun c' : Fin 7 => c' ∉ U ∧ ctx.s ∈ ctx.A c' := by
          refine insert_subset (mem_filter.mpr ⟨mem_univ cH, hcHU, hsA⟩) fun cL hcL => ?_
          obtain ⟨hcLm, hsAL⟩ := mem_filter.mp hcL
          have hcLU : cL ∉ U := fun hU => by have := (mem_filter.mp (hU_sub_H hU)).2; have := (mem_filter.mp hcLm).2; omega
          exact mem_filter.mpr ⟨mem_univ cL, hcLU, hsAL⟩
        have hnot : cH ∉ ctx.Light.filter fun cL => ctx.s ∈ ctx.A cL := fun h => by
          have := (mem_filter.mp (mem_filter.mp h).1).2; have := (mem_filter.mp hcHH).2; omega
        have hc := card_le_card hsub; rw [card_insert_of_notMem hnot] at hc; exact hc
      have hcovL : ctx.Light ⊆ (ctx.Light.filter fun cL => ctx.s ∈ ctx.S cL) ∪ (ctx.Light.filter fun cL => ctx.s ∈ ctx.A cL) :=
        fun cL hcL => by
          rcases hLight_cov c0 hc0U ctx.s hsA0 cL hcL with hS | hA
          · exact mem_union_left _ (mem_filter.mpr ⟨hcL, hS⟩)
          · exact mem_union_right _ (mem_filter.mpr ⟨hcL, hA⟩)
      have h3 := (card_le_card hcovL).trans (card_union_le _ _); omega
    have hs_notAd2 := hs_notA_outH d2c hd2H hd2U
    have hs_notAd3 := hs_notA_outH d3c hd3H hd3U
    -- Check d2 s: must be >= 7 (since s in A c0 => need s >= 1).
    have hns_ge1 : 1 ≤ ctx.need ctx.s := by
      rw [← ctx.hAdeg ctx.s (ctx.hFsub ctx.hsF)]; exact card_pos.mpr ⟨c0, mem_filter.mpr ⟨mem_univ c0, hsA0⟩⟩
    have hnd_s := ctx.hneed_def ctx.s; rw [if_pos (ctx.hFsub ctx.hsF), if_pos ctx.hsF] at hnd_s
    change ctx.need ctx.s = ctx.d2 ctx.s - 6 at hnd_s
    have hds_ge7 : 7 ≤ ctx.d2 ctx.s := by omega
    by_cases hds7 : ctx.d2 ctx.s = 7
    · -- need s = 1 => s is ONLY in A c0 => s ∈ S cL for ALL 3 Light colors => d4 s + d3 s >= 3, contradicts d2 s = 7!
      have hL_sub_S : ctx.Light ⊆ univ.filter fun c : Fin 7 => ctx.s ∈ ctx.S c := fun cL hcL => by
        rcases hLight_cov c0 hc0U ctx.s hsA0 cL hcL with hS | hA
        · exact mem_filter.mpr ⟨mem_univ cL, hS⟩
        · exfalso
          have hne : cL ≠ c0 := fun h => by subst h; have := (mem_filter.mp hcL).2; omega
          have h2le : 2 ≤ (univ.filter fun c : Fin 7 => ctx.s ∈ ctx.A c).card := by
            have hsub : ({cL, c0} : Finset (Fin 7)) ⊆ univ.filter fun c => ctx.s ∈ ctx.A c :=
              insert_subset (mem_filter.mpr ⟨mem_univ cL, hA⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ c0, hsA0⟩))
            have := card_le_card hsub; rw [card_pair hne] at this; exact this
          rw [ctx.hAdeg ctx.s (ctx.hFsub ctx.hsF)] at h2le; omega
      have h3le := card_le_card hL_sub_S
      rw [ctx.card_S_mem_eq_dL3 ctx.s] at h3le
      have := ctx.deg12 ctx.s; have := ctx.P_q_le3 (ctx.hFsub ctx.hsF); omega
    · -- d2 s >= 8 => avail s d2c >= 1 and avail s d3c >= 1 => move1 forces s ∈ S d2c and s ∈ S d3c!
      have hds8 : 8 ≤ ctx.d2 ctx.s := by omega
      have hs_in_S : ∀ cH ∈ ctx.Heavy, cH ∉ U → ctx.w cH ≤ 7 → ctx.s ∈ ctx.S cH := fun cH hcHH hcHU hw7 => by
        by_contra hsnotS
        have hav := ctx.avail_ge_H hsnotS
        have hsnotA := hs_notA_outH cH hcHH hcHU
        have hm := ctx.move1 hsA0 hsnotS hsnotA (by omega)
        have hsubA : ctx.A cH ⊆ ctx.P.erase ctx.s := fun x hx =>
          mem_erase.mpr ⟨fun h => hsnotA (h ▸ hx), ctx.hAsub cH hx⟩
        have hcA := card_le_card hsubA; rw [card_erase_of_mem (ctx.hFsub ctx.hsF)] at hcA
        dsimp only [W] at hm hW0_11; omega
      have hsSd2 := hs_in_S d2c hd2H hd2U hd2w
      have hsSd3 := hs_in_S d3c hd3H hd3U hd3w
      -- Now s ∈ S c ∨ s ∈ A c for ALL 3 Light colors + c0 + d2c + d3c (6 distinct colors!),
      -- while (d4 s + d3 s) + need s = 6 - (2*d4 s + d3 s) <= 4 (since d4 s + d3 s >= 2)!
      have hsub6 : insert c0 (insert d2c (insert d3c ctx.Light)) ⊆
          univ.filter fun c : Fin 7 => ctx.s ∈ ctx.S c ∨ ctx.s ∈ ctx.A c := by
        refine insert_subset (mem_filter.mpr ⟨mem_univ c0, Or.inr hsA0⟩)
          (insert_subset (mem_filter.mpr ⟨mem_univ d2c, Or.inl hsSd2⟩)
            (insert_subset (mem_filter.mpr ⟨mem_univ d3c, Or.inl hsSd3⟩) fun cL hcL =>
              mem_filter.mpr ⟨mem_univ cL, hLight_cov c0 hc0U ctx.s hsA0 cL hcL⟩))
      have hd3nL : d3c ∉ ctx.Light := fun h => by have := (mem_filter.mp h).2; have := (mem_filter.mp hd3H).2; omega
      have hd2n : d2c ∉ insert d3c ctx.Light := fun h => by
        rcases mem_insert.mp h with rfl | hL
        · exact hne32' rfl
        · have := (mem_filter.mp hL).2; have := (mem_filter.mp hd2H).2; omega
      have hc0n : c0 ∉ insert d2c (insert d3c ctx.Light) := fun h => by
        rcases mem_insert.mp h with rfl | h2
        · exact hd2U hc0U
        · rcases mem_insert.mp h2 with rfl | hL
          · exact hd3U hc0U
          · have := (mem_filter.mp hL).2; omega
      have h6le := card_le_card hsub6
      rw [card_insert_of_notMem hc0n, card_insert_of_notMem hd2n, card_insert_of_notMem hd3nL,
          hSA_card ctx.s (ctx.hFsub ctx.hsF)] at h6le
      have h2S : 2 ≤ ctx.d4 ctx.s + ctx.d3 ctx.s := by
        rw [← ctx.card_S_mem_eq_dL3 ctx.s]
        have hsub2 : ({d2c, d3c} : Finset (Fin 7)) ⊆ univ.filter fun c => ctx.s ∈ ctx.S c :=
          insert_subset (mem_filter.mpr ⟨mem_univ d2c, hsSd2⟩)
            (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ d3c, hsSd3⟩))
        have := card_le_card hsub2; rw [card_pair hne32'.symm] at this; exact this
      have hSA := hSA_eq ctx.s (ctx.hFsub ctx.hsF); rw [if_pos ctx.hsF] at hSA; omega
  -- Case 2: Heavy.card = 3 (Light.card = 4, every c ∈ U has 9 <= w c, sum_{Heavy} w = 21 + a_H <= 26!)
  · by_cases hH3 : ctx.Heavy.card = 3
    · have hL4 : ctx.Light.card = 4 := by omega
      obtain ⟨hHsum, haH1⟩ := hH3_f hH3
      have hU_w9 : ∀ c ∈ U, 9 ≤ ctx.w c := fun c hcU => by have := hU_w_lb c hcU; omega
      have haH_le5 : ∑ c ∈ ctx.Heavy, ctx.a c ≤ 5 := by
        rw [← ctx.hsum_a]; exact sum_le_sum_of_subset (subset_univ _)
      have hw0_910 : ctx.w c0 = 9 ∨ ctx.w c0 = 10 := by have := hU_w9 c0 hc0U; omega
      -- Heavy.erase c0 has 2 elements c2, c3 with w c2 + w c3 = 21 + a_H - w c0 <= 17!
      have hHer2 : (ctx.Heavy.erase c0).card = 2 := by rw [card_erase_of_mem hc0H, hH3]
      obtain ⟨c2, hc2e⟩ := card_pos.mp (by omega : 0 < (ctx.Heavy.erase c0).card)
      obtain ⟨c3, hc3e, hne32⟩ := exists_mem_ne (by omega : 1 < (ctx.Heavy.erase c0).card) c2
      have hHer_eq : ctx.Heavy.erase c0 = {c2, c3} :=
        (eq_of_subset_of_card_le (insert_subset hc2e (singleton_subset_iff.mpr hc3e))
          (by rw [card_pair hne32.symm, hHer2])).symm
      have hc2H := mem_of_mem_erase hc2e; have hne20 := (mem_erase.mp hc2e).1
      have hc3H := mem_of_mem_erase hc3e; have hne30 := (mem_erase.mp hc3e).1
      have hw23_sum : ctx.w c0 + ctx.w c2 + ctx.w c3 = 21 + ∑ c ∈ ctx.Heavy, ctx.a c := by
        have hsp := add_sum_erase ctx.Heavy ctx.w hc0H
        rw [hHer_eq, sum_pair hne32.symm] at hsp; omega
      -- WLOG let c_lo be the one of {c2, c3} with smaller w!
      have hex_lo : ∃ cLo cHi : Fin 7, cLo ∈ ctx.Heavy ∧ cHi ∈ ctx.Heavy ∧
          cLo ≠ c0 ∧ cHi ≠ c0 ∧ cLo ≠ cHi ∧ ctx.w cLo ≤ ctx.w cHi ∧
          ctx.w c0 + ctx.w cLo + ctx.w cHi = 21 + ∑ c ∈ ctx.Heavy, ctx.a c ∧
          cLo ∉ U ∧ ctx.w cLo ≤ 8 := by
        by_cases h23 : ctx.w c2 ≤ ctx.w c3
        · have hwlo8 : ctx.w c2 ≤ 8 := by omega
          have hloU : c2 ∉ U := fun hU => by have := hU_w9 c2 hU; omega
          exact ⟨c2, c3, hc2H, hc3H, hne20, hne30, hne32.symm, h23, hw23_sum, hloU, hwlo8⟩
        · have hwlo8 : ctx.w c3 ≤ 8 := by omega
          have hloU : c3 ∉ U := fun hU => by have := hU_w9 c3 hU; omega
          exact ⟨c3, c2, hc3H, hc2H, hne30, hne20, hne32, by omega, by omega, hloU, hwlo8⟩
      obtain ⟨cLo, cHi, hcLoH, hcHiH, hneLo0, hneHi0, hneLoHi, hwLoHi, hw_sum3, hcLoU, hwLo8⟩ := hex_lo
      -- Helper: if score U c0 v = 6 + 4 + [v in F] - w c0 (i.e. Hbonus v c0 + saved U v = 4), then v ∉ A cLo!
      have hnotA_Lo_of_bs4 : ∀ v ∈ ctx.A c0, ctx.Hbonus v c0 + ctx.saved U v = 4 → v ∉ ctx.A cLo := fun v hvA hbs4 hvALo => by
        have h1 : (ctx.Light.filter fun cL => v ∈ ctx.S cL).card ≤ ctx.Hbonus v c0 := by
          have hsub : ctx.Light.filter (fun cL => v ∈ ctx.S cL) ⊆
              univ.filter fun c' : Fin 7 => c' ≠ c0 ∧ v ∈ ctx.S c' ∧
                (ctx.w c' ≤ 4 ∨ ∃ A : ↑ctx.L3, ctx.c3 A = c' ∧ v ∈ A.1 ∧ ctx.w c0 + A.1.card < ctx.w c') := fun cL hcL => by
            obtain ⟨hcLm, hvS⟩ := mem_filter.mp hcL
            exact mem_filter.mpr ⟨mem_univ cL, fun h => by subst h; have := (mem_filter.mp hcLm).2; omega, hvS, Or.inl (mem_filter.mp hcLm).2⟩
          exact (card_le_card hsub).trans (ctx.Hbonus_ge_light_and_heavy v c0)
        have h2 : (ctx.Light.filter fun cL => v ∈ ctx.A cL).card + 1 ≤ ctx.saved U v := by
          have hsub : insert cLo (ctx.Light.filter fun cL => v ∈ ctx.A cL) ⊆
              univ.filter fun c' : Fin 7 => c' ∉ U ∧ v ∈ ctx.A c' := by
            refine insert_subset (mem_filter.mpr ⟨mem_univ cLo, hcLoU, hvALo⟩) fun cL hcL => ?_
            obtain ⟨hcLm, hvAL⟩ := mem_filter.mp hcL
            have hcLU : cL ∉ U := fun hU => by have := (mem_filter.mp (hU_sub_H hU)).2; have := (mem_filter.mp hcLm).2; omega
            exact mem_filter.mpr ⟨mem_univ cL, hcLU, hvAL⟩
          have hnot : cLo ∉ ctx.Light.filter fun cL => v ∈ ctx.A cL := fun h => by
            have := (mem_filter.mp (mem_filter.mp h).1).2; have := (mem_filter.mp hcLoH).2; omega
          have hc := card_le_card hsub; rw [card_insert_of_notMem hnot] at hc; exact hc
        have hcovL : ctx.Light ⊆ (ctx.Light.filter fun cL => v ∈ ctx.S cL) ∪ (ctx.Light.filter fun cL => v ∈ ctx.A cL) :=
          fun cL hcL => by
            rcases hLight_cov c0 hc0U v hvA cL hcL with hS | hA
            · exact mem_union_left _ (mem_filter.mpr ⟨hcL, hS⟩)
            · exact mem_union_right _ (mem_filter.mpr ⟨hcL, hA⟩)
        have h3 := (card_le_card hcovL).trans (card_union_le _ _); omega
      -- Helper: If v ∈ A c0, v ∈ F, and W c0 >= 12 (or W c0 = 11 and w cLo <= 7):
      -- then Hbonus v c0 + saved U v = 4 is IMPOSSIBLE!
      have hno_F_bs4 : ∀ v ∈ ctx.A c0, v ∈ ctx.F → ctx.Hbonus v c0 + ctx.saved U v = 4 →
          ctx.w cLo + 4 ≤ ctx.W c0 → False := fun v hvA hvF hbs4 hgap => by
        have hvnotALo := hnotA_Lo_of_bs4 v hvA hbs4
        -- Check d2 v: since v ∈ A c0 ∩ F, need v >= 1, so d2 v >= 7.
        have hnv1 : 1 ≤ ctx.need v := by
          rw [← ctx.hAdeg v (ctx.hAsub c0 hvA)]; exact card_pos.mpr ⟨c0, mem_filter.mpr ⟨mem_univ c0, hvA⟩⟩
        have hnd := ctx.hneed_def v; rw [if_pos (ctx.hAsub c0 hvA), if_pos hvF] at hnd
        change ctx.need v = ctx.d2 v - 6 at hnd
        have hSA := hSA_eq v (ctx.hAsub c0 hvA); rw [if_pos hvF] at hSA
        -- Light (4) + c0 (1) = 5 colors already cover v!
        have h5le : 5 ≤ ctx.d4 v + ctx.d3 v + ctx.need v := by
          have hsub : insert c0 ctx.Light ⊆ univ.filter fun c : Fin 7 => v ∈ ctx.S c ∨ v ∈ ctx.A c :=
            insert_subset (mem_filter.mpr ⟨mem_univ c0, Or.inr hvA⟩) fun cL hcL =>
              mem_filter.mpr ⟨mem_univ cL, hLight_cov c0 hc0U v hvA cL hcL⟩
          have hc0nL : c0 ∉ ctx.Light := fun h => by have := (mem_filter.mp h).2; omega
          have hc := card_le_card hsub
          rw [card_insert_of_notMem hc0nL, hSA_card v (ctx.hAsub c0 hvA)] at hc; omega
        -- Therefore 2*d4 v + d3 v <= 1 => d2 v >= 10!
        have hdv10 : 10 ≤ ctx.d2 v := by have := ctx.deg12 v; omega
        -- So avail v cLo >= 10 - 8 = 2 >= 1!
        have hvSLo : v ∈ ctx.S cLo := by
          by_contra hnotS
          have hav := ctx.avail_ge_H hnotS
          have hm := ctx.move1 hvA hnotS hvnotALo (by omega)
          have hsubA : ctx.A cLo ⊆ ctx.P.erase v := fun x hx =>
            mem_erase.mpr ⟨fun h => hvnotALo (h ▸ hx), ctx.hAsub cLo hx⟩
          have hcA := card_le_card hsubA; rw [card_erase_of_mem (ctx.hAsub c0 hvA)] at hcA
          dsimp only [W] at hm hgap; omega
        -- Now Light (4) + c0 (1) + cLo (1) = 6 colors cover v, while 2*d4 v + d3 v >= 1 => d4+d3+need <= 5!
        have hsub6 : insert c0 (insert cLo ctx.Light) ⊆ univ.filter fun c : Fin 7 => v ∈ ctx.S c ∨ v ∈ ctx.A c :=
          insert_subset (mem_filter.mpr ⟨mem_univ c0, Or.inr hvA⟩)
            (insert_subset (mem_filter.mpr ⟨mem_univ cLo, Or.inl hvSLo⟩) fun cL hcL =>
              mem_filter.mpr ⟨mem_univ cL, hLight_cov c0 hc0U v hvA cL hcL⟩)
        have hLonL : cLo ∉ ctx.Light := fun h => by have := (mem_filter.mp h).2; have := (mem_filter.mp hcLoH).2; omega
        have hc0n : c0 ∉ insert cLo ctx.Light := fun h => by
          rcases mem_insert.mp h with rfl | hL
          · exact hneLo0 rfl
          · have := (mem_filter.mp hL).2; omega
        have h6le := card_le_card hsub6
        rw [card_insert_of_notMem hc0n, card_insert_of_notMem hLonL, hSA_card v (ctx.hAsub c0 hvA)] at h6le
        have h1S : 1 ≤ ctx.d4 v + ctx.d3 v := by
          rw [← ctx.card_S_mem_eq_dL3 v]; exact card_pos.mpr ⟨cLo, mem_filter.mpr ⟨mem_univ cLo, hvSLo⟩⟩
        omega
      -- Helper: When F = {s} and P = 3, W0 = 3 => a c <= 1 for all c!
      -- Then w cLo, w cHi <= 7, and NO v ∈ P.erase s can be in A c0 with W c0 >= 11!
      have hno_F1_W11 : ctx.P.card = 3 → ctx.F.card = 1 → 11 ≤ ctx.W c0 →
          (∃ v ∈ ctx.A c0, v ≠ ctx.s) → False := fun hP3eq hF1 hW11 ⟨v1, hv1A, hv1ne⟩ => by
        obtain ⟨her_char, hs_char, ha_le1⟩ := hF1_a_le1 hP3eq hF1
        have haH3 : ∑ c ∈ ctx.Heavy, ctx.a c ≤ 3 := by
          calc _ ≤ ∑ _c ∈ ctx.Heavy, 1 := sum_le_sum fun c _ => ha_le1 c
            _ = 3 := by simp [hH3]
        -- Also if w c0 = 9 then a c0 = 0 (since 4*a + 3*b = 9 and a <= 1 => a = 0), so a_H <= 2!
        have hwLoHi_le7 : ctx.w cLo ≤ 7 ∧ ctx.w cHi ≤ 7 := by
          have ha0_eq : ctx.w c0 = 9 → ctx.a c0 = 0 := fun h9 => by have := ctx.hw_ab c0; have := ha_le1 c0; omega
          rcases hw0_910 with h9 | h10
          · have ha0 := ha0_eq h9
            have haH2 : ∑ c ∈ ctx.Heavy, ctx.a c ≤ 2 := by
              have hsp := add_sum_erase ctx.Heavy ctx.a hc0H
              have her : ∑ c ∈ ctx.Heavy.erase c0, ctx.a c ≤ 2 := by
                calc _ ≤ ∑ _c ∈ ctx.Heavy.erase c0, 1 := sum_le_sum fun c _ => ha_le1 c
                  _ = 2 := by simp [hHer2]
              omega
            have hne8_Hi : ctx.w cHi ≠ 8 := by
              have := ctx.hw_ab cHi; have := ha_le1 cHi
              rcases (by omega : ctx.a cHi = 0 ∨ ctx.a cHi = 1) with h | h <;> omega
            have := (mem_filter.mp hcLoH).2; have := (mem_filter.mp hcHiH).2; omega
          · have hne8_Hi : ctx.w cHi ≠ 8 := by
              have := ctx.hw_ab cHi; have := ha_le1 cHi
              rcases (by omega : ctx.a cHi = 0 ∨ ctx.a cHi = 1) with h | h <;> omega
            have := (mem_filter.mp hcLoH).2; have := (mem_filter.mp hcHiH).2; omega
        -- So BOTH cLo, cHi have w <= 7 => W cLo, W cHi <= 7 + 2 = 9 whenever v1 ∉ A c!
        -- Wait: v1 has d4 v1 = 0, d3 v1 = 1, d2 v1 = 10, need v1 = 5, so (d4 + d3) + need = 6!
        have hv1e : v1 ∈ ctx.P.erase ctx.s := mem_erase.mpr ⟨hv1ne, ctx.hAsub c0 hv1A⟩
        obtain ⟨hv1_d4, hv1_d3, hv1_d2, hv1_nd⟩ := her_char v1 hv1e
        -- For BOTH c ∈ {cLo, cHi}: if v1 ∉ S c and v1 ∉ A c, avail v1 c >= 10 - 7 = 3 >= 1 => move1 gives 11 <= W c + 1 <= 7 + 2 + 1 = 10!
        have hv1_cov : ∀ cH ∈ ctx.Heavy, ctx.w cH ≤ 7 → v1 ∈ ctx.S cH ∨ v1 ∈ ctx.A cH := fun cH _ hw7 => by
          by_contra hne; push Not at hne
          have hav := ctx.avail_ge_H hne.1
          have hm := ctx.move1 hv1A hne.1 hne.2 (by omega)
          have hsubA : ctx.A cH ⊆ ctx.P.erase v1 := fun x hx =>
            mem_erase.mpr ⟨fun h => hne.2 (h ▸ hx), ctx.hAsub cH hx⟩
          have hcA := card_le_card hsubA; rw [card_erase_of_mem (ctx.hAsub c0 hv1A)] at hcA
          dsimp only [W] at hm hW11; omega
        have hcovLo := hv1_cov cLo hcLoH hwLoHi_le7.1
        have hcovHi := hv1_cov cHi hcHiH hwLoHi_le7.2
        -- Total colors covering v1: Light (4) + c0 + cLo + cHi = 7, contradicting d4+d3+need = 6!
        have hsub7 : insert c0 (insert cLo (insert cHi ctx.Light)) ⊆
            univ.filter fun c : Fin 7 => v1 ∈ ctx.S c ∨ v1 ∈ ctx.A c :=
          insert_subset (mem_filter.mpr ⟨mem_univ c0, Or.inr hv1A⟩)
            (insert_subset (mem_filter.mpr ⟨mem_univ cLo, hcovLo⟩)
              (insert_subset (mem_filter.mpr ⟨mem_univ cHi, hcovHi⟩) fun cL hcL =>
                mem_filter.mpr ⟨mem_univ cL, hLight_cov c0 hc0U v1 hv1A cL hcL⟩))
        have hHinL : cHi ∉ ctx.Light := fun h => by have := (mem_filter.mp h).2; have := (mem_filter.mp hcHiH).2; omega
        have hLon : cLo ∉ insert cHi ctx.Light := fun h => by
          rcases mem_insert.mp h with rfl | hL
          · exact hneLoHi rfl
          · have := (mem_filter.mp hL).2; have := (mem_filter.mp hcLoH).2; omega
        have hc0n : c0 ∉ insert cLo (insert cHi ctx.Light) := fun h => by
          rcases mem_insert.mp h with rfl | h2
          · exact hneLo0 rfl
          · rcases mem_insert.mp h2 with rfl | hL
            · exact hneHi0 rfl
            · have := (mem_filter.mp hL).2; omega
        have h7le := card_le_card hsub7
        rw [card_insert_of_notMem hc0n, card_insert_of_notMem hLon, card_insert_of_notMem hHinL,
            hSA_card v1 (ctx.hAsub c0 hv1A)] at h7le; omega
      rcases hw0_910 with hw0_9 | hw0_10
      · -- Subcase 2a: w c0 = 9! score U c0 v >= 1 + [v ∈ F].
        have hsc1 : ∀ v ∈ ctx.A c0, 1 + (if v ∈ ctx.F then 1 else 0) ≤ ctx.score U c0 v := fun v hvA => by
          have := hU_score_lb c0 hc0U v hvA; omega
        have hA0_ge2 : 2 ≤ (ctx.A c0).card := by
          by_contra hlt; exact hHall_11 c0 hc0U (by omega) fun v hv => by have := hsc1 v hv; omega
        have hW0_11 : 11 ≤ ctx.W c0 := by dsimp only [W]; omega
        by_cases hA0_2 : (ctx.A c0).card = 2
        · -- |A c0| = 2: Hall fails only if A c0 ∩ F = empty => P = 3, F = {s}, W0 = 3!
          have hP3eq : ctx.P.card = 3 := by
            by_contra hlt
            have hEq : ctx.A c0 = ctx.P := eq_of_subset_of_card_le (ctx.hAsub c0) (by omega)
            exact hHall_12 c0 hc0U hA0_2 (fun v hv => by have := hsc1 v hv; omega)
              ⟨ctx.s, hEq.symm ▸ ctx.hFsub ctx.hsF, by have h := hsc1 ctx.s (hEq.symm ▸ ctx.hFsub ctx.hsF); rw [if_pos ctx.hsF] at h; omega⟩
          by_cases hAF : (ctx.A c0 ∩ ctx.F).Nonempty
          · obtain ⟨f0, hf0⟩ := hAF
            exact hHall_12 c0 hc0U hA0_2 (fun v hv => by have := hsc1 v hv; omega)
              ⟨f0, (mem_inter.mp hf0).1, by have h := hsc1 f0 (mem_inter.mp hf0).1; rw [if_pos (mem_inter.mp hf0).2] at h; omega⟩
          · rw [not_nonempty_iff_eq_empty] at hAF
            have hd : Disjoint (ctx.A c0) ctx.F := disjoint_iff_inter_eq_empty.mpr hAF
            have hF1 : ctx.F.card = 1 := by
              have h1 := card_le_card (union_subset (ctx.hAsub c0) ctx.hFsub)
              rw [card_union_of_disjoint hd] at h1
              have hpos : 1 ≤ ctx.F.card := card_pos.mpr ⟨ctx.s, ctx.hsF⟩; omega
            obtain ⟨v1, hv1A⟩ := card_pos.mp (by omega : 0 < (ctx.A c0).card)
            exact hno_F1_W11 hP3eq hF1 hW0_11 ⟨v1, hv1A, fun h => disjoint_left.mp hd hv1A (h ▸ ctx.hsF)⟩
        · -- |A c0| = 3 => A c0 = P, W c0 = 12!
          have hA0_3 : (ctx.A c0).card = 3 := by omega
          have hP3eq : ctx.P.card = 3 := by omega
          have hA0_eqP : ctx.A c0 = ctx.P := eq_of_subset_of_card_le (ctx.hAsub c0) (by omega)
          have hW0_12 : ctx.W c0 = 12 := by dsimp only [W]; omega
          by_cases hF1 : ctx.F.card = 1
          · obtain ⟨v1, hv1⟩ := card_pos.mp (by rw [card_erase_of_mem (ctx.hFsub ctx.hsF), hP3eq]; omega : 0 < (ctx.P.erase ctx.s).card)
            exact hno_F1_W11 hP3eq hF1 (by omega) ⟨v1, hA0_eqP.symm ▸ mem_of_mem_erase hv1, (mem_erase.mp hv1).1⟩
          · have hF2 : 2 ≤ ctx.F.card := by have : 1 ≤ ctx.F.card := card_pos.mpr ⟨ctx.s, ctx.hsF⟩; omega
            -- Hall fails on A c0 = P only if score U c0 s = 2 => Hbonus + saved = 4 => hno_F_bs4!
            have hsA0 : ctx.s ∈ ctx.A c0 := hA0_eqP.symm ▸ ctx.hFsub ctx.hsF
            have hs_sc2 : ctx.score U c0 ctx.s = 2 := by
              have hge2 : 2 ≤ ctx.score U c0 ctx.s := by have := hsc1 ctx.s hsA0; rw [if_pos ctx.hsF] at this; omega
              by_contra hne
              exact hno c0 hc0U (Or.inl fun b => by
                by_cases hbr : 3 ≤ b
                · exact (card_le_card (filter_subset _ _)).trans (by omega)
                · by_cases hb0 : b = 0
                  · have h0 : ((ctx.A c0).filter fun v => ctx.score U c0 v ≤ b).card = 0 := by
                      rw [card_eq_zero, eq_empty_iff_forall_notMem]
                      intro v hv; have := hsc1 v (mem_filter.mp hv).1; have := (mem_filter.mp hv).2; omega
                    omega
                  · by_cases hb1 : b = 1
                    · have hsub : (ctx.A c0).filter (fun v => ctx.score U c0 v ≤ b) ⊆ ctx.P \ ctx.F := fun v hv => by
                        refine mem_sdiff.mpr ⟨ctx.hAsub c0 (mem_filter.mp hv).1, fun hvF => ?_⟩
                        have h := hsc1 v (mem_filter.mp hv).1; rw [if_pos hvF] at h
                        have := (mem_filter.mp hv).2; omega
                      have hc := card_le_card hsub; rw [card_sdiff_of_subset ctx.hFsub] at hc; omega
                    · have hb2 : b = 2 := by omega
                      have hsub : (ctx.A c0).filter (fun v => ctx.score U c0 v ≤ b) ⊆ (ctx.A c0).erase ctx.s := fun v hv => by
                        refine mem_erase.mpr ⟨fun h => ?_, (mem_filter.mp hv).1⟩
                        subst h; have := (mem_filter.mp hv).2; omega
                      have hc := card_le_card hsub; rw [card_erase_of_mem hsA0] at hc; omega)
            have hbs4 : ctx.Hbonus ctx.s c0 + ctx.saved U ctx.s = 4 := by
              have h1 := ctx.master_score hc0U hsA0; rw [if_pos ctx.hsF] at h1
              have h2 := hU_bonus_geL c0 hc0U ctx.s hsA0; omega
            exact hno_F_bs4 ctx.s hsA0 ctx.hsF hbs4 (by omega)
      · -- Subcase 2b: w c0 = 10! First prove score U c0 v >= 1 for EVERY v ∈ A c0!
        have hsc1 : ∀ v ∈ ctx.A c0, 1 ≤ ctx.score U c0 v := fun v hvA => by
          by_contra hlt
          have hsc0 : ctx.score U c0 v = 0 := by omega
          have hvnF : v ∉ ctx.F := fun hvF => by
            have := hU_score_lb c0 hc0U v hvA; rw [if_pos hvF] at this; omega
          have hbs4 : ctx.Hbonus v c0 + ctx.saved U v = 4 := by
            have h1 := ctx.master_score hc0U hvA; rw [if_neg hvnF] at h1
            have h2 := hU_bonus_geL c0 hc0U v hvA; omega
          -- Since score = avail - pastA = 0 and avail >= 1, pastA >= 1 => cHi ∈ U => w cHi >= 9 => w cLo <= 7!
          have hpast1 : 1 ≤ ctx.pastA U c0 v := by
            have hav1 := (ctx.hAval c0 v hvA).2; change 1 ≤ ctx.avail v c0 at hav1
            have hloss := ctx.loss_eq_pastA U c0 v
            dsimp only [score] at hsc0; rw [hloss] at hsc0; omega
          obtain ⟨c1, hc1⟩ := card_pos.mp hpast1
          have hc1U := (mem_filter.mp hc1).1; have hne10 := (mem_filter.mp hc1).2.1
          have hc1_eq : c1 = cHi := by
            have hc1e : c1 ∈ ctx.Heavy.erase c0 := mem_erase.mpr ⟨hne10, hU_sub_H hc1U⟩
            have hmem : c1 = cLo ∨ c1 = cHi := by
              have h1 : ({cLo, cHi} : Finset (Fin 7)) = ctx.Heavy.erase c0 :=
                eq_of_subset_of_card_le (insert_subset (mem_erase.mpr ⟨hneLo0, hcLoH⟩)
                  (singleton_subset_iff.mpr (mem_erase.mpr ⟨hneHi0, hcHiH⟩)))
                  (by rw [card_pair hneLoHi, hHer2])
              rw [← h1] at hc1e; exact mem_insert.mp hc1e |> Or.imp id mem_singleton.mp
            rcases hmem with rfl | rfl
            · exact absurd hc1U hcLoU
            · rfl
          have hwHi9 : 9 ≤ ctx.w cHi := hU_w9 cHi (hc1_eq ▸ hc1U)
          have hwLo7 : ctx.w cLo ≤ 7 := by omega
          have hvnotALo := hnotA_Lo_of_bs4 v hvA hbs4
          have hvA_Hi : v ∈ ctx.A cHi := hc1_eq ▸ (mem_filter.mp hc1).2.2
          -- Light (4) + c0 (1) + cHi (1) = 6 colors already cover v!
          have h6le : 6 ≤ ctx.d4 v + ctx.d3 v + ctx.need v := by
            have hsub : insert c0 (insert cHi ctx.Light) ⊆ univ.filter fun c : Fin 7 => v ∈ ctx.S c ∨ v ∈ ctx.A c :=
              insert_subset (mem_filter.mpr ⟨mem_univ c0, Or.inr hvA⟩)
                (insert_subset (mem_filter.mpr ⟨mem_univ cHi, Or.inr hvA_Hi⟩) fun cL hcL =>
                  mem_filter.mpr ⟨mem_univ cL, hLight_cov c0 hc0U v hvA cL hcL⟩)
            have hHinL : cHi ∉ ctx.Light := fun h => by have := (mem_filter.mp h).2; have := (mem_filter.mp hcHiH).2; omega
            have hc0n : c0 ∉ insert cHi ctx.Light := fun h => by
              rcases mem_insert.mp h with rfl | hL
              · exact hneHi0 rfl
              · have := (mem_filter.mp hL).2; omega
            have hc := card_le_card hsub
            rw [card_insert_of_notMem hc0n, card_insert_of_notMem hHinL, hSA_card v (ctx.hAsub c0 hvA)] at hc; omega
          have hSA := hSA_eq v (ctx.hAsub c0 hvA); rw [if_neg hvnF] at hSA
          have hdv10 : 10 ≤ ctx.d2 v := by have := ctx.deg12 v; omega
          -- Since W c0 >= 11, w cLo <= 7, v ∉ A cLo => W cLo <= 9, avail v cLo >= 10 - 7 = 3 >= 1 => v ∈ S cLo!
          have hvSLo : v ∈ ctx.S cLo := by
            by_contra hnotS
            have hav := ctx.avail_ge_H hnotS
            have hm := ctx.move1 hvA hnotS hvnotALo (by omega)
            have hsubA : ctx.A cLo ⊆ ctx.P.erase v := fun x hx =>
              mem_erase.mpr ⟨fun h => hvnotALo (h ▸ hx), ctx.hAsub cLo hx⟩
            have hcA := card_le_card hsubA; rw [card_erase_of_mem (ctx.hAsub c0 hvA)] at hcA
            dsimp only [W] at hm; omega
          -- Now ALL 7 colors cover v, so d4+d3+need = 7, while v ∈ S cLo => 2*d4+d3 >= 1 => d4+d3+need <= 6!
          have hsub7 : insert c0 (insert cLo (insert cHi ctx.Light)) ⊆
              univ.filter fun c : Fin 7 => v ∈ ctx.S c ∨ v ∈ ctx.A c :=
            insert_subset (mem_filter.mpr ⟨mem_univ c0, Or.inr hvA⟩)
              (insert_subset (mem_filter.mpr ⟨mem_univ cLo, Or.inl hvSLo⟩)
                (insert_subset (mem_filter.mpr ⟨mem_univ cHi, Or.inr hvA_Hi⟩) fun cL hcL =>
                  mem_filter.mpr ⟨mem_univ cL, hLight_cov c0 hc0U v hvA cL hcL⟩))
          have hHinL : cHi ∉ ctx.Light := fun h => by have := (mem_filter.mp h).2; have := (mem_filter.mp hcHiH).2; omega
          have hLon : cLo ∉ insert cHi ctx.Light := fun h => by
            rcases mem_insert.mp h with rfl | hL
            · exact hneLoHi rfl
            · have := (mem_filter.mp hL).2; have := (mem_filter.mp hcLoH).2; omega
          have hc0n : c0 ∉ insert cLo (insert cHi ctx.Light) := fun h => by
            rcases mem_insert.mp h with rfl | h2
            · exact hneLo0 rfl
            · rcases mem_insert.mp h2 with rfl | hL
              · exact hneHi0 rfl
              · have := (mem_filter.mp hL).2; omega
          have h7le := card_le_card hsub7
          rw [card_insert_of_notMem hc0n, card_insert_of_notMem hLon, card_insert_of_notMem hHinL,
              hSA_card v (ctx.hAsub c0 hvA)] at h7le
          have h1S : 1 ≤ ctx.d4 v + ctx.d3 v := by
            rw [← ctx.card_S_mem_eq_dL3 v]; exact card_pos.mpr ⟨cLo, mem_filter.mpr ⟨mem_univ cLo, hvSLo⟩⟩
          omega
        -- Now score U c0 v >= 1 for ALL v ∈ A c0, so |A c0| >= 2, W c0 >= 12!
        have hA0_ge2 : 2 ≤ (ctx.A c0).card := by
          by_contra hlt; exact hHall_11 c0 hc0U (by omega) hsc1
        have hW0_12 : 12 ≤ ctx.W c0 := by dsimp only [W]; omega
        by_cases hA0_2 : (ctx.A c0).card = 2
        · -- |A c0| = 2: if any f ∈ A c0 ∩ F, score f >= 2 (else bs = 4 => hno_F_bs4!), so Hall holds!
          by_cases hAF : (ctx.A c0 ∩ ctx.F).Nonempty
          · obtain ⟨f0, hf0⟩ := hAF
            have hf0A := (mem_inter.mp hf0).1; have hf0F := (mem_inter.mp hf0).2
            have hf0_2 : 2 ≤ ctx.score U c0 f0 := by
              by_contra hlt
              have hsc1eq : ctx.score U c0 f0 = 1 := by have := hsc1 f0 hf0A; omega
              have hbs4 : ctx.Hbonus f0 c0 + ctx.saved U f0 = 4 := by
                have h1 := ctx.master_score hc0U hf0A; rw [if_pos hf0F] at h1
                have h2 := hU_bonus_geL c0 hc0U f0 hf0A; omega
              exact hno_F_bs4 f0 hf0A hf0F hbs4 (by omega)
            exact hHall_12 c0 hc0U hA0_2 hsc1 ⟨f0, hf0A, hf0_2⟩
          · -- A c0 ∩ F = empty => P = 3, F = {s} => hno_F1_W11!
            rw [not_nonempty_iff_eq_empty] at hAF
            have hd : Disjoint (ctx.A c0) ctx.F := disjoint_iff_inter_eq_empty.mpr hAF
            have hP3eq : ctx.P.card = 3 := by
              have h1 := card_le_card (union_subset (ctx.hAsub c0) ctx.hFsub)
              rw [card_union_of_disjoint hd] at h1
              have hpos : 1 ≤ ctx.F.card := card_pos.mpr ⟨ctx.s, ctx.hsF⟩; omega
            have hF1 : ctx.F.card = 1 := by
              have h1 := card_le_card (union_subset (ctx.hAsub c0) ctx.hFsub)
              rw [card_union_of_disjoint hd] at h1
              have hpos : 1 ≤ ctx.F.card := card_pos.mpr ⟨ctx.s, ctx.hsF⟩; omega
            obtain ⟨v1, hv1A⟩ := card_pos.mp (by omega : 0 < (ctx.A c0).card)
            exact hno_F1_W11 hP3eq hF1 (by omega) ⟨v1, hv1A, fun h => disjoint_left.mp hd hv1A (h ▸ ctx.hsF)⟩
        · -- |A c0| = 3, P = 3, A c0 = P, W c0 = 13!
          -- For EVERY v ∈ P.erase s: if v ∈ F OR d2 v <= 9, then d4+d3+need <= 5, saturated by Light (4) + c0 (1)
          -- => v ∉ S cLo, v ∉ A cLo, and avail v cLo >= 1 => move1 gives 13 <= W cLo + 1 <= 8 + 2 + 1 = 11!
          have hA0_3 : (ctx.A c0).card = 3 := by omega
          have hP3eq : ctx.P.card = 3 := by omega
          have hA0_eqP : ctx.A c0 = ctx.P := eq_of_subset_of_card_le (ctx.hAsub c0) (by omega)
          have hW0_13 : ctx.W c0 = 13 := by dsimp only [W]; omega
          have hWLo_le11 : ctx.W cLo ≤ 11 := by
            have := card_le_card (ctx.hAsub cLo); dsimp only [W]; omega
          have her_notF : ∀ v ∈ ctx.P.erase ctx.s, v ∉ ctx.F := fun v hv hvF => by
            have hvP := mem_of_mem_erase hv; have hvne := (mem_erase.mp hv).1
            have hvA0 : v ∈ ctx.A c0 := hA0_eqP.symm ▸ hvP
            have hSA := hSA_eq v hvP; rw [if_pos hvF] at hSA
            have hdne12 : ctx.d2 v ≠ 12 := fun h => hvne (ctx.eq_s_of_d2_12 hvP h)
            have hq1 : 1 ≤ 2 * ctx.d4 v + ctx.d3 v := by have := ctx.deg12 v; omega
            -- Light (4) + c0 (1) = 5 colors cover v, while d4+d3+need <= 5 => equality => v ∉ S cLo, v ∉ A cLo!
            have hsub5 : insert c0 ctx.Light ⊆ univ.filter fun c : Fin 7 => v ∈ ctx.S c ∨ v ∈ ctx.A c :=
              insert_subset (mem_filter.mpr ⟨mem_univ c0, Or.inr hvA0⟩) fun cL hcL =>
                mem_filter.mpr ⟨mem_univ cL, hLight_cov c0 hc0U v hvA0 cL hcL⟩
            have hc0nL : c0 ∉ ctx.Light := fun h => by have := (mem_filter.mp h).2; omega
            have h5eq : (univ.filter fun c : Fin 7 => v ∈ ctx.S c ∨ v ∈ ctx.A c) = insert c0 ctx.Light :=
              (eq_of_subset_of_card_le hsub5 (by rw [card_insert_of_notMem hc0nL, hSA_card v hvP]; omega)).symm
            have hLo_nin : cLo ∉ insert c0 ctx.Light := fun h => by
              rcases mem_insert.mp h with rfl | hL
              · exact hneLo0 rfl
              · have := (mem_filter.mp hL).2; have := (mem_filter.mp hcLoH).2; omega
            have hv_nSLo : v ∉ ctx.S cLo := fun hS =>
              hLo_nin (h5eq ▸ mem_filter.mpr ⟨mem_univ cLo, Or.inl hS⟩)
            have hv_nALo : v ∉ ctx.A cLo := fun hA =>
              hLo_nin (h5eq ▸ mem_filter.mpr ⟨mem_univ cLo, Or.inr hA⟩)
            have h5card := card_le_card hsub5
            rw [card_insert_of_notMem hc0nL, hSA_card v hvP] at h5card
            have hdv10 : 10 ≤ ctx.d2 v := by have := ctx.deg12 v; omega
            have hav := ctx.avail_ge_H hv_nSLo
            have hm := ctx.move1 hvA0 hv_nSLo hv_nALo (by omega); omega
          have hF1 : ctx.F.card = 1 := by
            have hsub : ctx.F ⊆ {ctx.s} := fun v hvF => by
              by_contra hne
              exact her_notF v (mem_erase.mpr ⟨notMem_singleton.mp hne, ctx.hFsub hvF⟩) hvF
            have := card_le_card hsub; rw [card_singleton] at this
            have hpos : 1 ≤ ctx.F.card := card_pos.mpr ⟨ctx.s, ctx.hsF⟩; omega
          obtain ⟨v1, hv1⟩ := card_pos.mp (by rw [card_erase_of_mem (ctx.hFsub ctx.hsF), hP3eq]; omega : 0 < (ctx.P.erase ctx.s).card)
          exact hno_F1_W11 hP3eq hF1 (by omega) ⟨v1, hA0_eqP.symm ▸ mem_of_mem_erase hv1, (mem_erase.mp hv1).1⟩
    -- Case 3: Heavy.card = 2 (Light.card = 5, every c ∈ U has w c >= 10 => w c0 = 10, score >= 1 + [v in F]!)
    · have hH2 : ctx.Heavy.card = 2 := by omega
      have hL5 : ctx.Light.card = 5 := by omega
      have hH18 := hH2_18 hH2
      have hw0_10 : ctx.w c0 = 10 := by have := hU_w_lb c0 hc0U; omega
      have hsc1 : ∀ v ∈ ctx.A c0, 1 + (if v ∈ ctx.F then 1 else 0) ≤ ctx.score U c0 v := fun v hvA => by
        have := hU_score_lb c0 hc0U v hvA; omega
      have hA0_ge2 : 2 ≤ (ctx.A c0).card := by
        by_contra hlt; exact hHall_11 c0 hc0U (by omega) fun v hv => by have := hsc1 v hv; omega
      -- Get the OTHER heavy color c1:
      have hHer1 : (ctx.Heavy.erase c0).card = 1 := by rw [card_erase_of_mem hc0H, hH2]
      obtain ⟨c1, hc1eq⟩ := card_eq_one.mp hHer1
      have hc1e : c1 ∈ ctx.Heavy.erase c0 := hc1eq ▸ mem_singleton_self c1
      have hc1H := mem_of_mem_erase hc1e; have hne10 := (mem_erase.mp hc1e).1
      have hw1_ge8 : 8 ≤ ctx.w c1 := by
        have hsp := add_sum_erase ctx.Heavy ctx.w hc0H
        rw [hc1eq, sum_singleton] at hsp; omega
      -- Every v ∈ A c0 ∩ F satisfies d4 v + d3 v + need v >= 6 (Light 5 + c0 1 = 6),
      -- so 2*d4 v + d3 v = 0 => d2 v = 12 => v = s!
      have hAF_sub_s : ∀ v ∈ ctx.A c0, v ∈ ctx.F → v = ctx.s := fun v hvA hvF => by
        have hsub6 : insert c0 ctx.Light ⊆ univ.filter fun c : Fin 7 => v ∈ ctx.S c ∨ v ∈ ctx.A c :=
          insert_subset (mem_filter.mpr ⟨mem_univ c0, Or.inr hvA⟩) fun cL hcL =>
            mem_filter.mpr ⟨mem_univ cL, hLight_cov c0 hc0U v hvA cL hcL⟩
        have hc0nL : c0 ∉ ctx.Light := fun h => by have := (mem_filter.mp h).2; omega
        have h6le := card_le_card hsub6
        rw [card_insert_of_notMem hc0nL, hSA_card v (ctx.hAsub c0 hvA)] at h6le
        have hSA := hSA_eq v (ctx.hAsub c0 hvA); rw [if_pos hvF] at hSA
        have h12 := ctx.deg12 v
        exact ctx.eq_s_of_d2_12 (ctx.hAsub c0 hvA) (by omega)
      -- Therefore P = 3 and F = {s} in BOTH |A c0| = 2 and |A c0| = 3!
      have hP3_F1 : ctx.P.card = 3 ∧ ctx.F.card = 1 := by
        by_cases hA0_2 : (ctx.A c0).card = 2
        · by_cases hAF : (ctx.A c0 ∩ ctx.F).Nonempty
          · obtain ⟨f0, hf0⟩ := hAF
            exact absurd (hHall_12 c0 hc0U hA0_2 (fun v hv => by have := hsc1 v hv; omega)
              ⟨f0, (mem_inter.mp hf0).1, by have h := hsc1 f0 (mem_inter.mp hf0).1; rw [if_pos (mem_inter.mp hf0).2] at h; omega⟩) id
          · rw [not_nonempty_iff_eq_empty] at hAF
            have hd : Disjoint (ctx.A c0) ctx.F := disjoint_iff_inter_eq_empty.mpr hAF
            have h1 := card_le_card (union_subset (ctx.hAsub c0) ctx.hFsub)
            rw [card_union_of_disjoint hd] at h1
            have hpos : 1 ≤ ctx.F.card := card_pos.mpr ⟨ctx.s, ctx.hsF⟩
            exact ⟨by omega, by omega⟩
        · have hA0_3 : (ctx.A c0).card = 3 := by omega
          have hP3eq : ctx.P.card = 3 := by omega
          have hA0_eqP : ctx.A c0 = ctx.P := eq_of_subset_of_card_le (ctx.hAsub c0) (by omega)
          have hsub : ctx.F ⊆ {ctx.s} := fun f hf =>
            mem_singleton.mpr (hAF_sub_s f (hA0_eqP.symm ▸ ctx.hFsub hf) hf)
          have hc := card_le_card hsub; rw [card_singleton] at hc
          have hpos : 1 ≤ ctx.F.card := card_pos.mpr ⟨ctx.s, ctx.hsF⟩
          exact ⟨hP3eq, by omega⟩
      obtain ⟨hP3eq, hF1⟩ := hP3_F1
      obtain ⟨her_char, hs_char, ha_le1⟩ := hF1_a_le1 hP3eq hF1
      have hFeq : ctx.F = {ctx.s} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr ctx.hsF) (by rw [card_singleton]; omega)).symm
      -- Now a c0 = 1, b c0 = 2, and a c1 <= 1 => w c1 ∈ {9, 10}!
      have ha0_1 : ctx.a c0 = 1 ∧ ctx.b c0 = 2 := by
        have := ctx.hw_ab c0; have := ha_le1 c0; omega
      have hw1_910 : ctx.w c1 = 9 ∨ ctx.w c1 = 10 := by
        have h1 := ctx.hw_ab c1; have h2 := ha_le1 c1
        have h3 : ctx.w c1 ≤ 10 := by
          -- sum_{Light} w >= 15 => w c0 + w c1 <= 23; and a c1 <= 1, b c1 <= 6 => 4*a+3*b <= 10?
          -- Wait: could b c1 = 3, a c1 = 1 => w c1 = 13? Check sum_b = 6!
          -- Wait: sum_a = 5 and a c <= 1 for ALL 7 colors => at least 3 Light colors have a = 1 (w = 4),
          -- so sum_{Light} w = 15 + sum_{Light} a = 15 + (5 - a c0 - a c1) = 19 - a c1 => w c1 = 38 - 10 - (19 - a c1) = 9 + a c1!
          have hu : ctx.Light ∪ ctx.Heavy = univ := by
            ext c; simp only [Light, Heavy, mem_union, mem_filter, mem_univ, true_and, iff_true]; exact ctx.hw_split c
          have hd : Disjoint ctx.Light ctx.Heavy := disjoint_left.mpr fun c h1 h2 => by
            have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
          have hLab : ∑ c ∈ ctx.Light, (ctx.a c + ctx.b c) = 5 := by
            calc _ = ∑ _c ∈ ctx.Light, 1 := sum_congr rfl fun c hc => by
                  have := ctx.hlight_sing c (mem_filter.mp hc).2; have := ctx.hcnt_ab c; omega
              _ = 5 := by simp [hL5]
          have hwL : ∑ c ∈ ctx.Light, ctx.w c = 3 * ∑ c ∈ ctx.Light, (ctx.a c + ctx.b c) + ∑ c ∈ ctx.Light, ctx.a c := by
            rw [mul_sum, ← sum_add_distrib]
            exact sum_congr rfl fun c _ => by have := ctx.hw_ab c; omega
          have ha_sp : ∑ c ∈ ctx.Light, ctx.a c + ∑ c ∈ ctx.Heavy, ctx.a c = 5 := by
            rw [← sum_union hd, hu]; exact ctx.hsum_a
          have hw_sp : ∑ c ∈ ctx.Light, ctx.w c + ∑ c ∈ ctx.Heavy, ctx.w c = 38 := by
            rw [← sum_union hd, hu]; exact ctx.sum_w_eq_38
          have haH_eq : ∑ c ∈ ctx.Heavy, ctx.a c = ctx.a c0 + ctx.a c1 := by
            have hsp := add_sum_erase ctx.Heavy ctx.a hc0H; rw [hc1eq, sum_singleton] at hsp; omega
          have hwH_eq : ∑ c ∈ ctx.Heavy, ctx.w c = ctx.w c0 + ctx.w c1 := by
            have hsp := add_sum_erase ctx.Heavy ctx.w hc0H; rw [hc1eq, sum_singleton] at hsp; omega
          omega
        omega
      -- Every v ∈ P.erase s is in A c0! (Because if |A c0| = 2, A c0 ∩ F = empty => A c0 = P.erase s; if |A c0| = 3, A c0 = P!)
      have her_sub_A0 : ctx.P.erase ctx.s ⊆ ctx.A c0 := by
        by_cases hA0_2 : (ctx.A c0).card = 2
        · have hsnotA0 : ctx.s ∉ ctx.A c0 := fun hsA =>
            hHall_12 c0 hc0U hA0_2 (fun v hv => by have := hsc1 v hv; omega)
              ⟨ctx.s, hsA, by have h := hsc1 ctx.s hsA; rw [if_pos ctx.hsF] at h; omega⟩
          have hsub : ctx.A c0 ⊆ ctx.P.erase ctx.s := fun v hv =>
            mem_erase.mpr ⟨fun h => hsnotA0 (h ▸ hv), ctx.hAsub c0 hv⟩
          exact (eq_of_subset_of_card_le hsub (by rw [card_erase_of_mem (ctx.hFsub ctx.hsF), hP3eq, hA0_2])).symm.subset
        · have hA0_3 : (ctx.A c0).card = 3 := by omega
          have hEq : ctx.A c0 = ctx.P := eq_of_subset_of_card_le (ctx.hAsub c0) (by omega)
          rw [hEq]; exact erase_subset _ _
      -- For EVERY v ∈ P.erase s: d4=0, d3=1, need=5 => d4+d3+need = 6 = Light (5) + c0 (1) => v ∉ S c1 AND v ∉ A c1!
      have her_not_c1 : ∀ v ∈ ctx.P.erase ctx.s, v ∉ ctx.S c1 ∧ v ∉ ctx.A c1 ∧ 1 ≤ ctx.Hbonus v c1 := fun v hv => by
        obtain ⟨hv_d4, hv_d3, hv_d2, hv_nd⟩ := her_char v hv
        have hvA0 : v ∈ ctx.A c0 := her_sub_A0 hv
        have hsub6 : insert c0 ctx.Light ⊆ univ.filter fun c : Fin 7 => v ∈ ctx.S c ∨ v ∈ ctx.A c :=
          insert_subset (mem_filter.mpr ⟨mem_univ c0, Or.inr hvA0⟩) fun cL hcL =>
            mem_filter.mpr ⟨mem_univ cL, hLight_cov c0 hc0U v hvA0 cL hcL⟩
        have hc0nL : c0 ∉ ctx.Light := fun h => by have := (mem_filter.mp h).2; omega
        have h6eq : (univ.filter fun c : Fin 7 => v ∈ ctx.S c ∨ v ∈ ctx.A c) = insert c0 ctx.Light :=
          (eq_of_subset_of_card_le hsub6 (by rw [card_insert_of_notMem hc0nL, hSA_card v (mem_of_mem_erase hv)]; omega)).symm
        have hc1_nin : c1 ∉ insert c0 ctx.Light := fun h => by
          rcases mem_insert.mp h with rfl | hL
          · exact hne10 rfl
          · have := (mem_filter.mp hL).2; have := (mem_filter.mp hc1H).2; omega
        have hnS1 : v ∉ ctx.S c1 := fun hS => hc1_nin (h6eq ▸ mem_filter.mpr ⟨mem_univ c1, Or.inl hS⟩)
        have hnA1 : v ∉ ctx.A c1 := fun hA => hc1_nin (h6eq ▸ mem_filter.mpr ⟨mem_univ c1, Or.inr hA⟩)
        -- Since d3 v = 1 and v ∉ S c0, v ∉ S c1, v ∈ S cL for some Light cL => Hbonus v c1 >= 1!
        obtain ⟨cL, hcLS⟩ := card_pos.mp (by rw [ctx.card_S_mem_eq_dL3 v]; omega : 0 < (univ.filter fun c : Fin 7 => v ∈ ctx.S c).card)
        have hvScL := (mem_filter.mp hcLS).2
        have hcLL : ctx.w cL ≤ 4 := by
          have hcLm : cL ∈ insert c0 ctx.Light := h6eq ▸ mem_filter.mpr ⟨mem_univ cL, Or.inl hvScL⟩
          rcases mem_insert.mp hcLm with hEq | hL
          · exact absurd (hEq ▸ hvScL) (ctx.hAval c0 v hvA0).1
          · exact (mem_filter.mp hL).2
        have hHb1 : 1 ≤ ctx.Hbonus v c1 := by
          have h1 : 1 ≤ (univ.filter fun c' : Fin 7 => c' ≠ c1 ∧ v ∈ ctx.S c' ∧
              (ctx.w c' ≤ 4 ∨ ∃ A : ↑ctx.L3, ctx.c3 A = c' ∧ v ∈ A.1 ∧ ctx.w c1 + A.1.card < ctx.w c')).card :=
            card_pos.mpr ⟨cL, mem_filter.mpr ⟨mem_univ cL, fun h => by subst h; omega, hvScL, Or.inl hcLL⟩⟩
          exact h1.trans (ctx.Hbonus_ge_light_and_heavy v c1)
        exact ⟨hnS1, hnA1, hHb1⟩
      -- Hence A c1 ⊆ {s} (|A c1| <= 1)!
      have hA1_sub_s : ctx.A c1 ⊆ {ctx.s} := fun v hvA1 => by
        by_contra hne
        exact (her_not_c1 v (mem_erase.mpr ⟨notMem_singleton.mp hne, ctx.hAsub c1 hvA1⟩)).2.1 hvA1
      have hA1_le1 : (ctx.A c1).card ≤ 1 := (card_le_card hA1_sub_s).trans (by rw [card_singleton])
      -- Pick v1 ∈ P.erase s; avail v1 c1 >= 10 + 1 - 10 = 1 => move1(c0 -> c1) gives W c0 <= W c1 + 1 <= 12!
      obtain ⟨v1, hv1⟩ := card_pos.mp (by rw [card_erase_of_mem (ctx.hFsub ctx.hsF), hP3eq]; omega : 0 < (ctx.P.erase ctx.s).card)
      obtain ⟨hv1_nS1, hv1_nA1, hv1_Hb1⟩ := her_not_c1 v1 hv1
      have hav1 : 1 ≤ ctx.avail v1 c1 := by
        have := ctx.avail_ge_H hv1_nS1; have := (her_char v1 hv1).2.2.1; omega
      have hm01 := ctx.move1 (her_sub_A0 hv1) hv1_nS1 hv1_nA1 hav1
      -- Since W c0 >= 12 and W c1 <= w c1 + 1 <= 11: MUST have W c0 = 12 (|A c0| = 2), w c1 = 10, W c1 = 11 (A c1 = {s})!
      have hw1_10 : ctx.w c1 = 10 := by dsimp only [W] at hm01; omega
      have hA1_1 : (ctx.A c1).card = 1 := by dsimp only [W] at hm01; omega
      have hW1_11 : ctx.W c1 = 11 := by dsimp only [W]; omega
      have hsA1 : ctx.s ∈ ctx.A c1 := by
        have hEq : ctx.A c1 = {ctx.s} := eq_of_subset_of_card_le hA1_sub_s (by rw [card_singleton]; omega)
        rw [hEq]; exact mem_singleton_self ctx.s
      have hs_nS1 : ctx.s ∉ ctx.S c1 := (ctx.hAval c1 ctx.s hsA1).1
      -- Also s ∉ S c0! (Else d3 s = 1, d2 s = 10, need s = 4, and s ∈ A c1 => at most 3 Light colors have s ∈ A cL,
      -- while s ∉ S cL for ALL 5 Light colors, so some Light cL has s ∉ S cL ∧ s ∉ A cL => moveH(c1 -> cL) gives 11 <= 7!)
      have hs_nS0 : ctx.s ∉ ctx.S c0 := fun hsS0 => by
        have hds10 : ctx.d2 ctx.s = 10 := by
          have h1S : 1 ≤ ctx.d4 ctx.s + ctx.d3 ctx.s := by
            rw [← ctx.card_S_mem_eq_dL3 ctx.s]; exact card_pos.mpr ⟨c0, mem_filter.mpr ⟨mem_univ c0, hsS0⟩⟩
          have := ctx.deg12 ctx.s; omega
        have hns4 : ctx.need ctx.s = 4 := by
          have hnd := ctx.hneed_def ctx.s; rw [if_pos (ctx.hFsub ctx.hsF), if_pos ctx.hsF] at hnd
          change ctx.need ctx.s = ctx.d2 ctx.s - 6 at hnd; omega
        -- Every Light cL has s ∉ S cL (since d4 s + d3 s = 1 is used by c0)!
        have hL_notS : ∀ cL ∈ ctx.Light, ctx.s ∉ ctx.S cL := fun cL hcL hsSL => by
          have hne : cL ≠ c0 := fun h => by subst h; have := (mem_filter.mp hcL).2; omega
          have h2le : 2 ≤ (univ.filter fun c : Fin 7 => ctx.s ∈ ctx.S c).card := by
            have hsub : ({cL, c0} : Finset (Fin 7)) ⊆ univ.filter fun c => ctx.s ∈ ctx.S c :=
              insert_subset (mem_filter.mpr ⟨mem_univ cL, hsSL⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ c0, hsS0⟩))
            have := card_le_card hsub; rw [card_pair hne] at this; exact this
          rw [ctx.card_S_mem_eq_dL3 ctx.s] at h2le; omega
        -- Since s ∈ A c1 and need s = 4, at most 3 Light colors have s ∈ A cL, so some cL ∈ Light has s ∉ A cL!
        have hexL : ∃ cL ∈ ctx.Light, ctx.s ∉ ctx.A cL := by
          by_contra hall; push Not at hall
          have hsub6 : insert c1 ctx.Light ⊆ univ.filter fun c : Fin 7 => ctx.s ∈ ctx.A c :=
            insert_subset (mem_filter.mpr ⟨mem_univ c1, hsA1⟩) fun cL hcL => mem_filter.mpr ⟨mem_univ cL, hall cL hcL⟩
          have hc1nL : c1 ∉ ctx.Light := fun h => by have := (mem_filter.mp h).2; omega
          have hc := card_le_card hsub6; rw [card_insert_of_notMem hc1nL, ctx.hAdeg ctx.s (ctx.hFsub ctx.hsF)] at hc; omega
        obtain ⟨cL, hcL, hsnotAL⟩ := hexL
        have hwL4 := (mem_filter.mp hcL).2
        have havL := ctx.avail_light_ge2 (ctx.hFsub ctx.hsF) hwL4 (hL_notS cL hcL)
        have hm := ctx.moveH hsA1 (hL_notS cL hcL) hsnotAL (by omega) (by omega) hwL4
        have hWL7 : ctx.W cL ≤ 7 := by have := card_le_card (ctx.hAsub cL); dsimp only [W]; omega
        omega
      -- Now S c0 ⊆ univ \ P and S c1 ⊆ univ \ P, both of card 10 = |univ \ P| => S c1 = S c0!
      have hS0_sub : ctx.S c0 ⊆ univ \ ctx.P := fun x hx =>
        mem_sdiff.mpr ⟨mem_univ x, fun hxP => by
          by_cases hxs : x = ctx.s
          · exact hs_nS0 (hxs ▸ hx)
          · exact (ctx.hAval c0 x (her_sub_A0 (mem_erase.mpr ⟨hxs, hxP⟩))).1 hx⟩
      have hS1_sub : ctx.S c1 ⊆ univ \ ctx.P := fun x hx =>
        mem_sdiff.mpr ⟨mem_univ x, fun hxP => by
          by_cases hxs : x = ctx.s
          · exact hs_nS1 (hxs ▸ hx)
          · exact (her_not_c1 x (mem_erase.mpr ⟨hxs, hxP⟩)).1 hx⟩
      have hcard_uP : (univ \ ctx.P).card = 10 := by
        rw [card_sdiff_of_subset (subset_univ ctx.P), card_univ, Fintype.card_fin, hP3eq]
      have hS0_eq : ctx.S c0 = univ \ ctx.P := eq_of_subset_of_card_le hS0_sub (by rw [hcard_uP, ← ctx.hw_def c0, hw0_10])
      have hS1_eq : ctx.S c1 = univ \ ctx.P := eq_of_subset_of_card_le hS1_sub (by rw [hcard_uP, ← ctx.hw_def c1, hw1_10])
      have hsub10 : ctx.S c1 ⊆ ctx.S c0 := by rw [hS0_eq, hS1_eq]
      have ha1_1 : 1 ≤ ctx.a c1 := by have := ctx.hw_ab c1; have := ha_le1 c1; omega
      have hcnt0_3 : (ctx.L3.attach.filter fun A => ctx.c3 A = c0).card ≤ 3 := by
        rw [ctx.hcnt_ab c0]; omega
      exact not_subset_S_of_a_ge1_cnt3 ctx.L ctx.hlin ctx.c3 hne10.symm
        (by rw [← ctx.ha_def c1]; exact ha1_1) hcnt0_3 (by rw [← ctx.hS_def c1, ← ctx.hS_def c0]; exact hsub10)

-- ============================================================================
-- Section 3: peel_WL_eq7 (n3 = 6, 4 <= P.card <= 6)
-- ============================================================================
set_option maxHeartbeats 1200000 in
lemma peel_WL_eq7 (ctx : CtxH2) {U : Finset (Fin 7)} (hUsub : U ⊆ ctx.Active)
    (hP4 : 4 ≤ ctx.P.card) (hno : ∀ c ∈ U, ¬ ctx.CanLast U c)
    (hULne : (U ∩ ctx.Light).Nonempty)
    (hUL7 : ∀ c ∈ U ∩ ctx.Light, ctx.W c = 7) : False := by
  obtain ⟨c0, hc0UL⟩ := hULne
  obtain ⟨hc0U, hc0L⟩ := mem_inter.mp hc0UL
  have hw0_4 : ctx.w c0 ≤ 4 := (mem_filter.mp hc0L).2
  have hW0_7 : ctx.W c0 = 7 := hUL7 c0 hc0UL
  have hst0 := ctx.stuck_W7_char hc0U hW0_7 (hno c0 hc0U)
  have hA0_card : 3 ≤ (ctx.A c0).card := by have := ctx.hw_ge3 c0; dsimp only [W] at hW0_7; omega
  have hA0_disjF : Disjoint (ctx.A c0) ctx.F := disjoint_left.mpr fun v hvA hvF => (hst0 v hvA).2.1 hvF
  have hA0_notSL : ∀ v ∈ ctx.A c0, ∀ cL ∈ ctx.Light, v ∉ ctx.S cL := fun v hvA cL hcL hvS => by
    by_cases hEq : cL = c0
    · exact (ctx.hAval c0 v hvA).1 (hEq ▸ hvS)
    · have h1 : 1 ≤ (univ.filter fun c' : Fin 7 => c' ≠ c0 ∧ v ∈ ctx.S c' ∧
          (ctx.w c' ≤ 4 ∨ ∃ A : ↑ctx.L3, ctx.c3 A = c' ∧ v ∈ A.1 ∧ ctx.w c0 + A.1.card < ctx.w c')).card :=
        card_pos.mpr ⟨cL, mem_filter.mpr ⟨mem_univ cL, hEq, hvS, Or.inl (mem_filter.mp hcL).2⟩⟩
      have h2 := ctx.Hbonus_ge_light_and_heavy v c0
      have h0 := (hst0 v hvA).1; omega
  have hF2 : 2 ≤ ctx.F.card := ctx.hF_ge2 hP4
  have hP_ge_A0F : (ctx.A c0).card + ctx.F.card ≤ ctx.P.card := by
    rw [← card_union_of_disjoint hA0_disjF]
    exact card_le_card (union_subset (ctx.hAsub c0) ctx.hFsub)
  have hP5 : 5 ≤ ctx.P.card := by omega
  have hP6 := ctx.hP_le6
  have hsum51 : ∑ c : Fin 7, ctx.W c ≤ 51 := ctx.sumW_P5 hP5
  have hUL_disjF : ∀ c ∈ U ∩ ctx.Light, ∀ f ∈ ctx.F, f ∉ ctx.A c := fun c hc f hfF hfA =>
    (ctx.stuck_W7_char (mem_inter.mp hc).1 (hUL7 c hc) (hno c (mem_inter.mp hc).1) f hfA).2.1 hfF
  -- Step 1: Light ⊆ U (for ALL nH)!
  obtain ⟨v_any, hv_any⟩ := card_pos.mp (by omega : 0 < (ctx.A c0).card)
  have hL_sub_U : ∀ cL ∈ ctx.Light, cL ∈ U := fun cL hcL => by
    by_contra hcLU
    have hwL4 := (mem_filter.mp hcL).2
    have hdisj0L : Disjoint (ctx.A c0) (ctx.A cL) := disjoint_left.mpr fun v hv0 hvL => by
      have hpos : 1 ≤ ctx.saved U v := card_pos.mpr ⟨cL, mem_filter.mpr ⟨mem_univ cL, hcLU, hvL⟩⟩
      have := (hst0 v hv0).2.2.1; omega
    have hvSL : v_any ∉ ctx.S cL := hA0_notSL v_any hv_any cL hcL
    have hvAL : v_any ∉ ctx.A cL := disjoint_left.mp hdisj0L hv_any
    have havL := ctx.avail_light_ge2 (ctx.hAsub c0 hv_any) hwL4 hvSL
    have hW_ge6 : 6 ≤ ctx.W cL := by have := ctx.move1 hv_any hvSL hvAL (by omega); omega
    have hWnf0 : ctx.Wnf c0 = 7 := by
      have hsd : ctx.A c0 \ ctx.F = ctx.A c0 := sdiff_eq_left.mpr hA0_disjF
      dsimp only [Wnf]; rw [hsd]; exact hW0_7
    -- Cannot have W cL = 6 (moveNF forces A cL ∩ F = empty => A cL ⊆ P \ (A c0 ∪ F), size <= 1)!
    have hW_ge7 : 7 ≤ ctx.W cL := by
      by_contra hlt
      have hW6 : ctx.W cL = 6 := by omega
      have hAcL_ge2 : 2 ≤ (ctx.A cL).card := by dsimp only [W] at hW6; omega
      have hnf := ctx.moveNF hv_any hvSL hvAL (by omega) hw0_4 hwL4 (by omega) (hst0 v_any hv_any).2.1
      have hdisjLF : Disjoint (ctx.A cL) ctx.F := disjoint_left.mpr fun f hfA hfF => by
        have hlt_sd : (ctx.A cL \ ctx.F).card < (ctx.A cL).card :=
          card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset, fun hEq =>
            (mem_sdiff.mp (hEq.symm ▸ hfA)).2 hfF⟩)
        dsimp only [Wnf, W] at hnf hW6 hWnf0; omega
      have hle := card_le_card (union_subset (union_subset (ctx.hAsub c0) (ctx.hAsub cL)) ctx.hFsub)
      rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hA0_disjF, hdisjLF⟩),
          card_union_of_disjoint hdisj0L] at hle; omega
    -- Now 7 <= W cL => 3 <= |A cL|, and Disjoint A c0 A cL => P = 6, |A c0| = 3 (w c0 = 4), |A cL| = 3 (w cL = 4), A cL = P \ A c0 ⊇ F!
    have hAcL_ge3 : 3 ≤ (ctx.A cL).card := by dsimp only [W] at hW_ge7; omega
    have h0L_le6 : (ctx.A c0).card + (ctx.A cL).card ≤ 6 := by
      have := card_le_card (union_subset (ctx.hAsub c0) (ctx.hAsub cL))
      rw [card_union_of_disjoint hdisj0L] at this; omega
    have hP6eq : ctx.P.card = 6 := by
      have := card_le_card (union_subset (ctx.hAsub c0) (ctx.hAsub cL))
      rw [card_union_of_disjoint hdisj0L] at this; omega
    have hA0_3 : (ctx.A c0).card = 3 := by omega
    have hw0_4eq : ctx.w c0 = 4 := by dsimp only [W] at hW0_7; omega
    have hAcL_3 : (ctx.A cL).card = 3 := by omega
    have hF_sub_AcL : ctx.F ⊆ ctx.A cL := fun f hfF => by
      have hu : ctx.A c0 ∪ ctx.A cL = ctx.P := eq_of_subset_of_card_le
        (union_subset (ctx.hAsub c0) (ctx.hAsub cL)) (by rw [card_union_of_disjoint hdisj0L]; omega)
      rcases mem_union.mp (hu.symm ▸ ctx.hFsub hfF) with hf0 | hfL
      · exact absurd hfF (hst0 f hf0).2.1
      · exact hfL
    have hWnfL5 : ctx.Wnf cL ≤ 5 := by
      have hsd : (ctx.A cL \ ctx.F).card = (ctx.A cL).card - ctx.F.card := card_sdiff_of_subset hF_sub_AcL
      dsimp only [Wnf]; omega
    -- By swap2NF(c0 -> cL): F ⊆ S c0!
    have hF_sub_S0 : ctx.F ⊆ ctx.S c0 := fun f hfF => by
      by_contra hfnS0
      have hfnA0 : f ∉ ctx.A c0 := fun h => (hst0 f h).2.1 hfF
      have havf := ctx.avail_light_ge2 (ctx.hFsub hfF) hw0_4 hfnS0
      have hsw := ctx.swap2NF hw0_4 hwL4 hv_any (hst0 v_any hv_any).2.1 hvSL hvAL (by omega)
        (hF_sub_AcL hfF) hfF hfnS0 hfnA0 (by omega)
      dsimp only [Wnf] at hsw hWnf0 hWnfL5; omega
    -- Since w c0 = 4, S c0 = B0.1 is a 4-block with F ⊆ B0.1 ∩ P => hF_blk gives F.card >= |B0.1 ∩ P| + 1 > F.card!
    obtain ⟨B0, hB0eq⟩ := card_eq_one.mp (ctx.hlight_sing c0 hw0_4)
    have hS0_eq : ctx.S c0 = B0.1 := by rw [ctx.hS_def c0, hB0eq, singleton_biUnion]
    have hB0_4 : B0.1.card = 4 := by rw [ctx.hw_def c0, hS0_eq] at hw0_4eq; exact hw0_4eq
    have hF_sub_BP : ctx.F ⊆ B0.1 ∩ ctx.P := fun f hf => mem_inter.mpr ⟨hS0_eq ▸ hF_sub_S0 hf, ctx.hFsub hf⟩
    have hFle := card_le_card hF_sub_BP
    have hFneP : ctx.F.card ≠ ctx.P.card := by omega
    rcases ctx.hF_blk B0.1 (mem_filter.mpr ⟨(mem_filter.mp B0.2).1, hB0_4⟩) (by omega) with heq | hge
    · exact hFneP heq
    · omega
  -- Step 2: Light ⊆ U => sumW = 7*Light + H_sum + sum_{Heavy} |A|!
  have hLH7 := ctx.light_add_heavy
  have hH_le4 := ctx.heavy_le4
  obtain ⟨hH_ge2, hH2_18, hH3_f, hH4_f⟩ := ctx.heavy_profile_6
  have hsum_all_eq : ∑ c : Fin 7, ctx.W c = 7 * ctx.Light.card + (∑ c ∈ ctx.Heavy, ctx.w c) + ∑ cH ∈ ctx.Heavy, (ctx.A cH).card := by
    have hu : ctx.Light ∪ ctx.Heavy = univ := by
      ext c; simp only [Light, Heavy, mem_union, mem_filter, mem_univ, true_and, iff_true]; exact ctx.hw_split c
    have hd : Disjoint ctx.Light ctx.Heavy := disjoint_left.mpr fun c h1 h2 => by
      have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    conv_lhs => rw [← hu]
    rw [sum_union hd]
    have hL7 : ∑ cL ∈ ctx.Light, ctx.W cL = 7 * ctx.Light.card := by
      calc _ = ∑ _cL ∈ ctx.Light, 7 := sum_congr rfl fun cL hcL => hUL7 cL (mem_inter.mpr ⟨hL_sub_U cL hcL, hcL⟩)
        _ = 7 * ctx.Light.card := by simp [mul_comm]
    have hHsp : ∑ cH ∈ ctx.Heavy, ctx.W cH = ∑ cH ∈ ctx.Heavy, ctx.w cH + ∑ cH ∈ ctx.Heavy, (ctx.A cH).card := by
      dsimp only [W]; exact sum_add_distrib
    omega
  have hsum_H_F : ∑ f ∈ ctx.F, ctx.need f ≤ ∑ cH ∈ ctx.Heavy, (ctx.A cH).card := by
    calc ∑ f ∈ ctx.F, ctx.need f
        = ∑ f ∈ ctx.F, ∑ c : Fin 7, (if f ∈ ctx.A c then 1 else 0) :=
          sum_congr rfl fun f hf => by rw [sum_boole, Nat.cast_id]; exact (ctx.hAdeg f (ctx.hFsub hf)).symm
      _ = ∑ f ∈ ctx.F, ∑ cH ∈ ctx.Heavy, (if f ∈ ctx.A cH then 1 else 0) :=
          sum_congr rfl fun f hf => by
            have hu : ctx.Light ∪ ctx.Heavy = univ := by
              ext c; simp only [Light, Heavy, mem_union, mem_filter, mem_univ, true_and, iff_true]; exact ctx.hw_split c
            have hd : Disjoint ctx.Light ctx.Heavy := disjoint_left.mpr fun c h1 h2 => by
              have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
            conv_lhs => rw [← hu]
            rw [sum_union hd]
            have h0 : ∑ cL ∈ ctx.Light, (if f ∈ ctx.A cL then 1 else 0) = 0 :=
              sum_eq_zero fun cL hcL => if_neg (hUL_disjF cL (mem_inter.mpr ⟨hL_sub_U cL hcL, hcL⟩) f hf)
            omega
      _ = ∑ cH ∈ ctx.Heavy, ∑ f ∈ ctx.F, (if f ∈ ctx.A cH then 1 else 0) := sum_comm
      _ ≤ ∑ cH ∈ ctx.Heavy, (ctx.A cH).card := sum_le_sum fun cH _ => by
          rw [sum_boole, Nat.cast_id]; exact card_le_card fun f hf => (mem_filter.mp hf).2
  have hns_le_F : ctx.need ctx.s ≤ ∑ f ∈ ctx.F, ctx.need f := single_le_sum (fun _ _ => Nat.zero_le _) ctx.hsF
  have hns_eq : ctx.need ctx.s = ctx.d2 ctx.s - 6 := by
    have hnd := ctx.hneed_def ctx.s; rw [if_pos (ctx.hFsub ctx.hsF), if_pos ctx.hsF] at hnd; exact hnd
  have hds_ge6 := ctx.P_d2_ge6 (ctx.hFsub ctx.hsF)
  -- Split on Heavy.card ∈ {2, 3, 4}!
  by_cases hH2 : ctx.Heavy.card = 2
  · have hH18 := hH2_18 hH2; omega
  · by_cases hH3 : ctx.Heavy.card = 3
    · -- Heavy = 3, Light = 4: sumW = 28 + (21 + a_H) + sum_H |A| = 49 + a_H + sum_H |A| <= 51 => sum_H |A| <= 1 => need s <= 1 => d2 s <= 7 => sumW <= 48!
      obtain ⟨hHsum, haH1⟩ := hH3_f hH3
      have hds7 : ctx.d2 ctx.s ≤ 7 := by omega
      have hsum_need_le : ∑ v ∈ ctx.P, ctx.need v ≤ 10 := by
        have hsp : ∑ v ∈ ctx.P, ctx.need v = ∑ v ∈ ctx.P \ ctx.F, ctx.need v + ∑ f ∈ ctx.F, ctx.need f := by
          rw [← sum_union disjoint_sdiff_self_left, sdiff_union_of_subset ctx.hFsub]
        have h1 : ∑ v ∈ ctx.P \ ctx.F, ctx.need v ≤ 2 * (ctx.P \ ctx.F).card := by
          calc _ ≤ ∑ _v ∈ ctx.P \ ctx.F, 2 := sum_le_sum fun v hv => by
                have hvP := (mem_sdiff.mp hv).1; have hvnF := (mem_sdiff.mp hv).2
                have hnd := ctx.hneed_def v; rw [if_pos hvP, if_neg hvnF] at hnd
                change ctx.need v = ctx.d2 v - 5 at hnd
                have hdx := ctx.hsmax v hvP; change ctx.d2 v ≤ ctx.d2 ctx.s at hdx; omega
            _ = _ := by simp [mul_comm]
        have h2 : ∑ f ∈ ctx.F, ctx.need f ≤ ctx.F.card := by
          calc _ ≤ ∑ _f ∈ ctx.F, 1 := sum_le_sum fun f hf => by
                have hnd := ctx.hneed_def f; rw [if_pos (ctx.hFsub hf), if_pos hf] at hnd
                change ctx.need f = ctx.d2 f - 6 at hnd
                have hdx := ctx.hsmax f (ctx.hFsub hf); change ctx.d2 f ≤ ctx.d2 ctx.s at hdx; omega
            _ = _ := by simp
        rw [card_sdiff_of_subset ctx.hFsub] at h1; omega
      have hsw := ctx.sumW_eq_need; omega
    · -- Heavy = 4, Light = 3: sumW = 21 + (24 + a_H) + sum_H |A| = 45 + a_H + sum_H |A| <= 51!
      have hH4 : ctx.Heavy.card = 4 := by omega
      have hL3 : ctx.Light.card = 3 := by omega
      obtain ⟨hHsum, haH2, _⟩ := hH4_f hH4
      have hsum_L_A : ∑ cL ∈ ctx.Light, (ctx.A cL).card = 7 + ∑ c ∈ ctx.Heavy, ctx.a c := by
        have h1 : ∑ cL ∈ ctx.Light, ctx.W cL = 21 := by
          calc _ = ∑ _cL ∈ ctx.Light, 7 := sum_congr rfl fun cL hcL => hUL7 cL (mem_inter.mpr ⟨hL_sub_U cL hcL, hcL⟩)
            _ = 21 := by simp [hL3]
        have h2 : ∑ cL ∈ ctx.Light, ctx.W cL = ∑ cL ∈ ctx.Light, ctx.w cL + ∑ cL ∈ ctx.Light, (ctx.A cL).card := by
          dsimp only [W]; exact sum_add_distrib
        have hu : ctx.Light ∪ ctx.Heavy = univ := by
          ext c; simp only [Light, Heavy, mem_union, mem_filter, mem_univ, true_and, iff_true]; exact ctx.hw_split c
        have hd : Disjoint ctx.Light ctx.Heavy := disjoint_left.mpr fun c h1 h2 => by
          have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
        have hwsp : ∑ cL ∈ ctx.Light, ctx.w cL + ∑ cH ∈ ctx.Heavy, ctx.w cH = 38 := by
          rw [← sum_union hd, hu]; exact ctx.sum_w_eq_38
        omega
      -- Decompose sum_{P \ F} need = sum_{Light} |A| + sum_{v in P \ F} HeavyA(v)!
      have hsum_PF_eq : ∑ v ∈ ctx.P \ ctx.F, ctx.need v =
          (∑ cL ∈ ctx.Light, (ctx.A cL).card) + ∑ v ∈ ctx.P \ ctx.F, (ctx.Heavy.filter fun cH => v ∈ ctx.A cH).card := by
        have hL_PF : ∑ cL ∈ ctx.Light, (ctx.A cL).card = ∑ v ∈ ctx.P \ ctx.F, (ctx.Light.filter fun cL => v ∈ ctx.A cL).card := by
          calc ∑ cL ∈ ctx.Light, (ctx.A cL).card
              = ∑ cL ∈ ctx.Light, ∑ v ∈ ctx.P \ ctx.F, (if v ∈ ctx.A cL then 1 else 0) :=
                sum_congr rfl fun cL hcL => by
                  rw [sum_boole, Nat.cast_id]; congr 1; ext v; simp only [mem_filter, mem_sdiff]
                  exact ⟨fun hv => ⟨⟨ctx.hAsub cL hv, fun hvF => hUL_disjF cL (mem_inter.mpr ⟨hL_sub_U cL hcL, hcL⟩) v hvF hv⟩, hv⟩, fun h => h.2⟩
            _ = ∑ v ∈ ctx.P \ ctx.F, ∑ cL ∈ ctx.Light, (if v ∈ ctx.A cL then 1 else 0) := sum_comm
            _ = ∑ v ∈ ctx.P \ ctx.F, (ctx.Light.filter fun cL => v ∈ ctx.A cL).card :=
                sum_congr rfl fun v _ => by rw [sum_boole, Nat.cast_id]
        rw [hL_PF, ← sum_add_distrib]
        refine sum_congr rfl fun v hv => ?_
        have hu : ctx.Light ∪ ctx.Heavy = univ := by
          ext c; simp only [Light, Heavy, mem_union, mem_filter, mem_univ, true_and, iff_true]; exact ctx.hw_split c
        have hd : Disjoint ctx.Light ctx.Heavy := disjoint_left.mpr fun c h1 h2 => by
          have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
        have hdisj : Disjoint (ctx.Light.filter fun c => v ∈ ctx.A c) (ctx.Heavy.filter fun c => v ∈ ctx.A c) :=
          disjoint_left.mpr fun c h1 h2 => disjoint_left.mp hd (mem_filter.mp h1).1 (mem_filter.mp h2).1
        rw [← card_union_of_disjoint hdisj, ← filter_union, hu]
        exact (ctx.hAdeg v (mem_sdiff.mp hv).1).symm
      have hsum_H_split : ∑ cH ∈ ctx.Heavy, (ctx.A cH).card =
          (∑ v ∈ ctx.P \ ctx.F, (ctx.Heavy.filter fun cH => v ∈ ctx.A cH).card) + ∑ f ∈ ctx.F, ctx.need f := by
        have h1 : ∑ cH ∈ ctx.Heavy, (ctx.A cH).card =
            ∑ v ∈ ctx.P, (ctx.Heavy.filter fun cH => v ∈ ctx.A cH).card := by
          calc ∑ cH ∈ ctx.Heavy, (ctx.A cH).card
              = ∑ cH ∈ ctx.Heavy, ∑ v ∈ ctx.P, (if v ∈ ctx.A cH then 1 else 0) :=
                sum_congr rfl fun cH _ => by
                  rw [sum_boole, Nat.cast_id]; congr 1; ext v; simp only [mem_filter]
                  exact ⟨fun hv => ⟨ctx.hAsub cH hv, hv⟩, fun h => h.2⟩
            _ = ∑ v ∈ ctx.P, ∑ cH ∈ ctx.Heavy, (if v ∈ ctx.A cH then 1 else 0) := sum_comm
            _ = _ := sum_congr rfl fun v _ => by rw [sum_boole, Nat.cast_id]
        have hsp : ∑ v ∈ ctx.P, (ctx.Heavy.filter fun cH => v ∈ ctx.A cH).card =
            ∑ v ∈ ctx.P \ ctx.F, (ctx.Heavy.filter fun cH => v ∈ ctx.A cH).card +
            ∑ f ∈ ctx.F, (ctx.Heavy.filter fun cH => f ∈ ctx.A cH).card := by
          rw [← sum_union disjoint_sdiff_self_left, sdiff_union_of_subset ctx.hFsub]
        have hF_eq : ∑ f ∈ ctx.F, (ctx.Heavy.filter fun cH => f ∈ ctx.A cH).card = ∑ f ∈ ctx.F, ctx.need f :=
          sum_congr rfl fun f hf => by
            rw [← ctx.hAdeg f (ctx.hFsub hf)]
            congr 1; ext c; simp only [mem_filter, mem_univ, true_and]
            refine ⟨fun h => h.2, fun hfA => ⟨?_, hfA⟩⟩
            rcases ctx.hw_split c with h4 | h6
            · exact absurd hfA (hUL_disjF c (mem_inter.mpr ⟨hL_sub_U c (mem_filter.mpr ⟨mem_univ c, h4⟩), mem_filter.mpr ⟨mem_univ c, h4⟩⟩) f hf)
            · exact mem_filter.mpr ⟨mem_univ c, h6⟩
        omega
      have hW0_2 := ctx.two_W0P_add_P_le9
      have hsw := ctx.sumW_eq_need
      have hneed_sp : ∑ v ∈ ctx.P \ ctx.F, ctx.need v + ∑ f ∈ ctx.F, ctx.need f = ∑ v ∈ ctx.P, ctx.need v := by
        rw [← sum_union disjoint_sdiff_self_left, sdiff_union_of_subset ctx.hFsub]
      by_cases hP5eq : ctx.P.card = 5
      · -- P = 5, F = 2, |A c0| = 3, A c0 = P \ F, ALL 3 Light colors have A cL = A c0 (w cL = 4 => a_H = 2)!
        have hF2eq : ctx.F.card = 2 := by omega
        have hA0_3 : (ctx.A c0).card = 3 := by omega
        have hA0_eq : ctx.A c0 = ctx.P \ ctx.F :=
          eq_of_subset_of_card_le (subset_sdiff.mpr ⟨ctx.hAsub c0, hA0_disjF⟩)
            (by rw [card_sdiff_of_subset ctx.hFsub]; omega)
        have hall_AcL : ∀ cL ∈ ctx.Light, ctx.A cL = ctx.A c0 ∧ ctx.w cL = 4 := fun cL hcL => by
          have hW7 := hUL7 cL (mem_inter.mpr ⟨hL_sub_U cL hcL, hcL⟩)
          have hsub : ctx.A cL ⊆ ctx.A c0 := fun v hv =>
            hA0_eq.symm ▸ mem_sdiff.mpr ⟨ctx.hAsub cL hv, fun hvF => hUL_disjF cL (mem_inter.mpr ⟨hL_sub_U cL hcL, hcL⟩) v hvF hv⟩
          have hge3 : 3 ≤ (ctx.A cL).card := by have := (mem_filter.mp hcL).2; dsimp only [W] at hW7; omega
          have hEq : ctx.A cL = ctx.A c0 := eq_of_subset_of_card_le hsub (by omega)
          exact ⟨hEq, by dsimp only [W] at hW7; rw [hEq, hA0_3] at hW7; omega⟩
        have haH_2 : ∑ c ∈ ctx.Heavy, ctx.a c = 2 := by
          have h9 : ∑ cL ∈ ctx.Light, (ctx.A cL).card = 9 := by
            calc _ = ∑ _cL ∈ ctx.Light, 3 := sum_congr rfl fun cL hcL => by rw [(hall_AcL cL hcL).1, hA0_3]
              _ = 9 := by simp [hL3]
          omega
        -- Every v in A c0 has need v >= 3 (in all 3 Light colors), so d2 v >= 8!
        have hA0_d2_ge8 : ∀ v ∈ ctx.A c0, 8 ≤ ctx.d2 v ∧ 3 ≤ ctx.need v := fun v hv => by
          have h3 : 3 ≤ ctx.need v := by
            rw [← ctx.hAdeg v (ctx.hAsub c0 hv)]
            have hsub : ctx.Light ⊆ univ.filter fun c : Fin 7 => v ∈ ctx.A c := fun cL hcL =>
              mem_filter.mpr ⟨mem_univ cL, (hall_AcL cL hcL).1.symm ▸ hv⟩
            have := card_le_card hsub; omega
          have hnd := ctx.hneed_def v; rw [if_pos (ctx.hAsub c0 hv), if_neg (hst0 v hv).2.1] at hnd
          change ctx.need v = ctx.d2 v - 5 at hnd; exact ⟨by omega, h3⟩
        -- Since |W0 ∩ P| <= 2, at least 1 vertex v1 in A c0 has d4 v1 = 1 => d2 v1 = 9, need v1 = 4, d2 s >= 9, need s >= 3!
        have hA0_W0_le2 : (ctx.A c0 |>.filter fun v => ctx.d4 v = 0).card ≤ 2 :=
          (card_le_card fun v hv => mem_filter.mpr ⟨ctx.hAsub c0 (mem_filter.mp hv).1, (mem_filter.mp hv).2⟩).trans (by omega)
        have hA0_W1_pos : 1 ≤ (ctx.A c0 |>.filter fun v => ctx.d4 v = 1).card := by
          have hu : (ctx.A c0 |>.filter fun v => ctx.d4 v = 0) ∪ (ctx.A c0 |>.filter fun v => ctx.d4 v = 1) = ctx.A c0 := by
            ext v; simp only [mem_union, mem_filter]; constructor
            · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
            · intro hv; have := ctx.P_q_le3 (ctx.hAsub c0 hv); by_cases h0 : ctx.d4 v = 0; exact Or.inl ⟨hv, h0⟩; exact Or.inr ⟨hv, by omega⟩
          have hd : Disjoint (ctx.A c0 |>.filter fun v => ctx.d4 v = 0) (ctx.A c0 |>.filter fun v => ctx.d4 v = 1) :=
            disjoint_left.mpr fun v h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
          have := card_union_of_disjoint hd; rw [hu] at this; omega
        obtain ⟨v1, hv1⟩ := card_pos.mp hA0_W1_pos
        obtain ⟨hv1A, hv1_d4⟩ := mem_filter.mp hv1
        have hv1_d2 : ctx.d2 v1 = 9 := by
          have := (hA0_d2_ge8 v1 hv1A).1; have := ctx.deg12 v1; have := ctx.P_q_le3 (ctx.hAsub c0 hv1A); omega
        have hv1_nd4 : ctx.need v1 = 4 := by
          have hnd := ctx.hneed_def v1; rw [if_pos (ctx.hAsub c0 hv1A), if_neg (hst0 v1 hv1A).2.1] at hnd
          change ctx.need v1 = ctx.d2 v1 - 5 at hnd; omega
        have hds_ge9 : 9 ≤ ctx.d2 ctx.s := by
          have := ctx.hsmax v1 (ctx.hAsub c0 hv1A); change ctx.d2 v1 ≤ ctx.d2 ctx.s at this; omega
        -- Every v ∈ A c0 with d4 v = 1 has need v = 4 (so 1 Heavy A-color)!
        have hW1_H1 : ∀ v ∈ ctx.A c0 |>.filter (fun v => ctx.d4 v = 1), 1 ≤ (ctx.Heavy.filter fun cH => v ∈ ctx.A cH).card := fun v hv => by
          obtain ⟨hvA, hvd4⟩ := mem_filter.mp hv
          have hd2v : ctx.d2 v = 9 := by have := (hA0_d2_ge8 v hvA).1; have := ctx.deg12 v; have := ctx.P_q_le3 (ctx.hAsub c0 hvA); omega
          have hndv : ctx.need v = 4 := by
            have hnd := ctx.hneed_def v; rw [if_pos (ctx.hAsub c0 hvA), if_neg (hst0 v hvA).2.1] at hnd
            change ctx.need v = ctx.d2 v - 5 at hnd; omega
          have hu : ctx.Light ∪ ctx.Heavy = univ := by
            ext c; simp only [Light, Heavy, mem_union, mem_filter, mem_univ, true_and, iff_true]; exact ctx.hw_split c
          have hd : Disjoint ctx.Light ctx.Heavy := disjoint_left.mpr fun c h1 h2 => by
            have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
          have hsp : (ctx.Light.filter fun c => v ∈ ctx.A c).card + (ctx.Heavy.filter fun c => v ∈ ctx.A c).card = ctx.need v := by
            rw [← card_union_of_disjoint (disjoint_left.mpr fun c h1 h2 => disjoint_left.mp hd (mem_filter.mp h1).1 (mem_filter.mp h2).1),
                ← filter_union, hu, ctx.hAdeg v (ctx.hAsub c0 hvA)]
          have hle3 : (ctx.Light.filter fun c => v ∈ ctx.A c).card ≤ 3 := (card_le_card (filter_subset _ _)).trans (by omega)
          omega
        -- Thus sum_{P \ F} HeavyA >= |A c0 ∩ W1|, and sum_F need >= need s >= 3!
        have hPF_H_ge : (ctx.A c0 |>.filter fun v => ctx.d4 v = 1).card ≤
            ∑ v ∈ ctx.P \ ctx.F, (ctx.Heavy.filter fun cH => v ∈ ctx.A cH).card := by
          calc (ctx.A c0 |>.filter fun v => ctx.d4 v = 1).card
              = ∑ _v ∈ ctx.A c0 |>.filter (fun v => ctx.d4 v = 1), 1 := by simp
            _ ≤ ∑ v ∈ ctx.A c0 |>.filter (fun v => ctx.d4 v = 1), (ctx.Heavy.filter fun cH => v ∈ ctx.A cH).card :=
                sum_le_sum hW1_H1
            _ ≤ ∑ v ∈ ctx.P \ ctx.F, (ctx.Heavy.filter fun cH => v ∈ ctx.A cH).card :=
                sum_le_sum_of_subset (hA0_eq ▸ filter_subset _ _)
        -- Since sumW = 47 + sum_H |A| <= 51, sum_H |A| <= 4 => |A c0 ∩ W1| = 1, need s = 3, sum_F need = 3!
        have hW1_eq1 : (ctx.A c0 |>.filter fun v => ctx.d4 v = 1).card = 1 := by omega
        have hA0_W0_eq2 : (ctx.A c0 |>.filter fun v => ctx.d4 v = 0).card = 2 := by
          have hu : (ctx.A c0 |>.filter fun v => ctx.d4 v = 0) ∪ (ctx.A c0 |>.filter fun v => ctx.d4 v = 1) = ctx.A c0 := by
            ext v; simp only [mem_union, mem_filter]; constructor
            · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
            · intro hv; have := ctx.P_q_le3 (ctx.hAsub c0 hv); by_cases h0 : ctx.d4 v = 0; exact Or.inl ⟨hv, h0⟩; exact Or.inr ⟨hv, by omega⟩
          have hd : Disjoint (ctx.A c0 |>.filter fun v => ctx.d4 v = 0) (ctx.A c0 |>.filter fun v => ctx.d4 v = 1) :=
            disjoint_left.mpr fun v h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
          have := card_union_of_disjoint hd; rw [hu] at this; omega
        -- Pick f2 ∈ F.erase s: need f2 = 0 (since sum_F need = 3 and need s = 3), so d2 f2 = 6;
        -- AND f2 ∉ W0 (since |A c0 ∩ W0| = 2 already saturates |W0 ∩ P| <= 2), so d4 f2 = 1!
        -- Contradicts deg12 f2: 6 + 3*1 + 2*d3 f2 = 12!
        obtain ⟨f2, hf2⟩ := card_pos.mp (by rw [card_erase_of_mem ctx.hsF, hF2eq]; omega : 0 < (ctx.F.erase ctx.s).card)
        have hf2F := mem_of_mem_erase hf2; have hf2ne := (mem_erase.mp hf2).1
        have hf2_nd0 : ctx.need f2 = 0 := by
          have hsp := add_sum_erase ctx.F ctx.need ctx.hsF
          have hle := single_le_sum (f := ctx.need) (fun _ _ => Nat.zero_le _) hf2
          omega
        have hf2_d2 : ctx.d2 f2 = 6 := by
          have hnd := ctx.hneed_def f2; rw [if_pos (ctx.hFsub hf2F), if_pos hf2F] at hnd
          change ctx.need f2 = ctx.d2 f2 - 6 at hnd; have := ctx.P_d2_ge6 (ctx.hFsub hf2F); omega
        have hf2_d4 : ctx.d4 f2 = 1 := by
          by_contra hne
          have hd40 : ctx.d4 f2 = 0 := by have := ctx.P_q_le3 (ctx.hFsub hf2F); omega
          have hsub : insert f2 (ctx.A c0 |>.filter fun v => ctx.d4 v = 0) ⊆ ctx.P.filter fun v => ctx.d4 v = 0 :=
            insert_subset (mem_filter.mpr ⟨ctx.hFsub hf2F, hd40⟩) fun v hv =>
              mem_filter.mpr ⟨ctx.hAsub c0 (mem_filter.mp hv).1, (mem_filter.mp hv).2⟩
          have hf2n : f2 ∉ (ctx.A c0 |>.filter fun v => ctx.d4 v = 0) := fun h =>
            (hst0 f2 (mem_filter.mp h).1).2.1 hf2F
          have hc := card_le_card hsub; rw [card_insert_of_notMem hf2n] at hc; omega
        have := ctx.deg12 f2; omega
      · -- P = 6: |W0 ∩ P| <= 1!
        have hP6eq : ctx.P.card = 6 := by omega
        have hW0_le1 : (ctx.P.filter fun v => ctx.d4 v = 0).card ≤ 1 := by omega
        -- Check d2 s >= 9 (if d2 s <= 8, sum_{P \ F} need <= 8 < 9 <= 7 + a_H):
        have hds_ge9 : 9 ≤ ctx.d2 ctx.s := by
          by_contra hlt
          by_cases hds7 : ctx.d2 ctx.s ≤ 7
          · have hle8 : ∑ v ∈ ctx.P \ ctx.F, ctx.need v ≤ 8 := by
              calc _ ≤ ∑ _v ∈ ctx.P \ ctx.F, 2 := sum_le_sum fun v hv => by
                    have hvP := (mem_sdiff.mp hv).1; have hvnF := (mem_sdiff.mp hv).2
                    have hnd := ctx.hneed_def v; rw [if_pos hvP, if_neg hvnF] at hnd
                    change ctx.need v = ctx.d2 v - 5 at hnd
                    have hdx := ctx.hsmax v hvP; change ctx.d2 v ≤ ctx.d2 ctx.s at hdx; omega
                _ = 2 * (ctx.P \ ctx.F).card := by simp [mul_comm]
                _ ≤ 8 := by rw [card_sdiff_of_subset ctx.hFsub]; omega
            omega
          · have hds8 : ctx.d2 ctx.s = 8 := by omega
            have hs_d40 : ctx.d4 ctx.s = 0 := by have := ctx.deg12 ctx.s; omega
            have hle8 : ∑ v ∈ ctx.P \ ctx.F, ctx.need v ≤ 8 := by
              calc _ ≤ ∑ _v ∈ ctx.P \ ctx.F, 2 := sum_le_sum fun v hv => by
                    have hvP := (mem_sdiff.mp hv).1; have hvnF := (mem_sdiff.mp hv).2
                    have hvs : v ≠ ctx.s := fun h => hvnF (h ▸ ctx.hsF)
                    have hd41 : ctx.d4 v = 1 := by
                      by_contra hne
                      have hd40 : ctx.d4 v = 0 := by have := ctx.P_q_le3 hvP; omega
                      have hsub : ({v, ctx.s} : Finset (Fin 13)) ⊆ ctx.P.filter fun x => ctx.d4 x = 0 :=
                        insert_subset (mem_filter.mpr ⟨hvP, hd40⟩)
                          (singleton_subset_iff.mpr (mem_filter.mpr ⟨ctx.hFsub ctx.hsF, hs_d40⟩))
                      have := card_le_card hsub; rw [card_pair hvs] at this; omega
                    have hdx := ctx.hsmax v hvP; change ctx.d2 v ≤ ctx.d2 ctx.s at hdx
                    have := ctx.deg12 v
                    have hnd := ctx.hneed_def v; rw [if_pos hvP, if_neg hvnF] at hnd
                    change ctx.need v = ctx.d2 v - 5 at hnd; omega
                _ = 2 * (ctx.P \ ctx.F).card := by simp [mul_comm]
                _ ≤ 8 := by rw [card_sdiff_of_subset ctx.hFsub]; omega
            omega
        -- So need s >= 3 => sum_H |A| >= 3 => 48 + a_H <= sumW <= 51 => a_H ∈ {2, 3}!
        by_cases haH3 : ∑ c ∈ ctx.Heavy, ctx.a c = 3
        · -- a_H = 3: sum_H |A| = 3 = need s => NO Heavy color covers any v ∈ P \ F, so every v ∈ P \ F has need v <= 3!
          -- And need v = 3 on P \ F => d2 v = 8 => d4 v = 0 (at most 1 vertex!), so sum_{P \ F} need <= 3 + 2 + 2 + 2 = 9 < 10!
          have hPF_H0 : ∑ v ∈ ctx.P \ ctx.F, (ctx.Heavy.filter fun cH => v ∈ ctx.A cH).card = 0 := by omega
          have hPF_nd_le3 : ∀ v ∈ ctx.P \ ctx.F, ctx.need v ≤ 3 := fun v hv => by
            have h0 : (ctx.Heavy.filter fun cH => v ∈ ctx.A cH).card = 0 := by
              have := single_le_sum (f := fun x => (ctx.Heavy.filter fun cH => x ∈ ctx.A cH).card) (fun _ _ => Nat.zero_le _) hv
              omega
            have hu : ctx.Light ∪ ctx.Heavy = univ := by
              ext c; simp only [Light, Heavy, mem_union, mem_filter, mem_univ, true_and, iff_true]; exact ctx.hw_split c
            have hd : Disjoint ctx.Light ctx.Heavy := disjoint_left.mpr fun c h1 h2 => by
              have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
            have hsp : (ctx.Light.filter fun c => v ∈ ctx.A c).card + (ctx.Heavy.filter fun c => v ∈ ctx.A c).card = ctx.need v := by
              rw [← card_union_of_disjoint (disjoint_left.mpr fun c h1 h2 => disjoint_left.mp hd (mem_filter.mp h1).1 (mem_filter.mp h2).1),
                  ← filter_union, hu, ctx.hAdeg v (mem_sdiff.mp hv).1]
            have hle3 : (ctx.Light.filter fun c => v ∈ ctx.A c).card ≤ 3 := (card_le_card (filter_subset _ _)).trans (by omega)
            omega
          have hle9 : ∑ v ∈ ctx.P \ ctx.F, ctx.need v ≤ 9 := by
            have hsp : ∑ v ∈ ctx.P \ ctx.F, ctx.need v =
                ∑ v ∈ (ctx.P \ ctx.F).filter (fun v => ctx.d4 v = 0), ctx.need v +
                ∑ v ∈ (ctx.P \ ctx.F).filter (fun v => ctx.d4 v = 1), ctx.need v := by
              have hu : ((ctx.P \ ctx.F).filter fun v => ctx.d4 v = 0) ∪ ((ctx.P \ ctx.F).filter fun v => ctx.d4 v = 1) = ctx.P \ ctx.F := by
                ext v; simp only [mem_union, mem_filter]; constructor
                · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
                · intro hv; have := ctx.P_q_le3 (mem_sdiff.mp hv).1; by_cases h0 : ctx.d4 v = 0; exact Or.inl ⟨hv, h0⟩; exact Or.inr ⟨hv, by omega⟩
              have hd : Disjoint ((ctx.P \ ctx.F).filter fun v => ctx.d4 v = 0) ((ctx.P \ ctx.F).filter fun v => ctx.d4 v = 1) :=
                disjoint_left.mpr fun v h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
              conv_lhs => rw [← hu]
              exact sum_union hd
            have h0le : ∑ v ∈ (ctx.P \ ctx.F).filter (fun v => ctx.d4 v = 0), ctx.need v ≤
                3 * ((ctx.P \ ctx.F).filter fun v => ctx.d4 v = 0).card := by
              calc _ ≤ ∑ _v ∈ (ctx.P \ ctx.F).filter (fun v => ctx.d4 v = 0), 3 := sum_le_sum fun v hv => hPF_nd_le3 v (mem_filter.mp hv).1
                _ = _ := by simp [mul_comm]
            have h1le : ∑ v ∈ (ctx.P \ ctx.F).filter (fun v => ctx.d4 v = 1), ctx.need v ≤
                2 * ((ctx.P \ ctx.F).filter fun v => ctx.d4 v = 1).card := by
              calc _ ≤ ∑ _v ∈ (ctx.P \ ctx.F).filter (fun v => ctx.d4 v = 1), 2 := sum_le_sum fun v hv => by
                    have hvPF := (mem_filter.mp hv).1; have hvd4 := (mem_filter.mp hv).2
                    have hnd3 := hPF_nd_le3 v hvPF
                    have hnd := ctx.hneed_def v; rw [if_pos (mem_sdiff.mp hvPF).1, if_neg (mem_sdiff.mp hvPF).2] at hnd
                    change ctx.need v = ctx.d2 v - 5 at hnd
                    have := ctx.deg12 v; omega
                _ = _ := by simp [mul_comm]
            have hW0_PF : ((ctx.P \ ctx.F).filter fun v => ctx.d4 v = 0).card ≤ 1 :=
              (card_le_card fun v hv => mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp hv).1).1, (mem_filter.mp hv).2⟩).trans hW0_le1
            have hsum_c : ((ctx.P \ ctx.F).filter fun v => ctx.d4 v = 0).card + ((ctx.P \ ctx.F).filter fun v => ctx.d4 v = 1).card = (ctx.P \ ctx.F).card := by
              have hu : ((ctx.P \ ctx.F).filter fun v => ctx.d4 v = 0) ∪ ((ctx.P \ ctx.F).filter fun v => ctx.d4 v = 1) = ctx.P \ ctx.F := by
                ext v; simp only [mem_union, mem_filter]; constructor
                · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
                · intro hv; have := ctx.P_q_le3 (mem_sdiff.mp hv).1; by_cases h0 : ctx.d4 v = 0; exact Or.inl ⟨hv, h0⟩; exact Or.inr ⟨hv, by omega⟩
              have hd : Disjoint ((ctx.P \ ctx.F).filter fun v => ctx.d4 v = 0) ((ctx.P \ ctx.F).filter fun v => ctx.d4 v = 1) :=
                disjoint_left.mpr fun v h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
              rw [← card_union_of_disjoint hd, hu]
            rw [card_sdiff_of_subset ctx.hFsub] at hsum_c; omega
          omega
        · -- a_H = 2: all 3 Light colors have w = 4, |A cL| = 3 (sum_L |A| = 9), sum_H |A| <= 4!
          have haH_2 : ∑ c ∈ ctx.Heavy, ctx.a c = 2 := by omega
          by_cases hF3 : 3 ≤ ctx.F.card
          · -- F = 3, |P \ F| = 3 => A c0 = P \ F, ALL 3 Light colors have A cL = A c0 => every v ∈ A c0 has need >= 3!
            -- Since |W0 ∩ P| <= 1, at least 2 vertices of A c0 have d4 = 1 => d2 = 9, need = 4 => sum_{A c0} need >= 11!
            -- Plus need s >= 3 => sum_P need >= 14 > 13!
            have hF3eq : ctx.F.card = 3 := by omega
            have hA0_3 : (ctx.A c0).card = 3 := by omega
            have hA0_eq : ctx.A c0 = ctx.P \ ctx.F :=
              eq_of_subset_of_card_le (subset_sdiff.mpr ⟨ctx.hAsub c0, hA0_disjF⟩)
                (by rw [card_sdiff_of_subset ctx.hFsub]; omega)
            have hall_AcL : ∀ cL ∈ ctx.Light, ctx.A cL = ctx.A c0 := fun cL hcL => by
              have hW7 := hUL7 cL (mem_inter.mpr ⟨hL_sub_U cL hcL, hcL⟩)
              have hsub : ctx.A cL ⊆ ctx.A c0 := fun v hv =>
                hA0_eq.symm ▸ mem_sdiff.mpr ⟨ctx.hAsub cL hv, fun hvF => hUL_disjF cL (mem_inter.mpr ⟨hL_sub_U cL hcL, hcL⟩) v hvF hv⟩
              have hge3 : 3 ≤ (ctx.A cL).card := by have := (mem_filter.mp hcL).2; dsimp only [W] at hW7; omega
              exact eq_of_subset_of_card_le hsub (by omega)
            have hA0_W0_le1 : (ctx.A c0 |>.filter fun v => ctx.d4 v = 0).card ≤ 1 :=
              (card_le_card fun v hv => mem_filter.mpr ⟨ctx.hAsub c0 (mem_filter.mp hv).1, (mem_filter.mp hv).2⟩).trans hW0_le1
            have hsum_A0_11 : 11 ≤ ∑ v ∈ ctx.A c0, ctx.need v := by
              have hu : (ctx.A c0 |>.filter fun v => ctx.d4 v = 0) ∪ (ctx.A c0 |>.filter fun v => ctx.d4 v = 1) = ctx.A c0 := by
                ext v; simp only [mem_union, mem_filter]; constructor
                · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
                · intro hv; have := ctx.P_q_le3 (ctx.hAsub c0 hv); by_cases h0 : ctx.d4 v = 0; exact Or.inl ⟨hv, h0⟩; exact Or.inr ⟨hv, by omega⟩
              have hd : Disjoint (ctx.A c0 |>.filter fun v => ctx.d4 v = 0) (ctx.A c0 |>.filter fun v => ctx.d4 v = 1) :=
                disjoint_left.mpr fun v h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
              have hsp : ∑ v ∈ ctx.A c0, ctx.need v =
                  ∑ v ∈ ctx.A c0 |>.filter (fun v => ctx.d4 v = 0), ctx.need v +
                  ∑ v ∈ ctx.A c0 |>.filter (fun v => ctx.d4 v = 1), ctx.need v := by
                conv_lhs => rw [← hu]
                exact sum_union hd
              have hsc : (ctx.A c0 |>.filter fun v => ctx.d4 v = 0).card + (ctx.A c0 |>.filter fun v => ctx.d4 v = 1).card = 3 := by
                rw [← card_union_of_disjoint hd, hu, hA0_3]
              have hA0_nd3 : ∀ v ∈ ctx.A c0, 3 ≤ ctx.need v := fun v hv => by
                rw [← ctx.hAdeg v (ctx.hAsub c0 hv)]
                have hsub : ctx.Light ⊆ univ.filter fun c : Fin 7 => v ∈ ctx.A c := fun cL hcL =>
                  mem_filter.mpr ⟨mem_univ cL, (hall_AcL cL hcL).symm ▸ hv⟩
                have := card_le_card hsub; omega
              have h0ge : 3 * (ctx.A c0 |>.filter fun v => ctx.d4 v = 0).card ≤
                  ∑ v ∈ ctx.A c0 |>.filter (fun v => ctx.d4 v = 0), ctx.need v := by
                calc _ = ∑ _v ∈ ctx.A c0 |>.filter (fun v => ctx.d4 v = 0), 3 := by simp [mul_comm]
                  _ ≤ _ := sum_le_sum fun v hv => hA0_nd3 v (mem_filter.mp hv).1
              have h1ge : 4 * (ctx.A c0 |>.filter fun v => ctx.d4 v = 1).card ≤
                  ∑ v ∈ ctx.A c0 |>.filter (fun v => ctx.d4 v = 1), ctx.need v := by
                calc _ = ∑ _v ∈ ctx.A c0 |>.filter (fun v => ctx.d4 v = 1), 4 := by simp [mul_comm]
                  _ ≤ _ := sum_le_sum fun v hv => by
                    have hvA := (mem_filter.mp hv).1; have hvd4 := (mem_filter.mp hv).2
                    have hnd3 := hA0_nd3 v hvA
                    have hnd := ctx.hneed_def v; rw [if_pos (ctx.hAsub c0 hvA), if_neg (hst0 v hvA).2.1] at hnd
                    change ctx.need v = ctx.d2 v - 5 at hnd
                    have := ctx.deg12 v; omega
              omega
            rw [← hA0_eq] at hneed_sp; omega
          · -- F = 2, |P \ F| = 4: EVERY v ∈ P \ F is in some Light A cL => v ∉ S cL' for all Light cL'!
            -- And |(P \ F) ∩ W1| >= 3 => heavy_a_le2_F_lb gives 3 <= F.card, contradicting F = 2!
            have hF2eq : ctx.F.card = 2 := by omega
            have hPF4 : (ctx.P \ ctx.F).card = 4 := by rw [card_sdiff_of_subset ctx.hFsub]; omega
            have hPF_H_le1 : ∑ v ∈ ctx.P \ ctx.F, (ctx.Heavy.filter fun cH => v ∈ ctx.A cH).card ≤ 1 := by omega
            have hPF_in_L : ∀ v ∈ ctx.P \ ctx.F, ∃ cL ∈ ctx.Light, v ∈ ctx.A cL := fun v hv => by
              by_contra hnone; push Not at hnone
              -- Then Light colors ONLY cover (P \ F).erase v (size 3), while sum_L |A| = 9!
              -- So EVERY x ∈ (P \ F).erase v is in ALL 3 Light colors => need x >= 3!
              -- And v ∈ P \ F has need v >= 1 (since d2 v >= 6), so v is in 1 Heavy color => NO x ∈ (P \ F).erase v is in Heavy!
              -- Therefore EVERY x ∈ (P \ F).erase v has need x = 3 => d2 x = 8 => d4 x = 0 (3 vertices in W0!), contradicts |W0 ∩ P| <= 1!
              have hv_nd1 : 1 ≤ ctx.need v := by
                have hnd := ctx.hneed_def v; rw [if_pos (mem_sdiff.mp hv).1, if_neg (mem_sdiff.mp hv).2] at hnd
                change ctx.need v = ctx.d2 v - 5 at hnd; have := ctx.P_d2_ge6 (mem_sdiff.mp hv).1; omega
              have hv_H1 : 1 ≤ (ctx.Heavy.filter fun cH => v ∈ ctx.A cH).card := by
                have hu : ctx.Light ∪ ctx.Heavy = univ := by
                  ext c; simp only [Light, Heavy, mem_union, mem_filter, mem_univ, true_and, iff_true]; exact ctx.hw_split c
                have hd : Disjoint ctx.Light ctx.Heavy := disjoint_left.mpr fun c h1 h2 => by
                  have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
                have hsp : (ctx.Light.filter fun c => v ∈ ctx.A c).card + (ctx.Heavy.filter fun c => v ∈ ctx.A c).card = ctx.need v := by
                  rw [← card_union_of_disjoint (disjoint_left.mpr fun c h1 h2 => disjoint_left.mp hd (mem_filter.mp h1).1 (mem_filter.mp h2).1),
                      ← filter_union, hu, ctx.hAdeg v (mem_sdiff.mp hv).1]
                have h0 : (ctx.Light.filter fun c => v ∈ ctx.A c).card = 0 := by
                  rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro c hc
                  exact hnone c (mem_filter.mp hc).1 (mem_filter.mp hc).2
                omega
              -- Every cL ∈ Light has A cL ⊆ (P \ F).erase v (size 3) and |A cL| >= 3 => A cL = (P \ F).erase v!
              have her3 : ((ctx.P \ ctx.F).erase v).card = 3 := by rw [card_erase_of_mem hv, hPF4]
              have hall_er : ∀ cL ∈ ctx.Light, ctx.A cL = (ctx.P \ ctx.F).erase v := fun cL hcL => by
                have hW7 := hUL7 cL (mem_inter.mpr ⟨hL_sub_U cL hcL, hcL⟩)
                have hsub : ctx.A cL ⊆ (ctx.P \ ctx.F).erase v := fun x hx =>
                  mem_erase.mpr ⟨fun h => hnone cL hcL (h ▸ hx),
                    mem_sdiff.mpr ⟨ctx.hAsub cL hx, fun hxF => hUL_disjF cL (mem_inter.mpr ⟨hL_sub_U cL hcL, hcL⟩) x hxF hx⟩⟩
                have hge3 : 3 ≤ (ctx.A cL).card := by have := (mem_filter.mp hcL).2; dsimp only [W] at hW7; omega
                exact eq_of_subset_of_card_le hsub (by omega)
              -- Every x ∈ (P \ F).erase v has HeavyA x = 0 and LightA x = 3 => need x = 3 => d4 x = 0!
              have her_W0 : (ctx.P \ ctx.F).erase v ⊆ ctx.P.filter fun x => ctx.d4 x = 0 := fun x hx => by
                have hxPF := mem_of_mem_erase hx; have hxne := (mem_erase.mp hx).1
                have hH0 : (ctx.Heavy.filter fun cH => x ∈ ctx.A cH).card = 0 := by
                  have hsp := add_sum_erase (ctx.P \ ctx.F) (fun y => (ctx.Heavy.filter fun cH => y ∈ ctx.A cH).card) hv
                  have hle := single_le_sum (f := fun y => (ctx.Heavy.filter fun cH => y ∈ ctx.A cH).card) (fun _ _ => Nat.zero_le _) hx
                  omega
                have hu : ctx.Light ∪ ctx.Heavy = univ := by
                  ext c; simp only [Light, Heavy, mem_union, mem_filter, mem_univ, true_and, iff_true]; exact ctx.hw_split c
                have hd : Disjoint ctx.Light ctx.Heavy := disjoint_left.mpr fun c h1 h2 => by
                  have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
                have hsp : (ctx.Light.filter fun c => x ∈ ctx.A c).card + (ctx.Heavy.filter fun c => x ∈ ctx.A c).card = ctx.need x := by
                  rw [← card_union_of_disjoint (disjoint_left.mpr fun c h1 h2 => disjoint_left.mp hd (mem_filter.mp h1).1 (mem_filter.mp h2).1),
                      ← filter_union, hu, ctx.hAdeg x (mem_sdiff.mp hxPF).1]
                have hL_eq : ctx.Light.filter (fun c => x ∈ ctx.A c) = ctx.Light :=
                  filter_true_of_mem fun cL hcL => (hall_er cL hcL).symm ▸ hx
                rw [hL_eq, hL3, hH0] at hsp
                have hnd := ctx.hneed_def x; rw [if_pos (mem_sdiff.mp hxPF).1, if_neg (mem_sdiff.mp hxPF).2] at hnd
                change ctx.need x = ctx.d2 x - 5 at hnd
                have := ctx.deg12 x
                exact mem_filter.mpr ⟨(mem_sdiff.mp hxPF).1, by omega⟩
              have := card_le_card her_W0; omega
            -- Hence EVERY v ∈ P \ F satisfies v ∉ S cL' for all Light cL'!
            have hPF_notSL : ∀ v ∈ ctx.P \ ctx.F, ∀ cL' ∈ ctx.Light, v ∉ ctx.S cL' := fun v hv cL' hcL' hvS => by
              obtain ⟨cL, hcL, hvAcL⟩ := hPF_in_L v hv
              by_cases hEq : cL' = cL
              · exact (ctx.hAval cL v hvAcL).1 (hEq ▸ hvS)
              · have hcLU := hL_sub_U cL hcL
                have hstL := ctx.stuck_W7_char hcLU (hUL7 cL (mem_inter.mpr ⟨hcLU, hcL⟩)) (hno cL hcLU) v hvAcL
                have h1 : 1 ≤ (univ.filter fun c' : Fin 7 => c' ≠ cL ∧ v ∈ ctx.S c' ∧
                    (ctx.w c' ≤ 4 ∨ ∃ A : ↑ctx.L3, ctx.c3 A = c' ∧ v ∈ A.1 ∧ ctx.w cL + A.1.card < ctx.w c')).card :=
                  card_pos.mpr ⟨cL', mem_filter.mpr ⟨mem_univ cL', hEq, hvS, Or.inl (mem_filter.mp hcL').2⟩⟩
                have hHb := ctx.Hbonus_ge_light_and_heavy v cL; omega
            -- And |(P \ F) ∩ W1| >= 3!
            have hPF_W1_ge3 : 3 ≤ ((ctx.P \ ctx.F).filter fun v => ctx.d4 v = 1).card := by
              have hu : ((ctx.P \ ctx.F).filter fun v => ctx.d4 v = 0) ∪ ((ctx.P \ ctx.F).filter fun v => ctx.d4 v = 1) = ctx.P \ ctx.F := by
                ext v; simp only [mem_union, mem_filter]; constructor
                · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
                · intro hv; have := ctx.P_q_le3 (mem_sdiff.mp hv).1; by_cases h0 : ctx.d4 v = 0; exact Or.inl ⟨hv, h0⟩; exact Or.inr ⟨hv, by omega⟩
              have hd : Disjoint ((ctx.P \ ctx.F).filter fun v => ctx.d4 v = 0) ((ctx.P \ ctx.F).filter fun v => ctx.d4 v = 1) :=
                disjoint_left.mpr fun v h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
              have hW0_PF : ((ctx.P \ ctx.F).filter fun v => ctx.d4 v = 0).card ≤ 1 :=
                (card_le_card fun v hv => mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp hv).1).1, (mem_filter.mp hv).2⟩).trans hW0_le1
              have := card_union_of_disjoint hd; rw [hu, hPF4] at this; omega
            have hF3 := ctx.heavy_a_le2_F_lb sdiff_subset disjoint_sdiff_self_left hPF_notSL haH_2 hPF_W1_ge3
            omega

-- ============================================================================
-- Section 4: peel_WL_eq8_K1 (n3 = 6, 4 <= P.card <= 6)
-- ============================================================================
set_option maxHeartbeats 1200000 in
lemma peel_WL_eq8_K1 (ctx : CtxH2) {U : Finset (Fin 7)} (hUsub : U ⊆ ctx.Active)
    (hP4 : 4 ≤ ctx.P.card) (hno : ∀ c ∈ U, ¬ ctx.CanLast U c)
    {c0 : Fin 7} (hc0U : c0 ∈ U) (hc0L : c0 ∈ ctx.Light) (hW0_8 : ctx.W c0 = 8)
    {cLow : Fin 7} (hcLowU : cLow ∉ U) (hcLowL : cLow ∈ ctx.Light) (hWLow6 : ctx.W cLow ≤ 6) : False := by
  have hw0_4 : ctx.w c0 ≤ 4 := (mem_filter.mp hc0L).2
  have hwLow_4 : ctx.w cLow ≤ 4 := (mem_filter.mp hcLowL).2
  have hA0_ge4 : 4 ≤ (ctx.A c0).card := by dsimp only [W] at hW0_8; omega
  have hF2 : 2 ≤ ctx.F.card := ctx.hF_ge2 hP4
  have hP6 := ctx.hP_le6
  -- Double bonus from cLow gives 1 <= Hbonus v c0 + saved U v for all v in A c0,
  -- so score U c0 v >= |A c0| - 1 for all v in A c0!
  -- Since c0 fails Hall, EVERY v in A c0 has v ∉ F and Hbonus v c0 + saved U v = 1!
  have hst0 : ∀ v ∈ ctx.A c0, v ∉ ctx.F ∧ ctx.Hbonus v c0 + ctx.saved U v = 1 := by
    have hdb : ∀ v ∈ ctx.A c0, 1 ≤ ctx.Hbonus v c0 + ctx.saved U v := fun v hvA => by
      have h1 : 1 ≤ (univ.filter fun c' : Fin 7 => c' ∉ U ∧ ctx.w c' ≤ 4 ∧
          (ctx.W c' + 2 ≤ ctx.W c0 ∨ (6 ≤ ctx.w c0 ∧ ctx.W c' + 1 ≤ ctx.W c0))).card :=
        card_pos.mpr ⟨cLow, mem_filter.mpr ⟨mem_univ cLow, hcLowU, hwLow_4, Or.inl (by omega)⟩⟩
      exact h1.trans (ctx.double_bonus_of_light_out hc0U hvA)
    have hall_ge : ∀ v ∈ ctx.A c0, (ctx.A c0).card - 1 ≤ ctx.score U c0 v := fun v hvA => by
      have hms := ctx.master_score hc0U hvA; have := hdb v hvA; dsimp only [W] at hW0_8; omega
    have hall_eq : ∀ v ∈ ctx.A c0, ctx.score U c0 v = (ctx.A c0).card - 1 := by
      by_contra hex; push Not at hex
      obtain ⟨v0, hv0A, hv0ne⟩ := hex
      have hv0ge : (ctx.A c0).card ≤ ctx.score U c0 v0 := by have := hall_ge v0 hv0A; omega
      exact hno c0 hc0U (Or.inl fun b => by
        by_cases hbr : (ctx.A c0).card ≤ b
        · exact (card_le_card (filter_subset _ _)).trans hbr
        · by_cases hbe : b = (ctx.A c0).card - 1
          · have hsub : (ctx.A c0).filter (fun v => ctx.score U c0 v ≤ b) ⊆ (ctx.A c0).erase v0 := fun v hv => by
              refine mem_erase.mpr ⟨fun h => ?_, (mem_filter.mp hv).1⟩
              subst h; have := (mem_filter.mp hv).2; omega
            have hc := card_le_card hsub; rw [card_erase_of_mem hv0A] at hc; omega
          · have h0 : ((ctx.A c0).filter fun v => ctx.score U c0 v ≤ b).card = 0 := by
              rw [card_eq_zero, eq_empty_iff_forall_notMem]
              intro v hv; have := hall_ge v (mem_filter.mp hv).1; have := (mem_filter.mp hv).2; omega
            omega)
    intro v hvA
    have hms := ctx.master_score hc0U hvA; have heq := hall_eq v hvA; have h1 := hdb v hvA
    dsimp only [W] at hW0_8
    have hvnF : v ∉ ctx.F := fun hvF => by rw [if_pos hvF] at hms; omega
    rw [if_neg hvnF] at hms; exact ⟨hvnF, by omega⟩
  have hA0_disjF : Disjoint (ctx.A c0) ctx.F := disjoint_left.mpr fun v hvA hvF => (hst0 v hvA).1 hvF
  have hA0F_le6 : (ctx.A c0).card + ctx.F.card ≤ ctx.P.card := by
    rw [← card_union_of_disjoint hA0_disjF]; exact card_le_card (union_subset (ctx.hAsub c0) ctx.hFsub)
  have hP6eq : ctx.P.card = 6 := by omega
  have hF2eq : ctx.F.card = 2 := by omega
  have hA0_4 : (ctx.A c0).card = 4 := by omega
  have hw0_4eq : ctx.w c0 = 4 := by dsimp only [W] at hW0_8; omega
  have hA0_eq : ctx.A c0 = ctx.P \ ctx.F :=
    eq_of_subset_of_card_le (subset_sdiff.mpr ⟨ctx.hAsub c0, hA0_disjF⟩) (by rw [card_sdiff_of_subset ctx.hFsub]; omega)
  have hsum51 := ctx.sumW_P5 (by omega)
  have hW0_2 := ctx.two_W0P_add_P_le9
  have hW0_le1 : (ctx.P.filter fun v => ctx.d4 v = 0).card ≤ 1 := by omega
  -- For EVERY v in A c0: v ∈ S cLow ∨ v ∈ A cLow!
  have hA0_subLow : ∀ v ∈ ctx.A c0, v ∈ ctx.S cLow ∨ v ∈ ctx.A cLow := fun v hvA => by
    by_contra hne; push Not at hne
    have hav := ctx.avail_light_ge2 (ctx.hAsub c0 hvA) hwLow_4 hne.1
    have hm := ctx.move1 hvA hne.1 hne.2 (by omega); omega
  -- Hence for v in A c0 and c' ∉ U with c' ≠ cLow: v ∉ A c'!
  have hA0_not_otherOut_A : ∀ v ∈ ctx.A c0, ∀ c' : Fin 7, c' ∉ U → c' ≠ cLow → v ∉ ctx.A c' := fun v hvA c' hc'U hne hvA' => by
    have hneLow0 : cLow ≠ c0 := fun h => hcLowU (h ▸ hc0U)
    rcases hA0_subLow v hvA with hvSLow | hvALow
    · have h1 : 1 ≤ (univ.filter fun x : Fin 7 => x ≠ c0 ∧ v ∈ ctx.S x ∧
          (ctx.w x ≤ 4 ∨ ∃ A : ↑ctx.L3, ctx.c3 A = x ∧ v ∈ A.1 ∧ ctx.w c0 + A.1.card < ctx.w x)).card :=
        card_pos.mpr ⟨cLow, mem_filter.mpr ⟨mem_univ cLow, hneLow0, hvSLow, Or.inl hwLow_4⟩⟩
      have hHb := ctx.Hbonus_ge_light_and_heavy v c0
      have hsav1 : 1 ≤ ctx.saved U v := card_pos.mpr ⟨c', mem_filter.mpr ⟨mem_univ c', hc'U, hvA'⟩⟩
      have := (hst0 v hvA).2; omega
    · have hsav2 : 2 ≤ ctx.saved U v := by
        have hsub : ({c', cLow} : Finset (Fin 7)) ⊆ univ.filter fun x : Fin 7 => x ∉ U ∧ v ∈ ctx.A x :=
          insert_subset (mem_filter.mpr ⟨mem_univ c', hc'U, hvA'⟩)
            (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ cLow, hcLowU, hvALow⟩))
        have := card_le_card hsub; rw [card_pair hne] at this; exact this
      have := (hst0 v hvA).2; omega
  -- Every cL ∈ Light \ {cLow} is in U AND has 8 <= W cL (and if s ∈ A cL then 9 <= W cL)!
  have hL_in_U : ∀ cL ∈ ctx.Light, cL ≠ cLow → cL ∈ U := fun cL hcL hne => by
    by_contra hcLU
    have hW7 : 7 ≤ ctx.W cL := by
      by_contra hlt
      obtain ⟨v0, hv0A⟩ := card_pos.mp (by omega : 0 < (ctx.A c0).card)
      have h2le : 2 ≤ (univ.filter fun c' : Fin 7 => c' ∉ U ∧ ctx.w c' ≤ 4 ∧
          (ctx.W c' + 2 ≤ ctx.W c0 ∨ (6 ≤ ctx.w c0 ∧ ctx.W c' + 1 ≤ ctx.W c0))).card := by
        have hsub : ({cL, cLow} : Finset (Fin 7)) ⊆ univ.filter fun c' : Fin 7 => c' ∉ U ∧ ctx.w c' ≤ 4 ∧
            (ctx.W c' + 2 ≤ ctx.W c0 ∨ (6 ≤ ctx.w c0 ∧ ctx.W c' + 1 ≤ ctx.W c0)) :=
          insert_subset (mem_filter.mpr ⟨mem_univ cL, hcLU, (mem_filter.mp hcL).2, Or.inl (by omega)⟩)
            (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ cLow, hcLowU, hwLow_4, Or.inl (by omega)⟩))
        have := card_le_card hsub; rw [card_pair hne] at this; exact this
      have hdb := ctx.double_bonus_of_light_out hc0U hv0A
      have := (hst0 v0 hv0A).2; omega
    have hsubF : ctx.A cL ⊆ ctx.F := fun x hxA => by
      by_contra hxnF
      exact hA0_not_otherOut_A x (hA0_eq.symm ▸ mem_sdiff.mpr ⟨ctx.hAsub cL hxA, hxnF⟩) cL hcLU hne hxA
    have := card_le_card hsubF; have := (mem_filter.mp hcL).2; dsimp only [W] at hW7; omega
  have hU_ge8 : ∀ c ∈ U, 8 ≤ ctx.W c := fun c hcU => by
    have h7 := ctx.W_ge_7_of_stuck hcU (hno c hcU)
    by_contra hlt
    have hW7 : ctx.W c = 7 := by omega
    obtain ⟨v, hvA⟩ := (mem_filter.mp (hUsub hcU)).2
    have hstc := ctx.stuck_W7_char hcU hW7 (hno c hcU) v hvA
    have hvA0 : v ∈ ctx.A c0 := hA0_eq.symm ▸ mem_sdiff.mpr ⟨ctx.hAsub c hvA, hstc.2.1⟩
    rcases hA0_subLow v hvA0 with hvSLow | hvALow
    · have hne : cLow ≠ c := fun h => hcLowU (h ▸ hcU)
      have h1 : 1 ≤ (univ.filter fun x : Fin 7 => x ≠ c ∧ v ∈ ctx.S x ∧
          (ctx.w x ≤ 4 ∨ ∃ A : ↑ctx.L3, ctx.c3 A = x ∧ v ∈ A.1 ∧ ctx.w c + A.1.card < ctx.w x)).card :=
        card_pos.mpr ⟨cLow, mem_filter.mpr ⟨mem_univ cLow, hne, hvSLow, Or.inl hwLow_4⟩⟩
      have hHb := ctx.Hbonus_ge_light_and_heavy v c; omega
    · have hsav1 : 1 ≤ ctx.saved U v := card_pos.mpr ⟨cLow, mem_filter.mpr ⟨mem_univ cLow, hcLowU, hvALow⟩⟩; omega
  -- If cL ∈ Light \ {cLow} has s ∈ A cL, then 9 <= W cL!
  have hL_s_ge9 : ∀ cL ∈ ctx.Light, cL ≠ cLow → ctx.s ∈ ctx.A cL → 9 ≤ ctx.W cL := fun cL hcL hne hsA => by
    have hcLU := hL_in_U cL hcL hne
    have h8 := hU_ge8 cL hcLU
    by_contra hlt
    have hW8 : ctx.W cL = 8 := by omega
    have hdb : ∀ v ∈ ctx.A cL, 1 ≤ ctx.Hbonus v cL + ctx.saved U v := fun v hvA => by
      have h1 : 1 ≤ (univ.filter fun c' : Fin 7 => c' ∉ U ∧ ctx.w c' ≤ 4 ∧
          (ctx.W c' + 2 ≤ ctx.W cL ∨ (6 ≤ ctx.w cL ∧ ctx.W c' + 1 ≤ ctx.W cL))).card :=
        card_pos.mpr ⟨cLow, mem_filter.mpr ⟨mem_univ cLow, hcLowU, hwLow_4, Or.inl (by omega)⟩⟩
      exact h1.trans (ctx.double_bonus_of_light_out hcLU hvA)
    have hall_ge : ∀ v ∈ ctx.A cL, (ctx.A cL).card - 1 ≤ ctx.score U cL v := fun v hvA => by
      have hms := ctx.master_score hcLU hvA; have := hdb v hvA; dsimp only [W] at hW8; omega
    have hs_ge : (ctx.A cL).card ≤ ctx.score U cL ctx.s := by
      have hms := ctx.master_score hcLU hsA; rw [if_pos ctx.hsF] at hms
      have := hdb ctx.s hsA; dsimp only [W] at hW8; omega
    exact hno cL hcLU (Or.inl fun b => by
      by_cases hbr : (ctx.A cL).card ≤ b
      · exact (card_le_card (filter_subset _ _)).trans hbr
      · by_cases hbe : b = (ctx.A cL).card - 1
        · have hsub : (ctx.A cL).filter (fun v => ctx.score U cL v ≤ b) ⊆ (ctx.A cL).erase ctx.s := fun v hv => by
            refine mem_erase.mpr ⟨fun h => ?_, (mem_filter.mp hv).1⟩
            subst h; have := (mem_filter.mp hv).2; omega
          have hc := card_le_card hsub; rw [card_erase_of_mem hsA] at hc; omega
        · have h0 : ((ctx.A cL).filter fun v => ctx.score U cL v ≤ b).card = 0 := by
            rw [card_eq_zero, eq_empty_iff_forall_notMem]
            intro v hv; have := hall_ge v (mem_filter.mp hv).1; have := (mem_filter.mp hv).2; omega
          omega)
  -- Now inspect cLow's block B_low = S cLow!
  obtain ⟨BLow, hBLow_eq⟩ := card_eq_one.mp (ctx.hlight_sing cLow hwLow_4)
  have hSLow_eq : ctx.S cLow = BLow.1 := by rw [ctx.hS_def cLow, hBLow_eq, singleton_biUnion]
  have hFneP : ctx.F.card ≠ ctx.P.card := by omega
  -- First rule out w cLow = 4: |BLow ∩ A c0| <= 1 (else hF_blk gives F >= 3), so |A cLow ∩ A c0| >= 3 => W cLow >= 7!
  have hwLow_3 : ctx.w cLow = 3 := by
    by_contra hne
    have hw4eq : ctx.w cLow = 4 := by have := ctx.hw_ge3 cLow; omega
    have hB4 : BLow.1.card = 4 := by rw [ctx.hw_def cLow, hSLow_eq] at hw4eq; exact hw4eq
    have hS_le1 : (ctx.A c0 ∩ ctx.S cLow).card ≤ 1 := by
      by_contra h2
      have hsub : ctx.A c0 ∩ ctx.S cLow ⊆ BLow.1 ∩ ctx.P := fun x hx =>
        mem_inter.mpr ⟨hSLow_eq ▸ (mem_inter.mp hx).2, ctx.hAsub c0 (mem_inter.mp hx).1⟩
      have hle := card_le_card hsub
      rcases ctx.hF_blk BLow.1 (mem_filter.mpr ⟨(mem_filter.mp BLow.2).1, hB4⟩) (by omega) with heq | hge
      · exact hFneP heq
      · omega
    have hA_ge3 : 3 ≤ (ctx.A c0 ∩ ctx.A cLow).card := by
      have hcov : ctx.A c0 ⊆ (ctx.A c0 ∩ ctx.S cLow) ∪ (ctx.A c0 ∩ ctx.A cLow) := fun v hv => by
        rcases hA0_subLow v hv with hS | hA
        · exact mem_union_left _ (mem_inter.mpr ⟨hv, hS⟩)
        · exact mem_union_right _ (mem_inter.mpr ⟨hv, hA⟩)
      have := (card_le_card hcov).trans (card_union_le _ _); omega
    have hAcL3 : 3 ≤ (ctx.A cLow).card := hA_ge3.trans (card_le_card inter_subset_right)
    dsimp only [W] at hWLow6; omega
  -- So w cLow = 3 (a cLow = 0, BLow is a 3-block)!
  have haLow_0 : ctx.a cLow = 0 := by have := ctx.hw_ab cLow; omega
  -- Let P2 := {v in P : 2 <= 2*d4 v + d3 v}. By hF_blk3, |BLow ∩ P2| <= 1!
  let P2 := ctx.P.filter fun v => 2 ≤ 2 * ctx.d4 v + ctx.d3 v
  have hBP2_le1 : (BLow.1 ∩ P2).card ≤ 1 := by
    by_contra h2
    rcases ctx.hF_blk3 BLow.1 BLow.2 (by change 2 ≤ (BLow.1 ∩ P2).card; omega) with heq | hge
    · exact hFneP heq
    · change (BLow.1 ∩ P2).card + 1 ≤ ctx.F.card at hge; omega
  -- Every v ∈ A c0 ∩ S cLow has d3 v >= 1 (since BLow.1 is a 3-block containing v)!
  -- So if v ∈ A c0 ∩ S cLow has d4 v = 1 OR d3 v >= 2, then v ∈ BLow.1 ∩ P2!
  have hB3 : BLow.1.card = 3 := by rw [ctx.hw_def cLow, hSLow_eq] at hwLow_3; exact hwLow_3
  have hS_in_d3 : ∀ v ∈ ctx.A c0 ∩ ctx.S cLow, 1 ≤ ctx.d3 v := fun v hv =>
    card_pos.mpr ⟨BLow.1, mem_filter.mpr ⟨(mem_filter.mp BLow.2).1, hB3, hSLow_eq ▸ (mem_inter.mp hv).2⟩⟩
  -- Since |W0 ∩ P| <= 1 and |BLow ∩ P2| <= 1: |A c0 ∩ S cLow| <= 2!
  have hSLow_le2 : (ctx.A c0 ∩ ctx.S cLow).card ≤ 2 := by
    have hsub : ctx.A c0 ∩ ctx.S cLow ⊆ (BLow.1 ∩ P2) ∪ (ctx.P.filter fun v => ctx.d4 v = 0) := fun v hv => by
      have hvP := ctx.hAsub c0 (mem_inter.mp hv).1
      have hvB : v ∈ BLow.1 := hSLow_eq ▸ (mem_inter.mp hv).2
      have hd3 := hS_in_d3 v hv
      by_cases hd40 : ctx.d4 v = 0
      · exact mem_union_right _ (mem_filter.mpr ⟨hvP, hd40⟩)
      · exact mem_union_left _ (mem_inter.mpr ⟨hvB, mem_filter.mpr ⟨hvP, by omega⟩⟩)
    exact (card_le_card hsub).trans ((card_union_le _ _).trans (by omega))
  -- Therefore |A c0 ∩ A cLow| >= 2, so W cLow >= 5!
  have hALow_ge2 : 2 ≤ (ctx.A c0 ∩ ctx.A cLow).card := by
    have hcov : ctx.A c0 ⊆ (ctx.A c0 ∩ ctx.S cLow) ∪ (ctx.A c0 ∩ ctx.A cLow) := fun v hv => by
      rcases hA0_subLow v hv with hS | hA
      · exact mem_union_left _ (mem_inter.mpr ⟨hv, hS⟩)
      · exact mem_union_right _ (mem_inter.mpr ⟨hv, hA⟩)
    have := (card_le_card hcov).trans (card_union_le _ _); omega
  have hWLow_ge5 : 5 ≤ ctx.W cLow := by
    have h2 := hALow_ge2.trans (card_le_card inter_subset_right); dsimp only [W]; omega
  -- Universal sumW decomposition: sumW = W cLow + sum_{Light \ {cLow}} W + sum_H w + sum_H |A|!
  have hLH7 := ctx.light_add_heavy
  have hH_le4 := ctx.heavy_le4
  obtain ⟨hH_ge2, hH2_18, hH3_f, hH4_f⟩ := ctx.heavy_profile_6
  -- Count s in Light.erase cLow vs Heavy vs cLow (with NO double counting!):
  have hsum_ge_base : 8 * (ctx.Light.card - 1) + ctx.W cLow + (∑ c ∈ ctx.Heavy, ctx.w c) +
      (if ctx.s ∈ ctx.A cLow then ctx.need ctx.s - 1 else ctx.need ctx.s) ≤ ∑ c : Fin 7, ctx.W c := by
    have hu : ctx.Light ∪ ctx.Heavy = univ := by
      ext c; simp only [Light, Heavy, mem_union, mem_filter, mem_univ, true_and, iff_true]; exact ctx.hw_split c
    have hd : Disjoint ctx.Light ctx.Heavy := disjoint_left.mpr fun c h1 h2 => by
      have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    have hspW : ∑ c : Fin 7, ctx.W c =
        ctx.W cLow + (∑ cL ∈ ctx.Light.erase cLow, ctx.W cL) + (∑ cH ∈ ctx.Heavy, ctx.w cH) + ∑ cH ∈ ctx.Heavy, (ctx.A cH).card := by
      conv_lhs => rw [← hu]
      rw [sum_union hd, ← add_sum_erase ctx.Light ctx.W hcLowL]
      have hHsp : ∑ cH ∈ ctx.Heavy, ctx.W cH = ∑ cH ∈ ctx.Heavy, ctx.w cH + ∑ cH ∈ ctx.Heavy, (ctx.A cH).card := by
        dsimp only [W]; exact sum_add_distrib
      omega
    have hL_lb : 8 * (ctx.Light.card - 1) + ((ctx.Light.erase cLow).filter fun cL => ctx.s ∈ ctx.A cL).card ≤
        ∑ cL ∈ ctx.Light.erase cLow, ctx.W cL := by
      have hpt : ∀ cL ∈ ctx.Light.erase cLow, 8 + (if ctx.s ∈ ctx.A cL then 1 else 0) ≤ ctx.W cL := fun cL hcL => by
        have hcLm := mem_of_mem_erase hcL; have hne := (mem_erase.mp hcL).1
        split_ifs with hsA
        · exact hL_s_ge9 cL hcLm hne hsA
        · exact hU_ge8 cL (hL_in_U cL hcLm hne)
      have hsum := sum_le_sum hpt
      rw [sum_add_distrib, sum_const, smul_eq_mul, card_erase_of_mem hcLowL, sum_boole, Nat.cast_id] at hsum
      omega
    have hH_lb : (ctx.Heavy.filter fun cH => ctx.s ∈ ctx.A cH).card ≤ ∑ cH ∈ ctx.Heavy, (ctx.A cH).card := by
      calc _ = ∑ cH ∈ ctx.Heavy, (if ctx.s ∈ ctx.A cH then 1 else 0) := by rw [sum_boole, Nat.cast_id]
        _ ≤ _ := sum_le_sum fun cH _ => by split_ifs with h; exact card_pos.mpr ⟨ctx.s, h⟩; omega
    have hs_sp : (if ctx.s ∈ ctx.A cLow then 1 else 0) +
        ((ctx.Light.erase cLow).filter fun cL => ctx.s ∈ ctx.A cL).card +
        (ctx.Heavy.filter fun cH => ctx.s ∈ ctx.A cH).card = ctx.need ctx.s := by
      have h1 : (ctx.Light.filter fun cL => ctx.s ∈ ctx.A cL).card =
          (if ctx.s ∈ ctx.A cLow then 1 else 0) + ((ctx.Light.erase cLow).filter fun cL => ctx.s ∈ ctx.A cL).card := by
        calc (ctx.Light.filter fun cL => ctx.s ∈ ctx.A cL).card
            = ∑ cL ∈ ctx.Light, (if ctx.s ∈ ctx.A cL then 1 else 0) := by rw [sum_boole, Nat.cast_id]
          _ = (if ctx.s ∈ ctx.A cLow then 1 else 0) + ∑ cL ∈ ctx.Light.erase cLow, (if ctx.s ∈ ctx.A cL then 1 else 0) :=
              (add_sum_erase ctx.Light (fun cL => if ctx.s ∈ ctx.A cL then 1 else 0) hcLowL).symm
          _ = _ := by rw [sum_boole, Nat.cast_id]
      have hdisj : Disjoint (ctx.Light.filter fun c => ctx.s ∈ ctx.A c) (ctx.Heavy.filter fun c => ctx.s ∈ ctx.A c) :=
        disjoint_left.mpr fun c h1 h2 => disjoint_left.mp hd (mem_filter.mp h1).1 (mem_filter.mp h2).1
      have htot : (ctx.Light.filter fun c => ctx.s ∈ ctx.A c).card + (ctx.Heavy.filter fun c => ctx.s ∈ ctx.A c).card = ctx.need ctx.s := by
        rw [← card_union_of_disjoint hdisj, ← filter_union, hu, ctx.hAdeg ctx.s (ctx.hFsub ctx.hsF)]
      omega
    split_ifs at hs_sp ⊢ <;> omega
  -- If s ∈ A cLow, then |A cLow| >= |A c0 ∩ A cLow| + 1 => W cLow >= 6!
  have hs_WLow : ctx.s ∈ ctx.A cLow → ctx.W cLow = 6 := fun hsAL => by
    have hnot : ctx.s ∉ ctx.A c0 ∩ ctx.A cLow := fun h => (hst0 ctx.s (mem_inter.mp h).1).1 ctx.hsF
    have hsub : insert ctx.s (ctx.A c0 ∩ ctx.A cLow) ⊆ ctx.A cLow := insert_subset hsAL inter_subset_right
    have hc := card_le_card hsub; rw [card_insert_of_notMem hnot] at hc
    dsimp only [W] at hWLow6 ⊢; omega
  -- Check need s >= 1 (since |A c0 ∩ W1| >= 3 => some v ∈ A c0 has d4 v = 1 => d2 v >= 7 => d2 s >= 7 => need s >= 1)!
  have hns_ge1 : 1 ≤ ctx.need ctx.s := by
    have hA0_W1_ge3 : 3 ≤ (ctx.A c0 |>.filter fun v => ctx.d4 v = 1).card := by
      have hu : (ctx.A c0 |>.filter fun v => ctx.d4 v = 0) ∪ (ctx.A c0 |>.filter fun v => ctx.d4 v = 1) = ctx.A c0 := by
        ext v; simp only [mem_union, mem_filter]; constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro hv; have := ctx.P_q_le3 (ctx.hAsub c0 hv); by_cases h0 : ctx.d4 v = 0; exact Or.inl ⟨hv, h0⟩; exact Or.inr ⟨hv, by omega⟩
      have hd : Disjoint (ctx.A c0 |>.filter fun v => ctx.d4 v = 0) (ctx.A c0 |>.filter fun v => ctx.d4 v = 1) :=
        disjoint_left.mpr fun v h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
      have h0le : (ctx.A c0 |>.filter fun v => ctx.d4 v = 0).card ≤ 1 :=
        (card_le_card fun v hv => mem_filter.mpr ⟨ctx.hAsub c0 (mem_filter.mp hv).1, (mem_filter.mp hv).2⟩).trans hW0_le1
      have := card_union_of_disjoint hd; rw [hu, hA0_4] at this; omega
    obtain ⟨v1, hv1⟩ := card_pos.mp (by omega : 0 < (ctx.A c0 |>.filter fun v => ctx.d4 v = 1).card)
    have hv1A := (mem_filter.mp hv1).1; have hv1_d4 := (mem_filter.mp hv1).2
    have hd2v1 : 7 ≤ ctx.d2 v1 := by have := ctx.deg12 v1; have := ctx.P_q_le3 (ctx.hAsub c0 hv1A); omega
    have hds7 : 7 ≤ ctx.d2 ctx.s := by have := ctx.hsmax v1 (ctx.hAsub c0 hv1A); change ctx.d2 v1 ≤ ctx.d2 ctx.s at this; omega
    have hnd := ctx.hneed_def ctx.s; rw [if_pos (ctx.hFsub ctx.hsF), if_pos ctx.hsF] at hnd
    change ctx.need ctx.s = ctx.d2 ctx.s - 6 at hnd; omega
  -- Split on Heavy.card ∈ {2, 3, 4}!
  by_cases hH2 : ctx.Heavy.card = 2
  · have hH18 := hH2_18 hH2; split_ifs at hsum_ge_base <;> omega
  · by_cases hH3 : ctx.Heavy.card = 3
    · -- Heavy = 3, Light = 4: 24 + W cLow + 22 + need s (or -1 if s in A cLow & W=6) = 51 + need s >= 52 > 51!
      obtain ⟨hHsum, haH1⟩ := hH3_f hH3
      by_cases hsAL : ctx.s ∈ ctx.A cLow
      · have := hs_WLow hsAL; rw [if_pos hsAL] at hsum_ge_base; omega
      · rw [if_neg hsAL] at hsum_ge_base; omega
    · -- Heavy = 4, Light = 3! Note a_H >= 3 (since a cLow = 0, a c0 = 1, third Light has a <= 1 => a_L <= 2)!
      have hH4 : ctx.Heavy.card = 4 := by omega
      have hL3 : ctx.Light.card = 3 := by omega
      obtain ⟨hHsum, haH2, _⟩ := hH4_f hH4
      have haH_ge3 : 3 ≤ ∑ c ∈ ctx.Heavy, ctx.a c := by
        have haL_le2 : ∑ cL ∈ ctx.Light, ctx.a cL ≤ 2 := by
          have hsp := add_sum_erase ctx.Light ctx.a hcLowL
          have her : ∑ cL ∈ ctx.Light.erase cLow, ctx.a cL ≤ (ctx.Light.erase cLow).card := by
            calc _ ≤ ∑ _cL ∈ ctx.Light.erase cLow, 1 := sum_le_sum fun cL hcL => by
                  have := ctx.hlight_sing cL (mem_filter.mp (mem_of_mem_erase hcL)).2; have := ctx.hcnt_ab cL; omega
              _ = _ := by simp
          rw [card_erase_of_mem hcLowL, hL3] at her; omega
        have hu : ctx.Light ∪ ctx.Heavy = univ := by
          ext c; simp only [Light, Heavy, mem_union, mem_filter, mem_univ, true_and, iff_true]; exact ctx.hw_split c
        have hd : Disjoint ctx.Light ctx.Heavy := disjoint_left.mpr fun c h1 h2 => by
          have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
        have ha_sp : ∑ cL ∈ ctx.Light, ctx.a cL + ∑ cH ∈ ctx.Heavy, ctx.a cH = 5 := by
          rw [← sum_union hd, hu]; exact ctx.hsum_a
        omega
      -- Now split on |A c0 ∩ S cLow| = 2 vs <= 1!
      by_cases hS2 : (ctx.A c0 ∩ ctx.S cLow).card = 2
      · -- Some x1 ∈ A c0 ∩ S cLow has d4 x1 = 0, d3 x1 = 1 => d2 x1 = 10, need x1 = 5, d2 s >= 10, need s >= 4!
        have hex_x1 : ∃ x1 ∈ ctx.A c0 ∩ ctx.S cLow, x1 ∉ BLow.1 ∩ P2 := by
          by_contra hall; push Not at hall
          have hsub : ctx.A c0 ∩ ctx.S cLow ⊆ BLow.1 ∩ P2 := hall
          have := card_le_card hsub; omega
        obtain ⟨x1, hx1, hx1nP2⟩ := hex_x1
        have hx1A0 := (mem_inter.mp hx1).1; have hx1SL := (mem_inter.mp hx1).2
        have hx1B : x1 ∈ BLow.1 := hSLow_eq ▸ hx1SL
        have hx1_d3_ge1 := hS_in_d3 x1 hx1
        have hx1_q1 : 2 * ctx.d4 x1 + ctx.d3 x1 ≤ 1 := by
          by_contra h2; exact hx1nP2 (mem_inter.mpr ⟨hx1B, mem_filter.mpr ⟨ctx.hAsub c0 hx1A0, by omega⟩⟩)
        have hx1_d2 : ctx.d2 x1 = 10 := by have := ctx.deg12 x1; omega
        have hx1_nd5 : ctx.need x1 = 5 := by
          have hnd := ctx.hneed_def x1; rw [if_pos (ctx.hAsub c0 hx1A0), if_neg (hst0 x1 hx1A0).1] at hnd
          change ctx.need x1 = ctx.d2 x1 - 5 at hnd; omega
        have hds10 : 10 ≤ ctx.d2 ctx.s := by
          have := ctx.hsmax x1 (ctx.hAsub c0 hx1A0); change ctx.d2 x1 ≤ ctx.d2 ctx.s at this; omega
        have hns4 : 4 ≤ ctx.need ctx.s := by
          have hnd := ctx.hneed_def ctx.s; rw [if_pos (ctx.hFsub ctx.hsF), if_pos ctx.hsF] at hnd
          change ctx.need ctx.s = ctx.d2 ctx.s - 6 at hnd; omega
        -- Wait: 16 + W cLow + 27 + (need s - [s in A cLow]) >= 16 + 5 + 27 + 4 = 52 > 51!!
        -- Check BOTH s ∈ A cLow (W cLow = 6, need s - 1 >= 3 => 16 + 6 + 27 + 3 = 52!) AND s ∉ A cLow (16 + 5 + 27 + 4 = 52!)!
        by_cases hsAL : ctx.s ∈ ctx.A cLow
        · have := hs_WLow hsAL; rw [if_pos hsAL] at hsum_ge_base; omega
        · rw [if_neg hsAL] at hsum_ge_base; omega
      · -- |A c0 ∩ S cLow| <= 1 => |A c0 ∩ A cLow| >= 3 => W cLow = 6 and s ∉ A cLow!
        have hALow_ge3 : 3 ≤ (ctx.A c0 ∩ ctx.A cLow).card := by
          have hcov : ctx.A c0 ⊆ (ctx.A c0 ∩ ctx.S cLow) ∪ (ctx.A c0 ∩ ctx.A cLow) := fun v hv => by
            rcases hA0_subLow v hv with hS | hA
            · exact mem_union_left _ (mem_inter.mpr ⟨hv, hS⟩)
            · exact mem_union_right _ (mem_inter.mpr ⟨hv, hA⟩)
          have := (card_le_card hcov).trans (card_union_le _ _); omega
        have hWLow_eq6 : ctx.W cLow = 6 := by
          have h3 := hALow_ge3.trans (card_le_card inter_subset_right); dsimp only [W] at hWLow6 ⊢; omega
        have hs_notALow : ctx.s ∉ ctx.A cLow := fun hsAL => by
          have hnot : ctx.s ∉ ctx.A c0 ∩ ctx.A cLow := fun h => (hst0 ctx.s (mem_inter.mp h).1).1 ctx.hsF
          have hc := card_le_card (insert_subset hsAL (inter_subset_right : ctx.A c0 ∩ ctx.A cLow ⊆ ctx.A cLow))
          rw [card_insert_of_notMem hnot] at hc; dsimp only [W] at hWLow6; omega
        rw [if_neg hs_notALow] at hsum_ge_base
        -- 16 + 6 + 27 + need s = 49 + need s <= 51 => need s <= 2 => d2 s <= 8!
        have hds_le8 : ctx.d2 ctx.s ≤ 8 := by
          have hnd := ctx.hneed_def ctx.s; rw [if_pos (ctx.hFsub ctx.hsF), if_pos ctx.hsF] at hnd
          change ctx.need ctx.s = ctx.d2 ctx.s - 6 at hnd; omega
        -- Get the 3rd Light color c1 ∈ Light \ {c0, cLow}!
        have hneLow0 : cLow ≠ c0 := fun h => hcLowU (h ▸ hc0U)
        obtain ⟨c1, hc1⟩ := card_pos.mp (by
          rw [card_erase_of_mem (mem_erase.mpr ⟨hneLow0.symm, hc0L⟩), card_erase_of_mem hcLowL, hL3]; omega :
          0 < ((ctx.Light.erase cLow).erase c0).card)
        have hne10 := (mem_erase.mp hc1).1
        have hne1Low := (mem_erase.mp (mem_of_mem_erase hc1)).1
        have hc1L := mem_of_mem_erase (mem_of_mem_erase hc1)
        have hc1U := hL_in_U c1 hc1L hne1Low
        have hW1_ge8 := hU_ge8 c1 hc1U
        -- Prove |A c0 ∩ A c1| >= 3! (If W c1 = 8, A c1 ∩ F = empty => A c1 = A c0; if W c1 >= 9, |A c1| >= 5 => |A c1 ∩ A c0| >= 3!)
        have hAc1_ge3 : 3 ≤ (ctx.A c0 ∩ ctx.A c1).card := by
          by_cases hW1_9 : 9 ≤ ctx.W c1
          · have h5 : 5 ≤ (ctx.A c1).card := by have := (mem_filter.mp hc1L).2; dsimp only [W] at hW1_9; omega
            have hu := card_union_add_card_inter (ctx.A c0) (ctx.A c1)
            have hle6 : (ctx.A c0 ∪ ctx.A c1).card ≤ 6 := (card_le_card (union_subset (ctx.hAsub c0) (ctx.hAsub c1))).trans (by omega)
            omega
          · have hW1_8 : ctx.W c1 = 8 := by omega
            have hdisj1F : Disjoint (ctx.A c1) ctx.F := disjoint_left.mpr fun f hfA hfF => by
              have hdb : ∀ v ∈ ctx.A c1, 1 ≤ ctx.Hbonus v c1 + ctx.saved U v := fun v hvA => by
                have h1 : 1 ≤ (univ.filter fun c' : Fin 7 => c' ∉ U ∧ ctx.w c' ≤ 4 ∧
                    (ctx.W c' + 2 ≤ ctx.W c1 ∨ (6 ≤ ctx.w c1 ∧ ctx.W c' + 1 ≤ ctx.W c1))).card :=
                  card_pos.mpr ⟨cLow, mem_filter.mpr ⟨mem_univ cLow, hcLowU, hwLow_4, Or.inl (by omega)⟩⟩
                exact h1.trans (ctx.double_bonus_of_light_out hc1U hvA)
              have hall_ge : ∀ v ∈ ctx.A c1, (ctx.A c1).card - 1 ≤ ctx.score U c1 v := fun v hvA => by
                have hms := ctx.master_score hc1U hvA; have := hdb v hvA; dsimp only [W] at hW1_8; omega
              have hf_ge : (ctx.A c1).card ≤ ctx.score U c1 f := by
                have hms := ctx.master_score hc1U hfA; rw [if_pos hfF] at hms
                have := hdb f hfA; dsimp only [W] at hW1_8; omega
              exact hno c1 hc1U (Or.inl fun b => by
                by_cases hbr : (ctx.A c1).card ≤ b
                · exact (card_le_card (filter_subset _ _)).trans hbr
                · by_cases hbe : b = (ctx.A c1).card - 1
                  · have hsub : (ctx.A c1).filter (fun v => ctx.score U c1 v ≤ b) ⊆ (ctx.A c1).erase f := fun v hv => by
                      refine mem_erase.mpr ⟨fun h => ?_, (mem_filter.mp hv).1⟩
                      subst h; have := (mem_filter.mp hv).2; omega
                    have hc := card_le_card hsub; rw [card_erase_of_mem hfA] at hc; omega
                  · have h0 : ((ctx.A c1).filter fun v => ctx.score U c1 v ≤ b).card = 0 := by
                      rw [card_eq_zero, eq_empty_iff_forall_notMem]
                      intro v hv; have := hall_ge v (mem_filter.mp hv).1; have := (mem_filter.mp hv).2; omega
                    omega)
            have h4 : 4 ≤ (ctx.A c1).card := by have := (mem_filter.mp hc1L).2; dsimp only [W] at hW1_8; omega
            have hEq : ctx.A c1 = ctx.A c0 :=
              eq_of_subset_of_card_le (hA0_eq.symm ▸ subset_sdiff.mpr ⟨ctx.hAsub c1, hdisj1F⟩) (by omega)
            rw [hEq, inter_self, hA0_4]; omega
        -- Three subsets of A c0 (size 4), each of size >= 3: A c0 ∩ A cLow, A c0 ∩ A c1, A c0 ∩ W1!
        -- Their complements in A c0 each have size <= 1, so their triple intersection is nonempty!
        have hW1_ge3 : 3 ≤ (ctx.A c0 |>.filter fun v => ctx.d4 v = 1).card := by
          have hu : (ctx.A c0 |>.filter fun v => ctx.d4 v = 0) ∪ (ctx.A c0 |>.filter fun v => ctx.d4 v = 1) = ctx.A c0 := by
            ext v; simp only [mem_union, mem_filter]; constructor
            · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
            · intro hv; have := ctx.P_q_le3 (ctx.hAsub c0 hv); by_cases h0 : ctx.d4 v = 0; exact Or.inl ⟨hv, h0⟩; exact Or.inr ⟨hv, by omega⟩
          have hd : Disjoint (ctx.A c0 |>.filter fun v => ctx.d4 v = 0) (ctx.A c0 |>.filter fun v => ctx.d4 v = 1) :=
            disjoint_left.mpr fun v h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
          have h0le : (ctx.A c0 |>.filter fun v => ctx.d4 v = 0).card ≤ 1 :=
            (card_le_card fun v hv => mem_filter.mpr ⟨ctx.hAsub c0 (mem_filter.mp hv).1, (mem_filter.mp hv).2⟩).trans hW0_le1
          have := card_union_of_disjoint hd; rw [hu, hA0_4] at this; omega
        have htrip : ((ctx.A c0 ∩ ctx.A cLow) ∩ (ctx.A c0 ∩ ctx.A c1) ∩ (ctx.A c0 |>.filter fun v => ctx.d4 v = 1)).Nonempty := by
          have hc12 : 2 ≤ ((ctx.A c0 ∩ ctx.A cLow) ∩ (ctx.A c0 ∩ ctx.A c1)).card := by
            have hu := card_union_add_card_inter (ctx.A c0 ∩ ctx.A cLow) (ctx.A c0 ∩ ctx.A c1)
            have hle4 : ((ctx.A c0 ∩ ctx.A cLow) ∪ (ctx.A c0 ∩ ctx.A c1)).card ≤ 4 :=
              (card_le_card (union_subset inter_subset_left inter_subset_left)).trans (by omega)
            omega
          have hu := card_union_add_card_inter ((ctx.A c0 ∩ ctx.A cLow) ∩ (ctx.A c0 ∩ ctx.A c1)) (ctx.A c0 |>.filter fun v => ctx.d4 v = 1)
          have hle4 : (((ctx.A c0 ∩ ctx.A cLow) ∩ (ctx.A c0 ∩ ctx.A c1)) ∪ (ctx.A c0 |>.filter fun v => ctx.d4 v = 1)).card ≤ 4 :=
            (card_le_card (union_subset (inter_subset_left.trans inter_subset_left) (filter_subset _ _))).trans (by omega)
          exact card_pos.mp (by omega)
        obtain ⟨vx, hvx⟩ := htrip
        have hvxA0 := (mem_inter.mp (mem_inter.mp (mem_inter.mp hvx).1).1).1
        have hvxALow := (mem_inter.mp (mem_inter.mp (mem_inter.mp hvx).1).1).2
        have hvxA1 := (mem_inter.mp (mem_inter.mp (mem_inter.mp hvx).1).2).2
        have hvx_d4 := (mem_filter.mp (mem_inter.mp hvx).2).2
        -- vx is in A c0, A c1, A cLow (3 distinct colors) => need vx >= 3!
        have hnd_ge3 : 3 ≤ ctx.need vx := by
          rw [← ctx.hAdeg vx (ctx.hAsub c0 hvxA0)]
          have hsub : insert c0 (insert c1 {cLow}) ⊆ univ.filter fun c : Fin 7 => vx ∈ ctx.A c :=
            insert_subset (mem_filter.mpr ⟨mem_univ c0, hvxA0⟩)
              (insert_subset (mem_filter.mpr ⟨mem_univ c1, hvxA1⟩)
                (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ cLow, hvxALow⟩)))
          have h1n : c1 ∉ ({cLow} : Finset (Fin 7)) := notMem_singleton.mpr hne1Low
          have h0n : c0 ∉ insert c1 ({cLow} : Finset (Fin 7)) := fun h => by
            rcases mem_insert.mp h with rfl | h'
            · exact hne10 rfl
            · exact hneLow0 (mem_singleton.mp h').symm
          have hc := card_le_card hsub
          rw [card_insert_of_notMem h0n, card_insert_of_notMem h1n, card_singleton] at hc; exact hc
        -- Yet d4 vx = 1 and d2 vx <= d2 s <= 8 => d2 vx = 7 => need vx = 2!
        have hdx := ctx.hsmax vx (ctx.hAsub c0 hvxA0); change ctx.d2 vx ≤ ctx.d2 ctx.s at hdx
        have h12 := ctx.deg12 vx
        have hnd := ctx.hneed_def vx; rw [if_pos (ctx.hAsub c0 hvxA0), if_neg (hst0 vx hvxA0).1] at hnd
        change ctx.need vx = ctx.d2 vx - 5 at hnd; omega

-- ============================================================================
-- Section 8: no_WL7_and_WL8 (n3 = 6, 4 <= P.card <= 6)
-- ============================================================================
set_option maxHeartbeats 1600000 in
lemma no_WL7_and_WL8 (ctx : CtxH2) {U : Finset (Fin 7)} (hUsub : U ⊆ ctx.Active)
    (hP4 : 4 ≤ ctx.P.card) (hno : ∀ c ∈ U, ¬ ctx.CanLast U c)
    {c0 c1 : Fin 7} (hc0U : c0 ∈ U) (hc0L : c0 ∈ ctx.Light) (hW0_7 : ctx.W c0 = 7)
    (hc1U : c1 ∈ U) (hc1L : c1 ∈ ctx.Light) (hW1_8 : 8 ≤ ctx.W c1) : False := by
  have hw0_4 : ctx.w c0 ≤ 4 := (mem_filter.mp hc0L).2
  have hw1_4 : ctx.w c1 ≤ 4 := (mem_filter.mp hc1L).2
  have hne01 : c0 ≠ c1 := fun h => by subst h; omega
  have hst0 := ctx.stuck_W7_char hc0U hW0_7 (hno c0 hc0U)
  have hA0_card : 3 ≤ (ctx.A c0).card := by have := ctx.hw_ge3 c0; dsimp only [W] at hW0_7; omega
  have hA0_disjF : Disjoint (ctx.A c0) ctx.F := disjoint_left.mpr fun v hvA hvF => (hst0 v hvA).2.1 hvF
  have hA0_notSL : ∀ v ∈ ctx.A c0, ∀ cL ∈ ctx.Light, v ∉ ctx.S cL := fun v hvA cL hcL hvS => by
    by_cases hEq : cL = c0
    · exact (ctx.hAval c0 v hvA).1 (hEq ▸ hvS)
    · have h1 : 1 ≤ (univ.filter fun c' : Fin 7 => c' ≠ c0 ∧ v ∈ ctx.S c' ∧
          (ctx.w c' ≤ 4 ∨ ∃ A : ↑ctx.L3, ctx.c3 A = c' ∧ v ∈ A.1 ∧ ctx.w c0 + A.1.card < ctx.w c')).card :=
        card_pos.mpr ⟨cL, mem_filter.mpr ⟨mem_univ cL, hEq, hvS, Or.inl (mem_filter.mp hcL).2⟩⟩
      have := ctx.Hbonus_ge_light_and_heavy v c0; have := (hst0 v hvA).1; omega
  have hF2 : 2 ≤ ctx.F.card := ctx.hF_ge2 hP4
  have hP_ge_A0F : (ctx.A c0).card + ctx.F.card ≤ ctx.P.card := by
    rw [← card_union_of_disjoint hA0_disjF]
    exact card_le_card (union_subset (ctx.hAsub c0) ctx.hFsub)
  have hP5 : 5 ≤ ctx.P.card := by omega
  have hP6 := ctx.hP_le6
  have hsum51 : ∑ c : Fin 7, ctx.W c ≤ 51 := ctx.sumW_P5 hP5
  -- Step 1: Light ⊆ U!
  obtain ⟨v_any, hv_any⟩ := card_pos.mp (by omega : 0 < (ctx.A c0).card)
  have hL_sub_U : ∀ cL ∈ ctx.Light, cL ∈ U := fun cL hcL => by
    by_contra hcLU
    have hwL4 := (mem_filter.mp hcL).2
    have hdisj0L : Disjoint (ctx.A c0) (ctx.A cL) := disjoint_left.mpr fun v hv0 hvL => by
      have hpos : 1 ≤ ctx.saved U v := card_pos.mpr ⟨cL, mem_filter.mpr ⟨mem_univ cL, hcLU, hvL⟩⟩
      have := (hst0 v hv0).2.2.1; omega
    have hvSL : v_any ∉ ctx.S cL := hA0_notSL v_any hv_any cL hcL
    have hvAL : v_any ∉ ctx.A cL := disjoint_left.mp hdisj0L hv_any
    have havL := ctx.avail_light_ge2 (ctx.hAsub c0 hv_any) hwL4 hvSL
    have hW_ge6 : 6 ≤ ctx.W cL := by have := ctx.move1 hv_any hvSL hvAL (by omega); omega
    have hWnf0 : ctx.Wnf c0 = 7 := by
      have hsd : ctx.A c0 \ ctx.F = ctx.A c0 := sdiff_eq_left.mpr hA0_disjF
      dsimp only [Wnf]; rw [hsd]; exact hW0_7
    have hW_ge7 : 7 ≤ ctx.W cL := by
      by_contra hlt
      have hW6 : ctx.W cL = 6 := by omega
      have hAcL_ge2 : 2 ≤ (ctx.A cL).card := by dsimp only [W] at hW6; omega
      have hnf := ctx.moveNF hv_any hvSL hvAL (by omega) hw0_4 hwL4 (by omega) (hst0 v_any hv_any).2.1
      have hdisjLF : Disjoint (ctx.A cL) ctx.F := disjoint_left.mpr fun f hfA hfF => by
        have hlt_sd : (ctx.A cL \ ctx.F).card < (ctx.A cL).card :=
          card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset, fun hEq =>
            (mem_sdiff.mp (hEq.symm ▸ hfA)).2 hfF⟩)
        dsimp only [Wnf, W] at hnf hW6 hWnf0; omega
      have hle := card_le_card (union_subset (union_subset (ctx.hAsub c0) (ctx.hAsub cL)) ctx.hFsub)
      rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hA0_disjF, hdisjLF⟩),
          card_union_of_disjoint hdisj0L] at hle; omega
    have hAcL_ge3 : 3 ≤ (ctx.A cL).card := by dsimp only [W] at hW_ge7; omega
    have h0L_le6 : (ctx.A c0).card + (ctx.A cL).card ≤ 6 := by
      have := card_le_card (union_subset (ctx.hAsub c0) (ctx.hAsub cL))
      rw [card_union_of_disjoint hdisj0L] at this; omega
    have hP6eq : ctx.P.card = 6 := by
      have := card_le_card (union_subset (ctx.hAsub c0) (ctx.hAsub cL))
      rw [card_union_of_disjoint hdisj0L] at this; omega
    have hA0_3 : (ctx.A c0).card = 3 := by omega
    have hw0_4eq : ctx.w c0 = 4 := by dsimp only [W] at hW0_7; omega
    have hAcL_3 : (ctx.A cL).card = 3 := by omega
    have hF_sub_AcL : ctx.F ⊆ ctx.A cL := fun f hfF => by
      have hu : ctx.A c0 ∪ ctx.A cL = ctx.P := eq_of_subset_of_card_le
        (union_subset (ctx.hAsub c0) (ctx.hAsub cL)) (by rw [card_union_of_disjoint hdisj0L]; omega)
      rcases mem_union.mp (hu.symm ▸ ctx.hFsub hfF) with hf0 | hfL
      · exact absurd hfF (hst0 f hf0).2.1
      · exact hfL
    have hWnfL5 : ctx.Wnf cL ≤ 5 := by
      have hsd : (ctx.A cL \ ctx.F).card = (ctx.A cL).card - ctx.F.card := card_sdiff_of_subset hF_sub_AcL
      dsimp only [Wnf]; omega
    have hF_sub_S0 : ctx.F ⊆ ctx.S c0 := fun f hfF => by
      by_contra hfnS0
      have hfnA0 : f ∉ ctx.A c0 := fun h => (hst0 f h).2.1 hfF
      have havf := ctx.avail_light_ge2 (ctx.hFsub hfF) hw0_4 hfnS0
      have hsw := ctx.swap2NF hw0_4 hwL4 hv_any (hst0 v_any hv_any).2.1 hvSL hvAL (by omega)
        (hF_sub_AcL hfF) hfF hfnS0 hfnA0 (by omega)
      dsimp only [Wnf] at hsw hWnf0 hWnfL5; omega
    obtain ⟨B0, hB0eq⟩ := card_eq_one.mp (ctx.hlight_sing c0 hw0_4)
    have hS0_eq : ctx.S c0 = B0.1 := by rw [ctx.hS_def c0, hB0eq, singleton_biUnion]
    have hB0_4 : B0.1.card = 4 := by rw [ctx.hw_def c0, hS0_eq] at hw0_4eq; exact hw0_4eq
    have hF_sub_BP : ctx.F ⊆ B0.1 ∩ ctx.P := fun f hf => mem_inter.mpr ⟨hS0_eq ▸ hF_sub_S0 hf, ctx.hFsub hf⟩
    have hFle := card_le_card hF_sub_BP
    have hFneP : ctx.F.card ≠ ctx.P.card := by omega
    rcases ctx.hF_blk B0.1 (mem_filter.mpr ⟨(mem_filter.mp B0.2).1, hB0_4⟩) (by omega) with heq | hge
    · exact hFneP heq
    · omega
  have hL_ge7 : ∀ cL ∈ ctx.Light, 7 ≤ ctx.W cL := fun cL hcL => ctx.all_W_ge7 hno cL (hL_sub_U cL hcL)
  have hLH7 := ctx.light_add_heavy
  have hH_le4 := ctx.heavy_le4
  obtain ⟨hH_ge2, hH2_18, hH3_f, hH4_f⟩ := ctx.heavy_profile_6
  have huLH : ctx.Light ∪ ctx.Heavy = univ := by
    ext c; simp only [Light, Heavy, mem_union, mem_filter, mem_univ, true_and, iff_true]; exact ctx.hw_split c
  have hdLH : Disjoint ctx.Light ctx.Heavy := disjoint_left.mpr fun c h1 h2 => by
    have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hsum_all : ∑ c : Fin 7, ctx.W c = ∑ c ∈ ctx.Light, ctx.W c + ∑ c ∈ ctx.Heavy, ctx.w c + ∑ c ∈ ctx.Heavy, (ctx.A c).card := by
    conv_lhs => rw [← huLH]
    rw [sum_union hdLH]
    have hHsp : ∑ c ∈ ctx.Heavy, ctx.W c = ∑ c ∈ ctx.Heavy, ctx.w c + ∑ c ∈ ctx.Heavy, (ctx.A c).card := by
      dsimp only [W]; exact sum_add_distrib
    omega
  have hsumL_ge : ctx.W c1 + 7 * (ctx.Light.card - 1) ≤ ∑ cL ∈ ctx.Light, ctx.W cL := by
    rw [← add_sum_erase ctx.Light ctx.W hc1L]
    have her : 7 * (ctx.Light.card - 1) ≤ ∑ cL ∈ ctx.Light.erase c1, ctx.W cL := by
      calc 7 * (ctx.Light.card - 1) = ∑ _cL ∈ ctx.Light.erase c1, 7 := by
            rw [sum_const, smul_eq_mul, card_erase_of_mem hc1L]; omega
        _ ≤ _ := sum_le_sum fun cL hcL => hL_ge7 cL (mem_of_mem_erase hcL)
    omega
  -- Split Heavy.card = 2, 3, 4!
  by_cases hH2 : ctx.Heavy.card = 2
  · have := hH2_18 hH2; omega
  · by_cases hH3 : ctx.Heavy.card = 3
    · -- Heavy = 3, Light = 4: 21 + a_H + (W c1 + 21) + sum_H |A| <= 51 => a_H = 1, sum_H |A| = 0, W c1 = 8, all other Light W = 7!
      obtain ⟨hHsum, haH1⟩ := hH3_f hH3
      have hL4 : ctx.Light.card = 4 := by omega
      have hW1_eq8 : ctx.W c1 = 8 := by omega
      have hHA0 : ∑ c ∈ ctx.Heavy, (ctx.A c).card = 0 := by omega
      have hsumL_29 : ∑ cL ∈ ctx.Light, ctx.W cL = 29 := by omega
      have hother7 : ∀ cL ∈ ctx.Light.erase c1, ctx.W cL = 7 := fun cL hcL => by
        have hge := hL_ge7 cL (mem_of_mem_erase hcL)
        by_contra hne7
        have h8 : 8 ≤ ctx.W cL := by omega
        have hsp1 := add_sum_erase ctx.Light ctx.W hc1L
        have hsp2 := add_sum_erase (ctx.Light.erase c1) ctx.W hcL
        have her : 7 * ((ctx.Light.erase c1).erase cL).card ≤ ∑ x ∈ (ctx.Light.erase c1).erase cL, ctx.W x := by
          calc _ = ∑ _x ∈ (ctx.Light.erase c1).erase cL, 7 := by simp [mul_comm]
            _ ≤ _ := sum_le_sum fun x hx => hL_ge7 x (mem_of_mem_erase (mem_of_mem_erase hx))
        rw [card_erase_of_mem hcL, card_erase_of_mem hc1L, hL4] at her; omega
      have hs_nd1 : ctx.need ctx.s ≤ 1 := by
        rw [← ctx.hAdeg ctx.s (ctx.hFsub ctx.hsF)]
        have hsub : univ.filter (fun c : Fin 7 => ctx.s ∈ ctx.A c) ⊆ {c1} := fun c hc => by
          have hsA := (mem_filter.mp hc).2
          rcases ctx.hw_split c with h4 | h6
          · by_cases hEq : c = c1
            · exact mem_singleton.mpr hEq
            · exfalso
              have hW7 := hother7 c (mem_erase.mpr ⟨hEq, mem_filter.mpr ⟨mem_univ c, h4⟩⟩)
              exact (ctx.stuck_W7_char (hL_sub_U c (mem_filter.mpr ⟨mem_univ c, h4⟩)) hW7
                (hno c (hL_sub_U c (mem_filter.mpr ⟨mem_univ c, h4⟩))) ctx.s hsA).2.1 ctx.hsF
          · exfalso
            have h0 : (ctx.A c).card = 0 := by
              have hcH : c ∈ ctx.Heavy := mem_filter.mpr ⟨mem_univ c, h6⟩
              have := single_le_sum (f := fun x => (ctx.A x).card) (fun _ _ => Nat.zero_le _) hcH; omega
            rw [card_eq_zero.mp h0] at hsA; exact notMem_empty ctx.s hsA
        exact (card_le_card hsub).trans (by rw [card_singleton])
      have hds7 : ctx.d2 ctx.s ≤ 7 := by
        have hnd := ctx.hneed_def ctx.s; rw [if_pos (ctx.hFsub ctx.hsF), if_pos ctx.hsF] at hnd
        change ctx.need ctx.s = ctx.d2 ctx.s - 6 at hnd; omega
      have hsum_nd_le10 : ∑ v ∈ ctx.P, ctx.need v ≤ 10 := by
        have hsp : ∑ v ∈ ctx.P, ctx.need v = ∑ v ∈ ctx.F, ctx.need v + ∑ v ∈ ctx.P \ ctx.F, ctx.need v := by
          conv_lhs => rw [← union_sdiff_of_subset ctx.hFsub]
          exact sum_union disjoint_sdiff_self_right
        have h1 : ∑ v ∈ ctx.F, ctx.need v ≤ ctx.F.card := by
          calc _ ≤ ∑ _v ∈ ctx.F, 1 := sum_le_sum fun v hv => by
                have hnd := ctx.hneed_def v; rw [if_pos (ctx.hFsub hv), if_pos hv] at hnd
                have hle := ctx.hsmax v (ctx.hFsub hv); change ctx.d2 v ≤ ctx.d2 ctx.s at hle
                change ctx.need v = ctx.d2 v - 6 at hnd; omega
            _ = _ := by simp
        have h2 : ∑ v ∈ ctx.P \ ctx.F, ctx.need v ≤ 2 * (ctx.P \ ctx.F).card := by
          calc _ ≤ ∑ _v ∈ ctx.P \ ctx.F, 2 := sum_le_sum fun v hv => by
                have hvP := (mem_sdiff.mp hv).1; have hvnF := (mem_sdiff.mp hv).2
                have hnd := ctx.hneed_def v; rw [if_pos hvP, if_neg hvnF] at hnd
                have hle := ctx.hsmax v hvP; change ctx.d2 v ≤ ctx.d2 ctx.s at hle
                change ctx.need v = ctx.d2 v - 5 at hnd; omega
            _ = _ := by simp [mul_comm]
        rw [card_sdiff_of_subset ctx.hFsub] at h2
        have hFleP : ctx.F.card ≤ ctx.P.card := card_le_card ctx.hFsub; omega
      have := ctx.sumW_eq_need; omega
    · -- Heavy = 4, Light = 3: Light = {c0, c1, c2} ⊆ U!
      have hH4 : ctx.Heavy.card = 4 := by omega
      have hL3 : ctx.Light.card = 3 := by omega
      obtain ⟨hHsum, haH2, hHchar⟩ := hH4_f hH4
      have her1 : ((ctx.Light.erase c0).erase c1).card = 1 := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨hne01.symm, hc1L⟩), card_erase_of_mem hc0L, hL3]
      obtain ⟨c2, hc2_eq⟩ := card_eq_one.mp her1
      have hc2_m : c2 ∈ (ctx.Light.erase c0).erase c1 := hc2_eq ▸ mem_singleton_self c2
      have hne21 : c2 ≠ c1 := (mem_erase.mp hc2_m).1
      have hne20 : c2 ≠ c0 := (mem_erase.mp (mem_erase.mp hc2_m).2).1
      have hc2L : c2 ∈ ctx.Light := mem_of_mem_erase (mem_erase.mp hc2_m).2
      have hc2U : c2 ∈ U := hL_sub_U c2 hc2L
      have hW2_ge7 : 7 ≤ ctx.W c2 := hL_ge7 c2 hc2L
      have hL_eq : ctx.Light = {c0, c1, c2} := by
        refine (eq_of_subset_of_card_le (insert_subset hc0L (insert_subset hc1L (singleton_subset_iff.mpr hc2L))) ?_).symm
        rw [card_insert_of_notMem (by simp [hne01, hne20.symm]), card_pair hne21.symm, hL3]
      have hsumL_sp : ∑ cL ∈ ctx.Light, ctx.W cL = 7 + ctx.W c1 + ctx.W c2 := by
        rw [hL_eq, sum_insert (by simp [hne01, hne20.symm]), sum_pair hne21.symm, hW0_7]; omega
      -- Substep 5a: Kill 9 <= W c1 using S7 = {cH ∈ Heavy : W cH <= 7}!
      have hW1_eq8 : ctx.W c1 = 8 := by
        by_contra hne8
        have hW1_9 : 9 ≤ ctx.W c1 := by omega
        have hcost4 : ∑ cH ∈ ctx.Heavy, (ctx.a cH + (ctx.A cH).card) ≤ 4 := by
          rw [sum_add_distrib]; omega
        let S7 := ctx.Heavy.filter fun cH => ctx.W cH ≤ 7
        have hS7_props : 2 ≤ S7.card ∧ ∑ cH ∈ S7, (ctx.A cH).card < S7.card ∧
            (S7.card = 2 → ∑ cH ∈ S7, (ctx.A cH).card = 0) := by
          have hsp : ∑ cH ∈ ctx.Heavy, (ctx.a cH + (ctx.A cH).card) =
              ∑ cH ∈ S7, (ctx.a cH + (ctx.A cH).card) + ∑ cH ∈ ctx.Heavy \ S7, (ctx.a cH + (ctx.A cH).card) := by
            conv_lhs => rw [← union_sdiff_of_subset (filter_subset (fun cH => ctx.W cH ≤ 7) ctx.Heavy)]
            exact sum_union disjoint_sdiff_self_right
          have hout_lb : 2 * (ctx.Heavy \ S7).card ≤ ∑ cH ∈ ctx.Heavy \ S7, (ctx.a cH + (ctx.A cH).card) := by
            calc 2 * (ctx.Heavy \ S7).card = ∑ _cH ∈ ctx.Heavy \ S7, 2 := by simp [mul_comm]
              _ ≤ _ := sum_le_sum fun cH hcH => by
                  have hcHH := (mem_sdiff.mp hcH).1
                  have hW8 : 8 ≤ ctx.W cH := by by_contra hlt; exact (mem_sdiff.mp hcH).2 (mem_filter.mpr ⟨hcHH, by omega⟩)
                  have := ctx.hw_ab cH; have := (hHchar cH hcHH).1; dsimp only [W] at hW8; omega
          have hcs : (ctx.Heavy \ S7).card = 4 - S7.card := by rw [card_sdiff_of_subset (filter_subset _ _), hH4]
          have hS7_le4 : S7.card ≤ 4 := (card_le_card (filter_subset _ _)).trans (by omega)
          have hS7_A_le : ∑ cH ∈ S7, (ctx.A cH).card ≤ ∑ cH ∈ S7, (ctx.a cH + (ctx.A cH).card) :=
            sum_le_sum fun _ _ => Nat.le_add_left _ _
          have hS7_A_le2 : ∑ cH ∈ S7, (ctx.A cH).card ≤ 2 := by
            have hleH : ∑ cH ∈ S7, (ctx.A cH).card ≤ ∑ cH ∈ ctx.Heavy, (ctx.A cH).card := sum_le_sum_of_subset (filter_subset _ _)
            omega
          exact ⟨by omega, by omega, fun h2 => by omega⟩
        have hA1_5 : 5 ≤ (ctx.A c1).card := by dsimp only [W] at hW1_9; omega
        have hAF_ne : (ctx.A c1 ∩ ctx.F).Nonempty := by
          have hu := card_union_add_card_inter (ctx.A c1) ctx.F
          have hle6 : (ctx.A c1 ∪ ctx.F).card ≤ 6 := (card_le_card (union_subset (ctx.hAsub c1) ctx.hFsub)).trans hP6
          exact card_pos.mp (by omega)
        obtain ⟨f, hf⟩ := hAF_ne
        have hfA1 := (mem_inter.mp hf).1; have hfF := (mem_inter.mp hf).2
        have hfnA0 : f ∉ ctx.A c0 := fun h => (hst0 f h).2.1 hfF
        have hfS0 : f ∈ ctx.S c0 := by
          by_contra hnS0
          have hav := ctx.avail_light_ge2 (ctx.hFsub hfF) hw0_4 hnS0
          have hm := ctx.move1 hfA1 hnS0 hfnA0 (by omega); omega
        have hndf1 : 1 ≤ ctx.need f := by
          rw [← ctx.hAdeg f (ctx.hFsub hfF)]; exact card_pos.mpr ⟨c1, mem_filter.mpr ⟨mem_univ c1, hfA1⟩⟩
        have hd2f7 : 7 ≤ ctx.d2 f := by
          have hnd := ctx.hneed_def f; rw [if_pos (ctx.hFsub hfF), if_pos hfF] at hnd
          change ctx.need f = ctx.d2 f - 6 at hnd; omega
        have hcovS7 : ∀ cH ∈ S7, f ∈ ctx.S cH ∨ f ∈ ctx.A cH := fun cH hcH => by
          by_cases hS : f ∈ ctx.S cH; exact Or.inl hS
          by_cases hA : f ∈ ctx.A cH; exact Or.inr hA
          exfalso
          have hcHH := (mem_filter.mp hcH).1; have hW7 := (mem_filter.mp hcH).2
          have hw7 : ctx.w cH ≤ 7 := by dsimp only [W] at hW7; omega
          have hne0H : c0 ≠ cH := fun h => by subst h; have := (mem_filter.mp hcHH).2; omega
          have hHb1 : 1 ≤ ctx.Hbonus f cH := by
            have hpos : 1 ≤ (univ.filter fun c' : Fin 7 => c' ≠ cH ∧ f ∈ ctx.S c' ∧
                (ctx.w c' ≤ 4 ∨ ∃ A : ↑ctx.L3, ctx.c3 A = c' ∧ f ∈ A.1 ∧ ctx.w cH + A.1.card < ctx.w c')).card :=
              card_pos.mpr ⟨c0, mem_filter.mpr ⟨mem_univ c0, hne0H, hfS0, Or.inl hw0_4⟩⟩
            exact hpos.trans (ctx.Hbonus_ge_light_and_heavy f cH)
          have hav := ctx.avail_ge_H hS
          have hm := ctx.move1 hfA1 hS hA (by omega); omega
        -- Count SA(f) >= 2 + S7.card >= 4 AND check (d4 f, d3 f):
        have hsubSA : ({c0, c1} : Finset (Fin 7)) ∪ S7 ⊆ univ.filter fun c => f ∈ ctx.S c ∨ f ∈ ctx.A c :=
          union_subset (insert_subset (mem_filter.mpr ⟨mem_univ c0, Or.inl hfS0⟩)
            (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ c1, Or.inr hfA1⟩)))
            fun cH hcH => mem_filter.mpr ⟨mem_univ cH, hcovS7 cH hcH⟩
        have hdisj01S7 : Disjoint ({c0, c1} : Finset (Fin 7)) S7 := disjoint_left.mpr fun c h1 h2 => by
          have hwH := (mem_filter.mp (mem_filter.mp h2).1).2
          rcases mem_insert.mp h1 with rfl | h1'
          · omega
          · rw [mem_singleton.mp h1'] at hwH; omega
        have hSA_lb : 2 + S7.card ≤ ctx.d4 f + ctx.d3 f + ctx.need f := by
          have h1 := card_le_card hsubSA
          rw [card_union_of_disjoint hdisj01S7, card_pair hne01] at h1
          have hu : (univ.filter fun c : Fin 7 => f ∈ ctx.S c ∨ f ∈ ctx.A c) ⊆
              (univ.filter fun c : Fin 7 => f ∈ ctx.S c) ∪ (univ.filter fun c : Fin 7 => f ∈ ctx.A c) := fun c hc => by
            rcases (mem_filter.mp hc).2 with hS | hA
            · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ c, hS⟩)
            · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ c, hA⟩)
          have h2 := (card_le_card hu).trans (card_union_le _ _)
          rw [ctx.card_S_mem_eq_dL3 f, ctx.hAdeg f (ctx.hFsub hfF)] at h2; omega
        have hS_cnt : (S7.filter fun cH => f ∈ ctx.S cH).card + (S7.filter fun cH => f ∈ ctx.A cH).card = S7.card := by
          have hu : (S7.filter fun cH => f ∈ ctx.S cH) ∪ (S7.filter fun cH => f ∈ ctx.A cH) = S7 := by
            ext cH; simp only [mem_union, mem_filter]; constructor
            · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
            · intro h; rcases hcovS7 cH h with hS | hA; exact Or.inl ⟨h, hS⟩; exact Or.inr ⟨h, hA⟩
          have hd : Disjoint (S7.filter fun cH => f ∈ ctx.S cH) (S7.filter fun cH => f ∈ ctx.A cH) :=
            disjoint_left.mpr fun cH h1 h2 => (ctx.hAval cH f (mem_filter.mp h2).2).1 (mem_filter.mp h1).2
          rw [← card_union_of_disjoint hd, hu]
        have hS7_S_le : 1 + (S7.filter fun cH => f ∈ ctx.S cH).card ≤ ctx.d4 f + ctx.d3 f := by
          have hsub : insert c0 (S7.filter fun cH => f ∈ ctx.S cH) ⊆ univ.filter fun c => f ∈ ctx.S c :=
            insert_subset (mem_filter.mpr ⟨mem_univ c0, hfS0⟩) fun cH hcH => mem_filter.mpr ⟨mem_univ cH, (mem_filter.mp hcH).2⟩
          have h0n : c0 ∉ S7.filter fun cH => f ∈ ctx.S cH := fun h => by
            have := (mem_filter.mp (mem_filter.mp (mem_filter.mp h).1).1).2; omega
          have := card_le_card hsub; rw [card_insert_of_notMem h0n, ctx.card_S_mem_eq_dL3 f] at this; omega
        have hS7_A_le : (S7.filter fun cH => f ∈ ctx.A cH).card ≤ ∑ cH ∈ S7, (ctx.A cH).card := by
          calc _ = ∑ _cH ∈ S7.filter fun cH => f ∈ ctx.A cH, 1 := by simp
            _ ≤ ∑ cH ∈ S7.filter fun cH => f ∈ ctx.A cH, (ctx.A cH).card := sum_le_sum fun cH hcH => card_pos.mpr ⟨f, (mem_filter.mp hcH).2⟩
            _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)
        have h12 := ctx.deg12 f; have hq := ctx.P_q_le3 (ctx.hFsub hfF)
        have hnd := ctx.hneed_def f; rw [if_pos (ctx.hFsub hfF), if_pos hfF] at hnd
        change ctx.need f = ctx.d2 f - 6 at hnd
        by_cases hS7_2 : S7.card = 2
        · have := hS7_props.2.2 hS7_2; omega
        · omega
      -- Now W c1 = 8, and symmetrically W c2 <= 8 (so W c2 ∈ {7, 8})!
      have hW2_le8 : ctx.W c2 ≤ 8 := by
        by_contra hlt
        -- Exact same argument with c1 <-> c2 would kill 9 <= W c2; even simpler: swap c1, c2 via S7!
        have hW2_9 : 9 ≤ ctx.W c2 := by omega
        have hcost4 : ∑ cH ∈ ctx.Heavy, (ctx.a cH + (ctx.A cH).card) ≤ 4 := by
          rw [sum_add_distrib]; omega
        let S7 := ctx.Heavy.filter fun cH => ctx.W cH ≤ 7
        have hS7_props : 2 ≤ S7.card ∧ ∑ cH ∈ S7, (ctx.A cH).card < S7.card ∧
            (S7.card = 2 → ∑ cH ∈ S7, (ctx.A cH).card = 0) := by
          have hsp : ∑ cH ∈ ctx.Heavy, (ctx.a cH + (ctx.A cH).card) =
              ∑ cH ∈ S7, (ctx.a cH + (ctx.A cH).card) + ∑ cH ∈ ctx.Heavy \ S7, (ctx.a cH + (ctx.A cH).card) := by
            conv_lhs => rw [← union_sdiff_of_subset (filter_subset (fun cH => ctx.W cH ≤ 7) ctx.Heavy)]
            exact sum_union disjoint_sdiff_self_right
          have hout_lb : 2 * (ctx.Heavy \ S7).card ≤ ∑ cH ∈ ctx.Heavy \ S7, (ctx.a cH + (ctx.A cH).card) := by
            calc 2 * (ctx.Heavy \ S7).card = ∑ _cH ∈ ctx.Heavy \ S7, 2 := by simp [mul_comm]
              _ ≤ _ := sum_le_sum fun cH hcH => by
                  have hcHH := (mem_sdiff.mp hcH).1
                  have hW8 : 8 ≤ ctx.W cH := by by_contra hlt; exact (mem_sdiff.mp hcH).2 (mem_filter.mpr ⟨hcHH, by omega⟩)
                  have := ctx.hw_ab cH; have := (hHchar cH hcHH).1; dsimp only [W] at hW8; omega
          have hcs : (ctx.Heavy \ S7).card = 4 - S7.card := by rw [card_sdiff_of_subset (filter_subset _ _), hH4]
          have hS7_le4 : S7.card ≤ 4 := (card_le_card (filter_subset _ _)).trans (by omega)
          have hS7_A_le : ∑ cH ∈ S7, (ctx.A cH).card ≤ ∑ cH ∈ S7, (ctx.a cH + (ctx.A cH).card) :=
            sum_le_sum fun _ _ => Nat.le_add_left _ _
          have hS7_A_le2 : ∑ cH ∈ S7, (ctx.A cH).card ≤ 2 := by
            have hleH : ∑ cH ∈ S7, (ctx.A cH).card ≤ ∑ cH ∈ ctx.Heavy, (ctx.A cH).card := sum_le_sum_of_subset (filter_subset _ _)
            omega
          exact ⟨by omega, by omega, fun h2 => by omega⟩
        have hA2_5 : 5 ≤ (ctx.A c2).card := by have := (mem_filter.mp hc2L).2; dsimp only [W] at hW2_9; omega
        have hAF_ne : (ctx.A c2 ∩ ctx.F).Nonempty := by
          have hu := card_union_add_card_inter (ctx.A c2) ctx.F
          have hle6 : (ctx.A c2 ∪ ctx.F).card ≤ 6 := (card_le_card (union_subset (ctx.hAsub c2) ctx.hFsub)).trans hP6
          exact card_pos.mp (by omega)
        obtain ⟨f, hf⟩ := hAF_ne
        have hfA2 := (mem_inter.mp hf).1; have hfF := (mem_inter.mp hf).2
        have hfnA0 : f ∉ ctx.A c0 := fun h => (hst0 f h).2.1 hfF
        have hfS0 : f ∈ ctx.S c0 := by
          by_contra hnS0
          have hav := ctx.avail_light_ge2 (ctx.hFsub hfF) hw0_4 hnS0
          have hm := ctx.move1 hfA2 hnS0 hfnA0 (by omega); omega
        have hndf1 : 1 ≤ ctx.need f := by
          rw [← ctx.hAdeg f (ctx.hFsub hfF)]; exact card_pos.mpr ⟨c2, mem_filter.mpr ⟨mem_univ c2, hfA2⟩⟩
        have hd2f7 : 7 ≤ ctx.d2 f := by
          have hnd := ctx.hneed_def f; rw [if_pos (ctx.hFsub hfF), if_pos hfF] at hnd
          change ctx.need f = ctx.d2 f - 6 at hnd; omega
        have hcovS7 : ∀ cH ∈ S7, f ∈ ctx.S cH ∨ f ∈ ctx.A cH := fun cH hcH => by
          by_cases hS : f ∈ ctx.S cH; exact Or.inl hS
          by_cases hA : f ∈ ctx.A cH; exact Or.inr hA
          exfalso
          have hcHH := (mem_filter.mp hcH).1; have hW7 := (mem_filter.mp hcH).2
          have hw7 : ctx.w cH ≤ 7 := by dsimp only [W] at hW7; omega
          have hne0H : c0 ≠ cH := fun h => by subst h; have := (mem_filter.mp hcHH).2; omega
          have hHb1 : 1 ≤ ctx.Hbonus f cH := by
            have hpos : 1 ≤ (univ.filter fun c' : Fin 7 => c' ≠ cH ∧ f ∈ ctx.S c' ∧
                (ctx.w c' ≤ 4 ∨ ∃ A : ↑ctx.L3, ctx.c3 A = c' ∧ f ∈ A.1 ∧ ctx.w cH + A.1.card < ctx.w c')).card :=
              card_pos.mpr ⟨c0, mem_filter.mpr ⟨mem_univ c0, hne0H, hfS0, Or.inl hw0_4⟩⟩
            exact hpos.trans (ctx.Hbonus_ge_light_and_heavy f cH)
          have hav := ctx.avail_ge_H hS
          have hm := ctx.move1 hfA2 hS hA (by omega); omega
        have hsubSA : ({c0, c2} : Finset (Fin 7)) ∪ S7 ⊆ univ.filter fun c => f ∈ ctx.S c ∨ f ∈ ctx.A c :=
          union_subset (insert_subset (mem_filter.mpr ⟨mem_univ c0, Or.inl hfS0⟩)
            (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ c2, Or.inr hfA2⟩)))
            fun cH hcH => mem_filter.mpr ⟨mem_univ cH, hcovS7 cH hcH⟩
        have hdisj02S7 : Disjoint ({c0, c2} : Finset (Fin 7)) S7 := disjoint_left.mpr fun c h1 h2 => by
          have hwH := (mem_filter.mp (mem_filter.mp h2).1).2
          rcases mem_insert.mp h1 with rfl | h1'
          · omega
          · rw [mem_singleton.mp h1'] at hwH; have := (mem_filter.mp hc2L).2; omega
        have hSA_lb : 2 + S7.card ≤ ctx.d4 f + ctx.d3 f + ctx.need f := by
          have h1 := card_le_card hsubSA
          rw [card_union_of_disjoint hdisj02S7, card_pair hne20.symm] at h1
          have hu : (univ.filter fun c : Fin 7 => f ∈ ctx.S c ∨ f ∈ ctx.A c) ⊆
              (univ.filter fun c : Fin 7 => f ∈ ctx.S c) ∪ (univ.filter fun c : Fin 7 => f ∈ ctx.A c) := fun c hc => by
            rcases (mem_filter.mp hc).2 with hS | hA
            · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ c, hS⟩)
            · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ c, hA⟩)
          have h2 := (card_le_card hu).trans (card_union_le _ _)
          rw [ctx.card_S_mem_eq_dL3 f, ctx.hAdeg f (ctx.hFsub hfF)] at h2; omega
        have hS_cnt : (S7.filter fun cH => f ∈ ctx.S cH).card + (S7.filter fun cH => f ∈ ctx.A cH).card = S7.card := by
          have hu : (S7.filter fun cH => f ∈ ctx.S cH) ∪ (S7.filter fun cH => f ∈ ctx.A cH) = S7 := by
            ext cH; simp only [mem_union, mem_filter]; constructor
            · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
            · intro h; rcases hcovS7 cH h with hS | hA; exact Or.inl ⟨h, hS⟩; exact Or.inr ⟨h, hA⟩
          have hd : Disjoint (S7.filter fun cH => f ∈ ctx.S cH) (S7.filter fun cH => f ∈ ctx.A cH) :=
            disjoint_left.mpr fun cH h1 h2 => (ctx.hAval cH f (mem_filter.mp h2).2).1 (mem_filter.mp h1).2
          rw [← card_union_of_disjoint hd, hu]
        have hS7_S_le : 1 + (S7.filter fun cH => f ∈ ctx.S cH).card ≤ ctx.d4 f + ctx.d3 f := by
          have hsub : insert c0 (S7.filter fun cH => f ∈ ctx.S cH) ⊆ univ.filter fun c => f ∈ ctx.S c :=
            insert_subset (mem_filter.mpr ⟨mem_univ c0, hfS0⟩) fun cH hcH => mem_filter.mpr ⟨mem_univ cH, (mem_filter.mp hcH).2⟩
          have h0n : c0 ∉ S7.filter fun cH => f ∈ ctx.S cH := fun h => by
            have := (mem_filter.mp (mem_filter.mp (mem_filter.mp h).1).1).2; omega
          have := card_le_card hsub; rw [card_insert_of_notMem h0n, ctx.card_S_mem_eq_dL3 f] at this; omega
        have hS7_A_le : (S7.filter fun cH => f ∈ ctx.A cH).card ≤ ∑ cH ∈ S7, (ctx.A cH).card := by
          calc _ = ∑ _cH ∈ S7.filter fun cH => f ∈ ctx.A cH, 1 := by simp
            _ ≤ ∑ cH ∈ S7.filter fun cH => f ∈ ctx.A cH, (ctx.A cH).card := sum_le_sum fun cH hcH => card_pos.mpr ⟨f, (mem_filter.mp hcH).2⟩
            _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)
        have h12 := ctx.deg12 f; have hq := ctx.P_q_le3 (ctx.hFsub hfF)
        have hnd := ctx.hneed_def f; rw [if_pos (ctx.hFsub hfF), if_pos hfF] at hnd
        change ctx.need f = ctx.d2 f - 6 at hnd
        by_cases hS7_2 : S7.card = 2
        · have := hS7_props.2.2 hS7_2; omega
        · omega
      -- Now W c0 = 7, W c1 = 8, W c2 ∈ {7, 8}!
      -- Key Helper 1: If sumW <= 48 + (W c2 - 7) => a_H = 2, sum_H |A| = 0 => two empty w=6 => DEAD!
      have hsumW_ge : 49 + (ctx.W c2 - 7) ≤ ∑ c : Fin 7, ctx.W c := by
        by_contra hlt
        have haH_eq2 : ∑ c ∈ ctx.Heavy, ctx.a c = 2 := by omega
        have hHA0 : ∑ c ∈ ctx.Heavy, (ctx.A c).card = 0 := by omega
        have h2w6 : 2 ≤ (ctx.Heavy.filter fun c => ctx.w c = 6 ∧ ctx.A c = ∅).card := by
          have hsub : ctx.Heavy.filter (fun c => ctx.w c = 6) ⊆ ctx.Heavy.filter fun c => ctx.w c = 6 ∧ ctx.A c = ∅ :=
            fun c hc => mem_filter.mpr ⟨(mem_filter.mp hc).1, (mem_filter.mp hc).2, by
              rw [← card_eq_zero]
              have := single_le_sum (f := fun x => (ctx.A x).card) (fun _ _ => Nat.zero_le _) (mem_filter.mp hc).1; omega⟩
          exact (ctx.heavy4_two_w6_of_a2 hH4 haH_eq2).trans (card_le_card hsub)
        have hA1_3 : 3 ≤ (ctx.A c1).card := by dsimp only [W] at hW1_eq8; omega
        exact ctx.no_two_empty_w6_of_A3 hP4 (c0 := c1) (by omega) hA1_3 h2w6
      -- Key Helper 2: If s ∈ A cH for ANY cH ∈ Heavy, then Hbonus s cL + saved U s >= 1 for cL ∈ {c1, c2}!
      have hs_bonus_of_H : (∃ cH ∈ ctx.Heavy, ctx.s ∈ ctx.A cH) →
          ∀ cL ∈ ({c1, c2} : Finset (Fin 7)), 1 ≤ ctx.Hbonus ctx.s cL + ctx.saved U ctx.s := fun ⟨cH, hcHH, hsAH⟩ cL hcL => by
        by_cases hcHU : cH ∈ U
        · have hWH8 : 8 ≤ ctx.W cH := by
            have h7 := ctx.all_W_ge7 hno cH hcHU
            by_contra hlt; have hW7 : ctx.W cH = 7 := by omega
            exact (ctx.stuck_W7_char hcHU hW7 (hno cH hcHU) ctx.s hsAH).2.1 ctx.hsF
          have hsnA0 : ctx.s ∉ ctx.A c0 := fun h => (hst0 ctx.s h).2.1 ctx.hsF
          have hsS0 : ctx.s ∈ ctx.S c0 := by
            by_contra hnS0
            have hav := ctx.avail_light_ge2 (ctx.hFsub ctx.hsF) hw0_4 hnS0
            have hm := ctx.moveH hsAH hnS0 hsnA0 (by omega) (mem_filter.mp hcHH).2 hw0_4; omega
          have hne0L : c0 ≠ cL := by
            rcases mem_insert.mp hcL with rfl | h'; exact hne01; rw [mem_singleton.mp h']; exact hne20.symm
          have hpos : 1 ≤ (univ.filter fun c' : Fin 7 => c' ≠ cL ∧ ctx.s ∈ ctx.S c' ∧
              (ctx.w c' ≤ 4 ∨ ∃ A : ↑ctx.L3, ctx.c3 A = c' ∧ ctx.s ∈ A.1 ∧ ctx.w cL + A.1.card < ctx.w c')).card :=
            card_pos.mpr ⟨c0, mem_filter.mpr ⟨mem_univ c0, hne0L, hsS0, Or.inl hw0_4⟩⟩
          have := hpos.trans (ctx.Hbonus_ge_light_and_heavy ctx.s cL); omega
        · have hpos : 1 ≤ ctx.saved U ctx.s := card_pos.mpr ⟨cH, mem_filter.mpr ⟨mem_univ cH, hcHU, hsAH⟩⟩
          omega
      -- Key Helper 3: Hall kill on any cL ∈ U ∩ Light with W cL = 8 if ∃ v1 ∈ A cL with score >= |A cL| and ∃ v2 ∈ A cL \ {v1} with score >= |A cL| - 1!
      have hno_W8_2good : ∀ cL ∈ U, ctx.W cL = 8 → ∀ v1 ∈ ctx.A cL, ∀ v2 ∈ ctx.A cL, v1 ≠ v2 →
          (ctx.A cL).card ≤ ctx.score U cL v1 → (ctx.A cL).card - 1 ≤ ctx.score U cL v2 → False :=
        fun cL hcLU hWL8 v1 hv1 v2 hv2 hne12 hsc1 hsc2 => by
          have hall_ge : ∀ v ∈ ctx.A cL, (ctx.A cL).card - 2 ≤ ctx.score U cL v := fun v hv => by
            have hms := ctx.master_score hcLU hv; dsimp only [W] at hWL8; omega
          exact hno cL hcLU (Or.inl fun b => by
            by_cases hbr : (ctx.A cL).card ≤ b
            · exact (card_le_card (filter_subset _ _)).trans hbr
            · by_cases hb1 : b = (ctx.A cL).card - 1
              · have hsub : (ctx.A cL).filter (fun v => ctx.score U cL v ≤ b) ⊆ (ctx.A cL).erase v1 := fun v hv =>
                  mem_erase.mpr ⟨fun h => by subst h; have := (mem_filter.mp hv).2; omega, (mem_filter.mp hv).1⟩
                have hc := card_le_card hsub; rw [card_erase_of_mem hv1] at hc; omega
              · by_cases hb2 : b = (ctx.A cL).card - 2
                · have hsub : (ctx.A cL).filter (fun v => ctx.score U cL v ≤ b) ⊆ ((ctx.A cL).erase v1).erase v2 := fun v hv =>
                    mem_erase.mpr ⟨fun h => by subst h; have := (mem_filter.mp hv).2; omega,
                      mem_erase.mpr ⟨fun h => by subst h; have := (mem_filter.mp hv).2; omega, (mem_filter.mp hv).1⟩⟩
                  have hc := card_le_card hsub
                  rw [card_erase_of_mem (mem_erase.mpr ⟨hne12.symm, hv2⟩), card_erase_of_mem hv1] at hc; omega
                · have h0 : ((ctx.A cL).filter fun v => ctx.score U cL v ≤ b).card = 0 := by
                    rw [card_eq_zero, eq_empty_iff_forall_notMem]
                    intro v hv; have := hall_ge v (mem_filter.mp hv).1; have := (mem_filter.mp hv).2; omega
                  omega)
      -- Corollary: for cL ∈ {c1, c2} with W cL = 8, if s ∈ A cL ∧ 2 ≤ (A cL ∩ F).card ∧ (∃ cH ∈ Heavy, s ∈ A cH) => False!
      have hno_s_2F : ∀ cL ∈ ({c1, c2} : Finset (Fin 7)), ctx.W cL = 8 →
          ctx.s ∈ ctx.A cL → 2 ≤ (ctx.A cL ∩ ctx.F).card → (∃ cH ∈ ctx.Heavy, ctx.s ∈ ctx.A cH) → False :=
        fun cL hcL hWL8 hsAL h2F hexH => by
          have hcLU : cL ∈ U := by rcases mem_insert.mp hcL with rfl | h'; exact hc1U; rw [mem_singleton.mp h']; exact hc2U
          have hne_er : ((ctx.A cL ∩ ctx.F).erase ctx.s).Nonempty :=
            card_pos.mp (by rw [card_erase_of_mem (mem_inter.mpr ⟨hsAL, ctx.hsF⟩)]; omega)
          obtain ⟨f2, hf2⟩ := hne_er
          have hne2s : f2 ≠ ctx.s := (mem_erase.mp hf2).1
          have hf2A := (mem_inter.mp (mem_of_mem_erase hf2)).1; have hf2F := (mem_inter.mp (mem_of_mem_erase hf2)).2
          have hbon := hs_bonus_of_H hexH cL hcL
          have hsc_s : (ctx.A cL).card ≤ ctx.score U cL ctx.s := by
            have hms := ctx.master_score hcLU hsAL; rw [if_pos ctx.hsF] at hms; dsimp only [W] at hWL8; omega
          have hsc_f2 : (ctx.A cL).card - 1 ≤ ctx.score U cL f2 := by
            have hms := ctx.master_score hcLU hf2A; rw [if_pos hf2F] at hms; dsimp only [W] at hWL8; omega
          exact hno_W8_2good cL hcLU hWL8 ctx.s hsAL f2 hf2A hne2s.symm hsc_s hsc_f2
      -- Key Helper 4: If d2 s <= 8, then sum_P need <= (if P=5 then 11 else 13 - F.card) -- exact upper bound!
      have hW0_2 := ctx.two_W0P_add_P_le9
      have hds8_nd : ctx.d2 ctx.s ≤ 8 → ∑ v ∈ ctx.P, ctx.need v ≤ 2 * ctx.P.card + (ctx.P.filter fun v => ctx.d4 v = 0).card - ctx.F.card := by
        intro hds8
        have hsp : ∑ v ∈ ctx.P, (ctx.need v + if v ∈ ctx.F then 1 else 0) ≤
            2 * ctx.P.card + (ctx.P.filter fun v => ctx.d4 v = 0).card := by
          have hpt : ∀ v ∈ ctx.P, ctx.need v + (if v ∈ ctx.F then 1 else 0) ≤ 2 + (if ctx.d4 v = 0 then 1 else 0) := fun v hvP => by
            have hnd := ctx.hneed_def v; rw [if_pos hvP] at hnd
            have hle := ctx.hsmax v hvP; change ctx.d2 v ≤ ctx.d2 ctx.s at hle
            have h12 := ctx.deg12 v; have hq := ctx.P_q_le3 hvP
            by_cases hF : v ∈ ctx.F
            · rw [if_pos hF] at hnd ⊢; change ctx.need v = ctx.d2 v - 6 at hnd
              by_cases h0 : ctx.d4 v = 0
              · rw [if_pos h0]; omega
              · rw [if_neg h0]; have hd41 : ctx.d4 v = 1 := by omega
                have hd31 : ctx.d3 v = 1 := by omega
                omega
            · rw [if_neg hF] at hnd ⊢; change ctx.need v = ctx.d2 v - 5 at hnd
              by_cases h0 : ctx.d4 v = 0
              · rw [if_pos h0]; omega
              · rw [if_neg h0]; have hd41 : ctx.d4 v = 1 := by omega
                have hd31 : ctx.d3 v = 1 := by omega
                omega
          have hs := sum_le_sum hpt
          rw [sum_add_distrib] at hs
          conv_rhs at hs => rw [sum_add_distrib, sum_const, smul_eq_mul, sum_boole, Nat.cast_id]
          rw [sum_add_distrib]; omega
        have hF_eq : ∑ v ∈ ctx.P, (if v ∈ ctx.F then 1 else 0) = ctx.F.card := by
          rw [sum_boole, Nat.cast_id]; congr 1; ext v; simp only [mem_filter, and_iff_right_iff_imp]; exact fun h => ctx.hFsub h
        rw [sum_add_distrib, hF_eq] at hsp; omega
      -- Now split: Case 1 (P = 5), Case 2 (P = 6 ∧ 3 ≤ F.card), Case 3 (P = 6 ∧ F.card = 2 ∧ ∃ cL ∈ Light, w cL = 3), Case 4 (P = 6 ∧ F.card = 2 ∧ ∀ cL ∈ Light, w cL = 4)!
      have hsw_nd := ctx.sumW_eq_need
      have hsumL_A_eq : ∑ cL ∈ ctx.Light, (ctx.A cL).card = 1 + ctx.W c2 + ∑ cH ∈ ctx.Heavy, ctx.a cH := by
        have hwH_sp : ∑ cL ∈ ctx.Light, ctx.w cL + ∑ cH ∈ ctx.Heavy, ctx.w cH = 38 := by
          rw [← sum_union hdLH, huLH]; exact ctx.sum_w_eq_38
        have hLsp : ∑ cL ∈ ctx.Light, ctx.W cL = ∑ cL ∈ ctx.Light, ctx.w cL + ∑ cL ∈ ctx.Light, (ctx.A cL).card := by
          dsimp only [W]; exact sum_add_distrib
        omega
      -- Helper: if 3 ≤ (P \ F).filter (fun v => (Light.filter (fun cL => v ∈ A cL)).card = 3), etc.
      -- Actually let us prove the clean `hnd_ge3_W1`: any v ∈ P \ F with 3 ≤ LightA(v) ∧ d4 v = 1 has d3 v = 0 ∧ need v = 4 ∧ ∃ cH ∈ Heavy, v ∈ A cH!
      have hnd3_W1 : ∀ v ∈ ctx.P, v ∉ ctx.F → ctx.d4 v = 1 → 3 ≤ ctx.need v →
          ctx.d3 v = 0 ∧ ctx.d2 v = 9 ∧ ctx.need v = 4 ∧ 1 ≤ (ctx.Heavy.filter fun cH => v ∈ ctx.A cH).card := fun v hvP hvnF hd4 hnd3 => by
        have hnd := ctx.hneed_def v; rw [if_pos hvP, if_neg hvnF] at hnd
        change ctx.need v = ctx.d2 v - 5 at hnd
        have h12 := ctx.deg12 v; have hq := ctx.P_q_le3 hvP
        have hd3_0 : ctx.d3 v = 0 := by omega
        have hd2_9 : ctx.d2 v = 9 := by omega
        have hnd4 : ctx.need v = 4 := by omega
        have hH1 : 1 ≤ (ctx.Heavy.filter fun cH => v ∈ ctx.A cH).card := by
          have hsp : (ctx.Light.filter fun cL => v ∈ ctx.A cL).card + (ctx.Heavy.filter fun cH => v ∈ ctx.A cH).card = ctx.need v := by
            rw [← ctx.hAdeg v hvP]
            have hu : (ctx.Light.filter fun c => v ∈ ctx.A c) ∪ (ctx.Heavy.filter fun c => v ∈ ctx.A c) = univ.filter fun c => v ∈ ctx.A c := by
              ext c; simp only [mem_union, mem_filter, mem_univ, true_and]; constructor
              · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
              · intro h; rcases ctx.hw_split c with h4 | h6; exact Or.inl ⟨mem_filter.mpr ⟨mem_univ c, h4⟩, h⟩; exact Or.inr ⟨mem_filter.mpr ⟨mem_univ c, h6⟩, h⟩
            have hd : Disjoint (ctx.Light.filter fun c => v ∈ ctx.A c) (ctx.Heavy.filter fun c => v ∈ ctx.A c) :=
              disjoint_left.mpr fun c h1 h2 => disjoint_left.mp hdLH (mem_filter.mp h1).1 (mem_filter.mp h2).1
            rw [← card_union_of_disjoint hd, hu]
          have hLle3 : (ctx.Light.filter fun cL => v ∈ ctx.A cL).card ≤ 3 := (card_le_card (filter_subset _ _)).trans (by omega)
          omega
        exact ⟨hd3_0, hd2_9, hnd4, hH1⟩
      -- Helper: if ∃ v ∈ P \ F with d4 = 1 ∧ 3 ≤ need v, then d2 s >= 9, need s >= 3, and s ∈ A cH for some Heavy cH (with >= 2 Heavy slots if s ∉ A c1 ∩ A c2)!
      have hs_H_slots : ∀ k : ℕ, (ctx.Light.filter fun cL => ctx.s ∈ ctx.A cL).card ≤ k →
          ctx.need ctx.s - k ≤ (ctx.Heavy.filter fun cH => ctx.s ∈ ctx.A cH).card := fun k hk => by
        have hsp : (ctx.Light.filter fun cL => ctx.s ∈ ctx.A cL).card + (ctx.Heavy.filter fun cH => ctx.s ∈ ctx.A cH).card = ctx.need ctx.s := by
          rw [← ctx.hAdeg ctx.s (ctx.hFsub ctx.hsF)]
          have hu : (ctx.Light.filter fun c => ctx.s ∈ ctx.A c) ∪ (ctx.Heavy.filter fun c => ctx.s ∈ ctx.A c) = univ.filter fun c => ctx.s ∈ ctx.A c := by
            ext c; simp only [mem_union, mem_filter, mem_univ, true_and]; constructor
            · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
            · intro h; rcases ctx.hw_split c with h4 | h6; exact Or.inl ⟨mem_filter.mpr ⟨mem_univ c, h4⟩, h⟩; exact Or.inr ⟨mem_filter.mpr ⟨mem_univ c, h6⟩, h⟩
          have hd : Disjoint (ctx.Light.filter fun c => ctx.s ∈ ctx.A c) (ctx.Heavy.filter fun c => ctx.s ∈ ctx.A c) :=
            disjoint_left.mpr fun c h1 h2 => disjoint_left.mp hdLH (mem_filter.mp h1).1 (mem_filter.mp h2).1
          rw [← card_union_of_disjoint hd, hu]
        omega
      -- Helper: count Heavy A slots over any T ⊆ P
      have hHA_sum_ge : ∀ T : Finset (Fin 13), T ⊆ ctx.P →
          ∑ v ∈ T, (ctx.Heavy.filter fun cH => v ∈ ctx.A cH).card ≤ ∑ cH ∈ ctx.Heavy, (ctx.A cH).card := fun T _ => by
        calc ∑ v ∈ T, (ctx.Heavy.filter fun cH => v ∈ ctx.A cH).card
            = ∑ v ∈ T, ∑ cH ∈ ctx.Heavy, if v ∈ ctx.A cH then 1 else 0 := sum_congr rfl fun _ _ => by rw [sum_boole, Nat.cast_id]
          _ = ∑ cH ∈ ctx.Heavy, ∑ v ∈ T, if v ∈ ctx.A cH then 1 else 0 := sum_comm
          _ ≤ ∑ cH ∈ ctx.Heavy, (ctx.A cH).card := sum_le_sum fun cH _ => by
              rw [sum_boole, Nat.cast_id]; exact card_le_card fun v hv => (mem_filter.mp hv).2
      -- Helper: if cL ∈ {c1, c2} has W cL = 8 and s ∈ A cL and ∃ cH ∈ Heavy, s ∈ A cH, then (A cL ∩ F).card = 1!
      -- Now split on P = 5 vs P = 6!
      by_cases hP5eq : ctx.P.card = 5
      · -- Case 1: P = 5, |A c0| = 3, |F| = 2, P = A c0 ⊔ F, w c0 = 4!
        have hA0_3 : (ctx.A c0).card = 3 := by omega
        have hF_2 : ctx.F.card = 2 := by omega
        have hP_eq : ctx.A c0 ∪ ctx.F = ctx.P := eq_of_subset_of_card_le (union_subset (ctx.hAsub c0) ctx.hFsub)
          (by rw [card_union_of_disjoint hA0_disjF]; omega)
        have hds9 : 9 ≤ ctx.d2 ctx.s ∨ (ctx.W c2 = 7 ∧ 8 ≤ ctx.d2 ctx.s) := by
          by_cases h8 : ctx.d2 ctx.s ≤ 8
          · have hnd := hds8_nd h8
            by_cases h27 : ctx.W c2 = 7
            · right; refine ⟨h27, ?_⟩
              by_contra hlt7
              have h7 : ctx.d2 ctx.s ≤ 7 := by omega
              have hle8 : ∑ v ∈ ctx.P, ctx.need v ≤ 8 := by
                have hpt : ∀ v ∈ ctx.P, ctx.need v + (if v ∈ ctx.F then 1 else 0) ≤ 2 := fun v hvP => by
                  have hndv := ctx.hneed_def v; rw [if_pos hvP] at hndv
                  have hle := ctx.hsmax v hvP; change ctx.d2 v ≤ ctx.d2 ctx.s at hle
                  by_cases hF : v ∈ ctx.F
                  · rw [if_pos hF] at hndv ⊢; change ctx.need v = ctx.d2 v - 6 at hndv; omega
                  · rw [if_neg hF] at hndv ⊢; change ctx.need v = ctx.d2 v - 5 at hndv; omega
                have hs := sum_le_sum hpt
                have hF_eq : ∑ v ∈ ctx.P, (if v ∈ ctx.F then 1 else 0) = ctx.F.card := by
                  rw [sum_boole, Nat.cast_id]; congr 1; ext v; simp only [mem_filter, and_iff_right_iff_imp]; exact fun h => ctx.hFsub h
                rw [sum_add_distrib, hF_eq, sum_const, smul_eq_mul] at hs; omega
              omega
            · omega
          · exact Or.inl (by omega)
        -- In ALL subcases at P = 5, s MUST lie in some Heavy A cH!
        have hex_sH : ∃ cH ∈ ctx.Heavy, ctx.s ∈ ctx.A cH := by
          rcases hds9 with h9 | ⟨h27, h8⟩
          · have hnds3 : 3 ≤ ctx.need ctx.s := by
              have hnd := ctx.hneed_def ctx.s; rw [if_pos (ctx.hFsub ctx.hsF), if_pos ctx.hsF] at hnd
              change ctx.need ctx.s = ctx.d2 ctx.s - 6 at hnd; omega
            have hL2 : (ctx.Light.filter fun cL => ctx.s ∈ ctx.A cL).card ≤ 2 := by
              have hsub : ctx.Light.filter (fun cL => ctx.s ∈ ctx.A cL) ⊆ ctx.Light.erase c0 := fun c hc =>
                mem_erase.mpr ⟨fun h => (hst0 ctx.s (h ▸ (mem_filter.mp hc).2)).2.1 ctx.hsF, (mem_filter.mp hc).1⟩
              exact (card_le_card hsub).trans (by rw [card_erase_of_mem hc0L, hL3])
            have hpos := hs_H_slots 2 hL2
            obtain ⟨cH, hcH⟩ := card_pos.mp (by omega : 0 < (ctx.Heavy.filter fun cH => ctx.s ∈ ctx.A cH).card)
            exact ⟨cH, (mem_filter.mp hcH).1, (mem_filter.mp hcH).2⟩
          · have hnds2 : 2 ≤ ctx.need ctx.s := by
              have hnd := ctx.hneed_def ctx.s; rw [if_pos (ctx.hFsub ctx.hsF), if_pos ctx.hsF] at hnd
              change ctx.need ctx.s = ctx.d2 ctx.s - 6 at hnd; omega
            have hL1 : (ctx.Light.filter fun cL => ctx.s ∈ ctx.A cL).card ≤ 1 := by
              have hsub : ctx.Light.filter (fun cL => ctx.s ∈ ctx.A cL) ⊆ {c1} := fun c hc => by
                have hcL := (mem_filter.mp hc).1; have hsA := (mem_filter.mp hc).2
                rw [hL_eq] at hcL
                rcases mem_insert.mp hcL with rfl | h'
                · exact absurd ctx.hsF (hst0 ctx.s hsA).2.1
                · rcases mem_insert.mp h' with hEq | h''
                  · exact mem_singleton.mpr hEq
                  · rw [mem_singleton.mp h''] at hsA
                    exact absurd ctx.hsF (ctx.stuck_W7_char hc2U h27 (hno c2 hc2U) ctx.s hsA).2.1
              exact (card_le_card hsub).trans (by rw [card_singleton])
            have hpos := hs_H_slots 1 hL1
            obtain ⟨cH, hcH⟩ := card_pos.mp (by omega : 0 < (ctx.Heavy.filter fun cH => ctx.s ∈ ctx.A cH).card)
            exact ⟨cH, (mem_filter.mp hcH).1, (mem_filter.mp hcH).2⟩
        -- Hence for cL ∈ {c1, c2} with W cL = 8: A cL CANNOT contain F (else s ∈ A cL ∧ |A cL ∩ F| = 2 => Hall)!
        -- So |A cL| = 4, w cL = 4, and A c0 ⊆ A cL!
        have hA0_sub_W8 : ∀ cL ∈ ({c1, c2} : Finset (Fin 7)), ctx.W cL = 8 →
            ctx.A c0 ⊆ ctx.A cL ∧ (ctx.A cL).card = 4 ∧ ctx.w cL = 4 ∧ (ctx.A cL ∩ ctx.F).card = 1 := fun cL hcL hWL8 => by
          have hcLL : cL ∈ ctx.Light := by rcases mem_insert.mp hcL with rfl | h'; exact hc1L; rw [mem_singleton.mp h']; exact hc2L
          have hAL4 : 4 ≤ (ctx.A cL).card := by have := (mem_filter.mp hcLL).2; dsimp only [W] at hWL8; omega
          have hnotF : ¬ (ctx.F ⊆ ctx.A cL) := fun hsubF =>
            hno_s_2F cL hcL hWL8 (hsubF ctx.hsF) (by rw [inter_eq_right.mpr hsubF]; omega) hex_sH
          have hAL_eq4 : (ctx.A cL).card = 4 := by
            by_contra hne4
            have h5 : (ctx.A cL).card = 5 := by have := card_le_card (ctx.hAsub cL); omega
            have heqP : ctx.A cL = ctx.P := eq_of_subset_of_card_le (ctx.hAsub cL) (by omega)
            exact hnotF (heqP.symm ▸ ctx.hFsub)
          have hwL4 : ctx.w cL = 4 := by dsimp only [W] at hWL8; omega
          have hAF1 : (ctx.A cL ∩ ctx.F).card = 1 := by
            have hu := card_union_add_card_inter (ctx.A cL) ctx.F
            have hle5 : (ctx.A cL ∪ ctx.F).card ≤ 5 := (card_le_card (union_subset (ctx.hAsub cL) ctx.hFsub)).trans (by omega)
            have hlt2 : (ctx.A cL ∩ ctx.F).card < 2 := by
              by_contra hge2
              have heqF : ctx.A cL ∩ ctx.F = ctx.F := eq_of_subset_of_card_le inter_subset_right (by omega)
              exact hnotF (heqF ▸ inter_subset_left)
            omega
          have hsub0 : ctx.A c0 ⊆ ctx.A cL := by
            have hsd : (ctx.A cL ∩ ctx.A c0).card + (ctx.A cL ∩ ctx.F).card = (ctx.A cL).card := by
              have hu : (ctx.A cL ∩ ctx.A c0) ∪ (ctx.A cL ∩ ctx.F) = ctx.A cL := by
                ext v; simp only [mem_union, mem_inter]; constructor
                · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
                · intro h; rcases mem_union.mp (hP_eq.symm ▸ ctx.hAsub cL h) with h0 | hF
                  · exact Or.inl ⟨h, h0⟩
                  · exact Or.inr ⟨h, hF⟩
              have hd : Disjoint (ctx.A cL ∩ ctx.A c0) (ctx.A cL ∩ ctx.F) :=
                disjoint_left.mpr fun v h1 h2 => disjoint_left.mp hA0_disjF (mem_inter.mp h1).2 (mem_inter.mp h2).2
              rw [← card_union_of_disjoint hd, hu]
            have heq0 : ctx.A cL ∩ ctx.A c0 = ctx.A c0 := eq_of_subset_of_card_le inter_subset_right (by omega)
            exact heq0 ▸ inter_subset_left
          exact ⟨hsub0, hAL_eq4, hwL4, hAF1⟩
        have ⟨h0_sub1, hA1_4, hw1_eq4, hA1F_1⟩ := hA0_sub_W8 c1 (mem_insert_self _ _) hW1_eq8
        -- Also A c0 ⊆ A c2 (if W c2 = 8 by hA0_sub_W8; if W c2 = 7 then A c2 ⊆ P \ F = A c0, size >= 3 => A c2 = A c0)!
        have h0_sub2 : ctx.A c0 ⊆ ctx.A c2 ∧ ctx.w c2 = 4 := by
          by_cases h28 : ctx.W c2 = 8
          · have h := hA0_sub_W8 c2 (mem_insert_of_mem (mem_singleton_self _)) h28
            exact ⟨h.1, h.2.2.1⟩
          · have h27 : ctx.W c2 = 7 := by omega
            have hst2 := ctx.stuck_W7_char hc2U h27 (hno c2 hc2U)
            have hsub0 : ctx.A c2 ⊆ ctx.A c0 := fun v hv => by
              rcases mem_union.mp (hP_eq.symm ▸ ctx.hAsub c2 hv) with h0 | hF
              · exact h0
              · exact absurd hF (hst2 v hv).2.1
            have hA2_3 : 3 ≤ (ctx.A c2).card := by have := (mem_filter.mp hc2L).2; dsimp only [W] at h27; omega
            have heq : ctx.A c2 = ctx.A c0 := eq_of_subset_of_card_le hsub0 (by omega)
            exact ⟨heq.symm.subset, by dsimp only [W] at h27; rw [heq] at h27; omega⟩
        -- So ALL 3 Light colors have w = 4 (a_L = 3 => a_H = 2) AND A c0 ⊆ A c1 ∩ A c2!
        have haH_eq2 : ∑ cH ∈ ctx.Heavy, ctx.a cH = 2 := by
          have hw0_eq4 : ctx.w c0 = 4 := by dsimp only [W] at hW0_7; omega
          have hwH : ∑ cH ∈ ctx.Heavy, ctx.w cH = 26 := by
            have hsp : ∑ cL ∈ ctx.Light, ctx.w cL + ∑ cH ∈ ctx.Heavy, ctx.w cH = 38 := by
              rw [← sum_union hdLH, huLH]; exact ctx.sum_w_eq_38
            have hLw : ∑ cL ∈ ctx.Light, ctx.w cL = 12 := by
              rw [hL_eq, sum_insert (by simp [hne01, hne20.symm]), sum_pair hne21.symm, hw0_eq4, hw1_eq4, h0_sub2.2]; norm_num
            omega
          omega
        have hA0_nd3 : ∀ v ∈ ctx.A c0, 3 ≤ ctx.need v := fun v hv0 => by
          rw [← ctx.hAdeg v (ctx.hAsub c0 hv0)]
          have hsub : ({c0, c1, c2} : Finset (Fin 7)) ⊆ univ.filter fun c => v ∈ ctx.A c :=
            insert_subset (mem_filter.mpr ⟨mem_univ c0, hv0⟩)
              (insert_subset (mem_filter.mpr ⟨mem_univ c1, h0_sub1 hv0⟩)
                (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ c2, h0_sub2.1 hv0⟩)))
          have hc3 := card_le_card hsub
          rw [card_insert_of_notMem (by simp [hne01, hne20.symm]), card_pair hne21.symm] at hc3; exact hc3
        -- At P = 5, |W0 ∩ P| <= 2, so A c0 (size 3) has >= 1 vertex v1 with d4 = 1!
        have hA0W1_pos : 1 ≤ ((ctx.A c0).filter fun v => ctx.d4 v = 1).card := by
          have hu : ((ctx.A c0).filter fun v => ctx.d4 v = 0) ∪ ((ctx.A c0).filter fun v => ctx.d4 v = 1) = ctx.A c0 := by
            ext v; simp only [mem_union, mem_filter]; constructor
            · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
            · intro hv; have := ctx.P_q_le3 (ctx.hAsub c0 hv); by_cases h0 : ctx.d4 v = 0; exact Or.inl ⟨hv, h0⟩; exact Or.inr ⟨hv, by omega⟩
          have hd : Disjoint ((ctx.A c0).filter fun v => ctx.d4 v = 0) ((ctx.A c0).filter fun v => ctx.d4 v = 1) :=
            disjoint_left.mpr fun v h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
          have h0le : ((ctx.A c0).filter fun v => ctx.d4 v = 0).card ≤ 2 :=
            (card_le_card fun v hv => mem_filter.mpr ⟨ctx.hAsub c0 (mem_filter.mp hv).1, (mem_filter.mp hv).2⟩).trans (by omega)
          have := card_union_of_disjoint hd; rw [hu] at this; omega
        obtain ⟨v1, hv1⟩ := card_pos.mp hA0W1_pos
        have hv1A0 := (mem_filter.mp hv1).1; have hv1d4 := (mem_filter.mp hv1).2
        obtain ⟨hv1d3, hv1d2, hv1nd4, hv1H1⟩ := hnd3_W1 v1 (ctx.hAsub c0 hv1A0) (hst0 v1 hv1A0).2.1 hv1d4 (hA0_nd3 v1 hv1A0)
        have hds_ge9 : 9 ≤ ctx.d2 ctx.s := by
          have := ctx.hsmax v1 (ctx.hAsub c0 hv1A0); change ctx.d2 v1 ≤ ctx.d2 ctx.s at this; omega
        have hnds3 : 3 ≤ ctx.need ctx.s := by
          have hnd := ctx.hneed_def ctx.s; rw [if_pos (ctx.hFsub ctx.hsF), if_pos ctx.hsF] at hnd
          change ctx.need ctx.s = ctx.d2 ctx.s - 6 at hnd; omega
        -- Pick the other F vertex f2 ∈ F.erase s!
        obtain ⟨f2, hf2_m⟩ := card_pos.mp (by rw [card_erase_of_mem ctx.hsF, hF_2]; omega : 0 < (ctx.F.erase ctx.s).card)
        have hnef2s : f2 ≠ ctx.s := (mem_erase.mp hf2_m).1; have hf2F := mem_of_mem_erase hf2_m
        have hne_sv1 : ctx.s ≠ v1 := fun h => (hst0 v1 hv1A0).2.1 (h ▸ ctx.hsF)
        by_cases h28 : ctx.W c2 = 8
        · -- W c2 = 8: sum_H |A| <= 2! s uses >= 1 Heavy slot, v1 uses >= 1 Heavy slot => sum_H |A| = 2,
          -- s MUST be in BOTH A c1 and A c2 (else s uses >= 2 Heavy slots => sum_H |A| >= 3)!
          -- Then f2 ∉ A c0, f2 ∉ A c1, f2 ∉ A c2, AND f2 ∉ A cH (all 2 Heavy slots used by s, v1!) => need f2 = 0 => d4 f2 = 0!
          -- Since f2 ∈ W0, A c0 (size 3) has <= 1 vertex in W0 => >= 2 vertices of A c0 in W1 => >= 2 Heavy slots + >= 1 for s = 3 > 2!
          have hHA_le2 : ∑ cH ∈ ctx.Heavy, (ctx.A cH).card ≤ 2 := by omega
          have h2_info := hA0_sub_W8 c2 (mem_insert_of_mem (mem_singleton_self _)) h28
          have hs_in12 : ctx.s ∈ ctx.A c1 ∧ ctx.s ∈ ctx.A c2 := by
            by_contra hnot
            have hLle1 : (ctx.Light.filter fun cL => ctx.s ∈ ctx.A cL).card ≤ 1 := by
              have hsub : ctx.Light.filter (fun cL => ctx.s ∈ ctx.A cL) ⊆ {c1, c2} := fun c hc => by
                have hcL := (mem_filter.mp hc).1; rw [hL_eq] at hcL
                rcases mem_insert.mp hcL with rfl | h'
                · exact absurd ctx.hsF (hst0 ctx.s (mem_filter.mp hc).2).2.1
                · exact h'
              have hne_pair : ctx.Light.filter (fun cL => ctx.s ∈ ctx.A cL) ≠ {c1, c2} := fun heq => by
                have h1 : c1 ∈ ctx.Light.filter fun cL => ctx.s ∈ ctx.A cL := heq.symm ▸ mem_insert_self c1 {c2}
                have h2 : c2 ∈ ctx.Light.filter fun cL => ctx.s ∈ ctx.A cL := heq.symm ▸ mem_insert_of_mem (mem_singleton_self c2)
                exact hnot ⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩
              have hlt : (ctx.Light.filter fun cL => ctx.s ∈ ctx.A cL).card < 2 := by
                have hle := card_le_card hsub; rw [card_pair hne21.symm] at hle
                by_contra hge; exact hne_pair (eq_of_subset_of_card_le hsub (by rw [card_pair hne21.symm]; omega))
              omega
            have hsH2 := hs_H_slots 1 hLle1
            have hpair := hHA_sum_ge {ctx.s, v1} (insert_subset (ctx.hFsub ctx.hsF) (singleton_subset_iff.mpr (ctx.hAsub c0 hv1A0)))
            rw [sum_pair hne_sv1] at hpair; omega
          have hf2_nA1 : f2 ∉ ctx.A c1 := fun h => by
            have hsub : ({ctx.s, f2} : Finset (Fin 13)) ⊆ ctx.A c1 ∩ ctx.F :=
              insert_subset (mem_inter.mpr ⟨hs_in12.1, ctx.hsF⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨h, hf2F⟩))
            have := card_le_card hsub; rw [card_pair hnef2s.symm] at this; omega
          have hf2_nA2 : f2 ∉ ctx.A c2 := fun h => by
            have hsub : ({ctx.s, f2} : Finset (Fin 13)) ⊆ ctx.A c2 ∩ ctx.F :=
              insert_subset (mem_inter.mpr ⟨hs_in12.2, ctx.hsF⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨h, hf2F⟩))
            have := card_le_card hsub; rw [card_pair hnef2s.symm] at this; omega
          have hf2_d40 : ctx.d4 f2 = 0 := by
            have hf2_H0 : (ctx.Heavy.filter fun cH => f2 ∈ ctx.A cH).card = 0 := by
              have hL2 : (ctx.Light.filter fun cL => ctx.s ∈ ctx.A cL).card ≤ 2 := by
                have hsub : ctx.Light.filter (fun cL => ctx.s ∈ ctx.A cL) ⊆ ctx.Light.erase c0 := fun c hc =>
                  mem_erase.mpr ⟨fun h => (hst0 ctx.s (h ▸ (mem_filter.mp hc).2)).2.1 ctx.hsF, (mem_filter.mp hc).1⟩
                exact (card_le_card hsub).trans (by rw [card_erase_of_mem hc0L, hL3])
              have hsH1 := hs_H_slots 2 hL2
              have hnef2v1 : f2 ≠ v1 := fun h => (hst0 v1 hv1A0).2.1 (h ▸ hf2F)
              have h3 := hHA_sum_ge {f2, ctx.s, v1} (insert_subset (ctx.hFsub hf2F)
                (insert_subset (ctx.hFsub ctx.hsF) (singleton_subset_iff.mpr (ctx.hAsub c0 hv1A0))))
              rw [sum_insert (by simp [hnef2s, hnef2v1]), sum_pair hne_sv1] at h3; omega
            have hf2_nd0 : ctx.need f2 = 0 := by
              rw [← ctx.hAdeg f2 (ctx.hFsub hf2F), card_eq_zero, eq_empty_iff_forall_notMem]
              intro c hc; have hf2A := (mem_filter.mp hc).2
              rcases ctx.hw_split c with h4 | h6
              · have hcL : c ∈ ctx.Light := mem_filter.mpr ⟨mem_univ c, h4⟩
                rw [hL_eq] at hcL
                rcases mem_insert.mp hcL with rfl | h'
                · exact (hst0 f2 hf2A).2.1 hf2F
                · rcases mem_insert.mp h' with rfl | h''
                  · exact hf2_nA1 hf2A
                  · rw [mem_singleton.mp h''] at hf2A; exact hf2_nA2 hf2A
              · have hmem : c ∈ ctx.Heavy.filter fun cH => f2 ∈ ctx.A cH := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ c, h6⟩, hf2A⟩
                rw [card_eq_zero.mp hf2_H0] at hmem; exact notMem_empty c hmem
            have hnd := ctx.hneed_def f2; rw [if_pos (ctx.hFsub hf2F), if_pos hf2F] at hnd
            change ctx.need f2 = ctx.d2 f2 - 6 at hnd
            have := ctx.deg12 f2; have := ctx.P_q_le3 (ctx.hFsub hf2F); omega
          -- Since f2 ∈ W0 ∩ F and |W0 ∩ P| <= 2, A c0 has <= 1 vertex in W0 => >= 2 vertices of A c0 in W1!
          have hA0W1_ge2 : 2 ≤ ((ctx.A c0).filter fun v => ctx.d4 v = 1).card := by
            have hu : ((ctx.A c0).filter fun v => ctx.d4 v = 0) ∪ ((ctx.A c0).filter fun v => ctx.d4 v = 1) = ctx.A c0 := by
              ext v; simp only [mem_union, mem_filter]; constructor
              · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
              · intro hv; have := ctx.P_q_le3 (ctx.hAsub c0 hv); by_cases h0 : ctx.d4 v = 0; exact Or.inl ⟨hv, h0⟩; exact Or.inr ⟨hv, by omega⟩
            have hd : Disjoint ((ctx.A c0).filter fun v => ctx.d4 v = 0) ((ctx.A c0).filter fun v => ctx.d4 v = 1) :=
              disjoint_left.mpr fun v h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
            have h0le : 1 + ((ctx.A c0).filter fun v => ctx.d4 v = 0).card ≤ 2 := by
              have hsub : insert f2 ((ctx.A c0).filter fun v => ctx.d4 v = 0) ⊆ ctx.P.filter fun v => ctx.d4 v = 0 :=
                insert_subset (mem_filter.mpr ⟨ctx.hFsub hf2F, hf2_d40⟩) fun v hv => mem_filter.mpr ⟨ctx.hAsub c0 (mem_filter.mp hv).1, (mem_filter.mp hv).2⟩
              have hn : f2 ∉ (ctx.A c0).filter fun v => ctx.d4 v = 0 := fun h => (hst0 f2 (mem_filter.mp h).1).2.1 hf2F
              have := card_le_card hsub; rw [card_insert_of_notMem hn] at this; omega
            have := card_union_of_disjoint hd; rw [hu] at this; omega
          have hL2 : (ctx.Light.filter fun cL => ctx.s ∈ ctx.A cL).card ≤ 2 := by
            have hsub : ctx.Light.filter (fun cL => ctx.s ∈ ctx.A cL) ⊆ ctx.Light.erase c0 := fun c hc =>
              mem_erase.mpr ⟨fun h => (hst0 ctx.s (h ▸ (mem_filter.mp hc).2)).2.1 ctx.hsF, (mem_filter.mp hc).1⟩
            exact (card_le_card hsub).trans (by rw [card_erase_of_mem hc0L, hL3])
          have hsH1 := hs_H_slots 2 hL2
          have hsub_tot := hHA_sum_ge (insert ctx.s ((ctx.A c0).filter fun v => ctx.d4 v = 1))
            (insert_subset (ctx.hFsub ctx.hsF) ((filter_subset _ _).trans (ctx.hAsub c0)))
          have hsn : ctx.s ∉ (ctx.A c0).filter fun v => ctx.d4 v = 1 := fun h => (hst0 ctx.s (mem_filter.mp h).1).2.1 ctx.hsF
          rw [sum_insert hsn] at hsub_tot
          have hsumW1 : ((ctx.A c0).filter fun v => ctx.d4 v = 1).card ≤
              ∑ v ∈ (ctx.A c0).filter fun v => ctx.d4 v = 1, (ctx.Heavy.filter fun cH => v ∈ ctx.A cH).card := by
            calc _ = ∑ _v ∈ (ctx.A c0).filter fun v => ctx.d4 v = 1, 1 := by simp
              _ ≤ _ := sum_le_sum fun v hv =>
                  (hnd3_W1 v (ctx.hAsub c0 (mem_filter.mp hv).1) (hst0 v (mem_filter.mp hv).1).2.1 (mem_filter.mp hv).2 (hA0_nd3 v (mem_filter.mp hv).1)).2.2.2
          omega
        · -- W c2 = 7: sum_H |A| <= 3! s ∉ A c0, s ∉ A c2 => s uses >= 2 Heavy slots (or >= 3 if s ∉ A c1)!
          have h27 : ctx.W c2 = 7 := by omega
          have hst2 := ctx.stuck_W7_char hc2U h27 (hno c2 hc2U)
          have hHA_le3 : ∑ cH ∈ ctx.Heavy, (ctx.A cH).card ≤ 3 := by omega
          have hs_in1 : ctx.s ∈ ctx.A c1 := by
            by_contra hns1
            have hL0 : (ctx.Light.filter fun cL => ctx.s ∈ ctx.A cL).card ≤ 0 := by
              rw [Nat.le_zero, card_eq_zero, eq_empty_iff_forall_notMem]; intro c hc
              have hcL := (mem_filter.mp hc).1; have hsA := (mem_filter.mp hc).2; rw [hL_eq] at hcL
              rcases mem_insert.mp hcL with rfl | h'
              · exact (hst0 ctx.s hsA).2.1 ctx.hsF
              · rcases mem_insert.mp h' with rfl | h''
                · exact hns1 hsA
                · rw [mem_singleton.mp h''] at hsA; exact (hst2 ctx.s hsA).2.1 ctx.hsF
            have hsH3 := hs_H_slots 0 hL0
            have hpair := hHA_sum_ge {ctx.s, v1} (insert_subset (ctx.hFsub ctx.hsF) (singleton_subset_iff.mpr (ctx.hAsub c0 hv1A0)))
            rw [sum_pair hne_sv1] at hpair; omega
          have hf2_nA1 : f2 ∉ ctx.A c1 := fun h => by
            have hsub : ({ctx.s, f2} : Finset (Fin 13)) ⊆ ctx.A c1 ∩ ctx.F :=
              insert_subset (mem_inter.mpr ⟨hs_in1, ctx.hsF⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨h, hf2F⟩))
            have := card_le_card hsub; rw [card_pair hnef2s.symm] at this; omega
          have hL1 : (ctx.Light.filter fun cL => ctx.s ∈ ctx.A cL).card ≤ 1 := by
            have hsub : ctx.Light.filter (fun cL => ctx.s ∈ ctx.A cL) ⊆ {c1} := fun c hc => by
              have hcL := (mem_filter.mp hc).1; have hsA := (mem_filter.mp hc).2; rw [hL_eq] at hcL
              rcases mem_insert.mp hcL with rfl | h'
              · exact absurd ctx.hsF (hst0 ctx.s hsA).2.1
              · rcases mem_insert.mp h' with hEq | h''
                · exact mem_singleton.mpr hEq
                · rw [mem_singleton.mp h''] at hsA; exact absurd ctx.hsF (hst2 ctx.s hsA).2.1
            exact (card_le_card hsub).trans (by rw [card_singleton])
          have hsH2 := hs_H_slots 1 hL1
          have hf2_d40 : ctx.d4 f2 = 0 := by
            have hf2_H0 : (ctx.Heavy.filter fun cH => f2 ∈ ctx.A cH).card = 0 := by
              have hnef2v1 : f2 ≠ v1 := fun h => (hst0 v1 hv1A0).2.1 (h ▸ hf2F)
              have h3 := hHA_sum_ge {f2, ctx.s, v1} (insert_subset (ctx.hFsub hf2F)
                (insert_subset (ctx.hFsub ctx.hsF) (singleton_subset_iff.mpr (ctx.hAsub c0 hv1A0))))
              rw [sum_insert (by simp [hnef2s, hnef2v1]), sum_pair hne_sv1] at h3; omega
            have hf2_nd0 : ctx.need f2 = 0 := by
              rw [← ctx.hAdeg f2 (ctx.hFsub hf2F), card_eq_zero, eq_empty_iff_forall_notMem]
              intro c hc; have hf2A := (mem_filter.mp hc).2
              rcases ctx.hw_split c with h4 | h6
              · have hcL : c ∈ ctx.Light := mem_filter.mpr ⟨mem_univ c, h4⟩; rw [hL_eq] at hcL
                rcases mem_insert.mp hcL with rfl | h'
                · exact (hst0 f2 hf2A).2.1 hf2F
                · rcases mem_insert.mp h' with rfl | h''
                  · exact hf2_nA1 hf2A
                  · rw [mem_singleton.mp h''] at hf2A; exact (hst2 f2 hf2A).2.1 hf2F
              · have hmem : c ∈ ctx.Heavy.filter fun cH => f2 ∈ ctx.A cH := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ c, h6⟩, hf2A⟩
                rw [card_eq_zero.mp hf2_H0] at hmem; exact notMem_empty c hmem
            have hnd := ctx.hneed_def f2; rw [if_pos (ctx.hFsub hf2F), if_pos hf2F] at hnd
            change ctx.need f2 = ctx.d2 f2 - 6 at hnd
            have := ctx.deg12 f2; have := ctx.P_q_le3 (ctx.hFsub hf2F); omega
          have hA0W1_ge2 : 2 ≤ ((ctx.A c0).filter fun v => ctx.d4 v = 1).card := by
            have hu : ((ctx.A c0).filter fun v => ctx.d4 v = 0) ∪ ((ctx.A c0).filter fun v => ctx.d4 v = 1) = ctx.A c0 := by
              ext v; simp only [mem_union, mem_filter]; constructor
              · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
              · intro hv; have := ctx.P_q_le3 (ctx.hAsub c0 hv); by_cases h0 : ctx.d4 v = 0; exact Or.inl ⟨hv, h0⟩; exact Or.inr ⟨hv, by omega⟩
            have hd : Disjoint ((ctx.A c0).filter fun v => ctx.d4 v = 0) ((ctx.A c0).filter fun v => ctx.d4 v = 1) :=
              disjoint_left.mpr fun v h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
            have h0le : 1 + ((ctx.A c0).filter fun v => ctx.d4 v = 0).card ≤ 2 := by
              have hsub : insert f2 ((ctx.A c0).filter fun v => ctx.d4 v = 0) ⊆ ctx.P.filter fun v => ctx.d4 v = 0 :=
                insert_subset (mem_filter.mpr ⟨ctx.hFsub hf2F, hf2_d40⟩) fun v hv => mem_filter.mpr ⟨ctx.hAsub c0 (mem_filter.mp hv).1, (mem_filter.mp hv).2⟩
              have hn : f2 ∉ (ctx.A c0).filter fun v => ctx.d4 v = 0 := fun h => (hst0 f2 (mem_filter.mp h).1).2.1 hf2F
              have := card_le_card hsub; rw [card_insert_of_notMem hn] at this; omega
            have := card_union_of_disjoint hd; rw [hu] at this; omega
          have hsub_tot := hHA_sum_ge (insert ctx.s ((ctx.A c0).filter fun v => ctx.d4 v = 1))
            (insert_subset (ctx.hFsub ctx.hsF) ((filter_subset _ _).trans (ctx.hAsub c0)))
          have hsn : ctx.s ∉ (ctx.A c0).filter fun v => ctx.d4 v = 1 := fun h => (hst0 ctx.s (mem_filter.mp h).1).2.1 ctx.hsF
          rw [sum_insert hsn] at hsub_tot
          have hsumW1 : ((ctx.A c0).filter fun v => ctx.d4 v = 1).card ≤
              ∑ v ∈ (ctx.A c0).filter fun v => ctx.d4 v = 1, (ctx.Heavy.filter fun cH => v ∈ ctx.A cH).card := by
            calc _ = ∑ _v ∈ (ctx.A c0).filter fun v => ctx.d4 v = 1, 1 := by simp
              _ ≤ _ := sum_le_sum fun v hv =>
                  (hnd3_W1 v (ctx.hAsub c0 (mem_filter.mp hv).1) (hst0 v (mem_filter.mp hv).1).2.1 (mem_filter.mp hv).2 (hA0_nd3 v (mem_filter.mp hv).1)).2.2.2
          omega
      · -- Case 2: P = 6! Notice |W0 ∩ P| <= 1!
        have hP6eq : ctx.P.card = 6 := by omega
        have hW0_le1 : (ctx.P.filter fun v => ctx.d4 v = 0).card ≤ 1 := by omega
        -- Helper: if 2 <= |(P \ F).filter (fun v => 3 <= LightA(v))|, then >= 1 has d4 = 1 (so need = 4, d2 s >= 9, need s >= 3)
        -- AND sum_H |A| >= (k_W1) + (need s - LightA(s))!
        -- First split: 3 <= F.card vs F.card = 2!
        by_cases hF3 : 3 ≤ ctx.F.card
        · -- Subcase 2a: P = 6, F.card = 3, A c0.card = 3, w c0 = 4, P = A c0 ⊔ F!
          have hA0_3 : (ctx.A c0).card = 3 := by omega
          have hF_3 : ctx.F.card = 3 := by omega
          have hP_eq : ctx.A c0 ∪ ctx.F = ctx.P := eq_of_subset_of_card_le (union_subset (ctx.hAsub c0) ctx.hFsub)
            (by rw [card_union_of_disjoint hA0_disjF]; omega)
          -- d2 s >= 9 (if d2 s <= 8, hds8_nd gives sum_P need <= 12 + 1 - 3 = 10 => sumW <= 48 < 49!)
          have hds9 : 9 ≤ ctx.d2 ctx.s := by
            by_contra hlt; have := hds8_nd (by omega); omega
          have hnds3 : 3 ≤ ctx.need ctx.s := by
            have hnd := ctx.hneed_def ctx.s; rw [if_pos (ctx.hFsub ctx.hsF), if_pos ctx.hsF] at hnd
            change ctx.need ctx.s = ctx.d2 ctx.s - 6 at hnd; omega
          have hL2s : (ctx.Light.filter fun cL => ctx.s ∈ ctx.A cL).card ≤ 2 := by
            have hsub : ctx.Light.filter (fun cL => ctx.s ∈ ctx.A cL) ⊆ ctx.Light.erase c0 := fun c hc =>
              mem_erase.mpr ⟨fun h => (hst0 ctx.s (h ▸ (mem_filter.mp hc).2)).2.1 ctx.hsF, (mem_filter.mp hc).1⟩
            exact (card_le_card hsub).trans (by rw [card_erase_of_mem hc0L, hL3])
          have hex_sH : ∃ cH ∈ ctx.Heavy, ctx.s ∈ ctx.A cH := by
            have hpos := hs_H_slots 2 hL2s
            obtain ⟨cH, hcH⟩ := card_pos.mp (by omega : 0 < (ctx.Heavy.filter fun cH => ctx.s ∈ ctx.A cH).card)
            exact ⟨cH, (mem_filter.mp hcH).1, (mem_filter.mp hcH).2⟩
          -- For any cL ∈ {c1, c2} with W cL = 8: |A cL ∩ A c0| >= 2 (if s ∉ A cL) and = 3 (if s ∈ A cL, since |A cL ∩ F| = 1)!
          have hL_inter_A0 : ∀ cL ∈ ({c1, c2} : Finset (Fin 7)), ctx.W cL = 8 →
              (ctx.s ∈ ctx.A cL → ctx.A c0 ⊆ ctx.A cL) ∧ (ctx.s ∉ ctx.A cL → 2 ≤ (ctx.A cL ∩ ctx.A c0).card) := fun cL hcL hWL8 => by
            have hcLL : cL ∈ ctx.Light := by rcases mem_insert.mp hcL with rfl | h'; exact hc1L; rw [mem_singleton.mp h']; exact hc2L
            have hAL4 : 4 ≤ (ctx.A cL).card := by have := (mem_filter.mp hcLL).2; dsimp only [W] at hWL8; omega
            have hsp : (ctx.A cL ∩ ctx.A c0).card + (ctx.A cL ∩ ctx.F).card = (ctx.A cL).card := by
              have hu : (ctx.A cL ∩ ctx.A c0) ∪ (ctx.A cL ∩ ctx.F) = ctx.A cL := by
                ext v; simp only [mem_union, mem_inter]; constructor
                · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
                · intro h; rcases mem_union.mp (hP_eq.symm ▸ ctx.hAsub cL h) with h0 | hF; exact Or.inl ⟨h, h0⟩; exact Or.inr ⟨h, hF⟩
              have hd : Disjoint (ctx.A cL ∩ ctx.A c0) (ctx.A cL ∩ ctx.F) :=
                disjoint_left.mpr fun v h1 h2 => disjoint_left.mp hA0_disjF (mem_inter.mp h1).2 (mem_inter.mp h2).2
              rw [← card_union_of_disjoint hd, hu]
            refine ⟨fun hsAL => ?_, fun hnsAL => ?_⟩
            · have hAF_le1 : (ctx.A cL ∩ ctx.F).card ≤ 1 := by
                by_contra h2; exact hno_s_2F cL hcL hWL8 hsAL (by omega) hex_sH
              have heq0 : ctx.A cL ∩ ctx.A c0 = ctx.A c0 := eq_of_subset_of_card_le inter_subset_right (by omega)
              exact heq0 ▸ inter_subset_left
            · have hAF_le2 : (ctx.A cL ∩ ctx.F).card ≤ 2 := by
                have hsub : ctx.A cL ∩ ctx.F ⊆ ctx.F.erase ctx.s := fun v hv =>
                  mem_erase.mpr ⟨fun h => hnsAL (h ▸ (mem_inter.mp hv).1), (mem_inter.mp hv).2⟩
                exact (card_le_card hsub).trans (by rw [card_erase_of_mem ctx.hsF, hF_3])
              omega
          -- Count how many vertices of A c0 lie in BOTH A c1 and A c2 (each has need >= 3)!
          -- Every such vertex in W1 uses >= 1 Heavy slot; plus s uses >= (3 - LightA(s)) Heavy slots!
          have hM1 := hL_inter_A0 c1 (mem_insert_self _ _) hW1_eq8
          by_cases h27 : ctx.W c2 = 7
          · -- W c2 = 7 => A c2 = A c0, sum_H |A| <= 3!
            have hst2 := ctx.stuck_W7_char hc2U h27 (hno c2 hc2U)
            have hA2_eq0 : ctx.A c2 = ctx.A c0 := eq_of_subset_of_card_le (fun v hv => by
              rcases mem_union.mp (hP_eq.symm ▸ ctx.hAsub c2 hv) with h0 | hF
              · exact h0
              · exact absurd hF (hst2 v hv).2.1) (by have := (mem_filter.mp hc2L).2; dsimp only [W] at h27; omega)
            have hHA_le3 : ∑ cH ∈ ctx.Heavy, (ctx.A cH).card ≤ 3 := by omega
            by_cases hs1 : ctx.s ∈ ctx.A c1
            · -- A c0 ⊆ A c1, A c2 = A c0 => all 3 of A c0 have need >= 3 => >= 2 in W1 => >= 2 Heavy slots + >= 2 for s = 4 > 3!
              have hsub1 := hM1.1 hs1
              have hL1 : (ctx.Light.filter fun cL => ctx.s ∈ ctx.A cL).card ≤ 1 := by
                have hsub : ctx.Light.filter (fun cL => ctx.s ∈ ctx.A cL) ⊆ {c1} := fun c hc => by
                  have hcL := (mem_filter.mp hc).1; have hsA := (mem_filter.mp hc).2; rw [hL_eq] at hcL
                  rcases mem_insert.mp hcL with rfl | h'
                  · exact absurd ctx.hsF (hst0 ctx.s hsA).2.1
                  · rcases mem_insert.mp h' with hEq | h''; exact mem_singleton.mpr hEq
                    rw [mem_singleton.mp h''] at hsA; exact absurd ctx.hsF (hst2 ctx.s hsA).2.1
                exact (card_le_card hsub).trans (by rw [card_singleton])
              have hsH2 := hs_H_slots 1 hL1
              have hA0W1_ge2 : 2 ≤ ((ctx.A c0).filter fun v => ctx.d4 v = 1).card := by
                have hu : ((ctx.A c0).filter fun v => ctx.d4 v = 0) ∪ ((ctx.A c0).filter fun v => ctx.d4 v = 1) = ctx.A c0 := by
                  ext v; simp only [mem_union, mem_filter]; constructor
                  · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
                  · intro hv; have := ctx.P_q_le3 (ctx.hAsub c0 hv); by_cases h0 : ctx.d4 v = 0; exact Or.inl ⟨hv, h0⟩; exact Or.inr ⟨hv, by omega⟩
                have hd : Disjoint ((ctx.A c0).filter fun v => ctx.d4 v = 0) ((ctx.A c0).filter fun v => ctx.d4 v = 1) :=
                  disjoint_left.mpr fun v h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
                have h0le : ((ctx.A c0).filter fun v => ctx.d4 v = 0).card ≤ 1 :=
                  (card_le_card fun v hv => mem_filter.mpr ⟨ctx.hAsub c0 (mem_filter.mp hv).1, (mem_filter.mp hv).2⟩).trans hW0_le1
                have := card_union_of_disjoint hd; rw [hu] at this; omega
              have hsub_tot := hHA_sum_ge (insert ctx.s ((ctx.A c0).filter fun v => ctx.d4 v = 1))
                (insert_subset (ctx.hFsub ctx.hsF) ((filter_subset _ _).trans (ctx.hAsub c0)))
              have hsn : ctx.s ∉ (ctx.A c0).filter fun v => ctx.d4 v = 1 := fun h => (hst0 ctx.s (mem_filter.mp h).1).2.1 ctx.hsF
              rw [sum_insert hsn] at hsub_tot
              have hsumW1 : ((ctx.A c0).filter fun v => ctx.d4 v = 1).card ≤
                  ∑ v ∈ (ctx.A c0).filter fun v => ctx.d4 v = 1, (ctx.Heavy.filter fun cH => v ∈ ctx.A cH).card := by
                calc _ = ∑ _v ∈ (ctx.A c0).filter fun v => ctx.d4 v = 1, 1 := by simp
                  _ ≤ _ := sum_le_sum fun v hv => by
                      have hv0 := (mem_filter.mp hv).1
                      have hnd3 : 3 ≤ ctx.need v := by
                        rw [← ctx.hAdeg v (ctx.hAsub c0 hv0)]
                        have hsub : ({c0, c1, c2} : Finset (Fin 7)) ⊆ univ.filter fun c => v ∈ ctx.A c :=
                          insert_subset (mem_filter.mpr ⟨mem_univ c0, hv0⟩)
                            (insert_subset (mem_filter.mpr ⟨mem_univ c1, hsub1 hv0⟩)
                              (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ c2, hA2_eq0.symm ▸ hv0⟩)))
                        have hc3 := card_le_card hsub; rw [card_insert_of_notMem (by simp [hne01, hne20.symm]), card_pair hne21.symm] at hc3; exact hc3
                      exact (hnd3_W1 v (ctx.hAsub c0 hv0) (hst0 v hv0).2.1 (mem_filter.mp hv).2 hnd3).2.2.2
              omega
            · -- s ∉ A c1 => s uses >= 3 Heavy slots, AND |A c1 ∩ A c0| >= 2 => >= 1 vertex in W1 uses >= 1 Heavy slot => 4 > 3!
              have h2 := hM1.2 hs1
              have hL0 : (ctx.Light.filter fun cL => ctx.s ∈ ctx.A cL).card ≤ 0 := by
                rw [Nat.le_zero, card_eq_zero, eq_empty_iff_forall_notMem]; intro c hc
                have hcL := (mem_filter.mp hc).1; have hsA := (mem_filter.mp hc).2; rw [hL_eq] at hcL
                rcases mem_insert.mp hcL with rfl | h'
                · exact (hst0 ctx.s hsA).2.1 ctx.hsF
                · rcases mem_insert.mp h' with rfl | h''; exact hs1 hsA
                  rw [mem_singleton.mp h''] at hsA; exact (hst2 ctx.s hsA).2.1 ctx.hsF
              have hsH3 := hs_H_slots 0 hL0
              have hW1_pos : 1 ≤ ((ctx.A c1 ∩ ctx.A c0).filter fun v => ctx.d4 v = 1).card := by
                have hu : ((ctx.A c1 ∩ ctx.A c0).filter fun v => ctx.d4 v = 0) ∪ ((ctx.A c1 ∩ ctx.A c0).filter fun v => ctx.d4 v = 1) = ctx.A c1 ∩ ctx.A c0 := by
                  ext v; simp only [mem_union, mem_filter]; constructor
                  · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
                  · intro hv; have := ctx.P_q_le3 (ctx.hAsub c0 (mem_inter.mp hv).2); by_cases h0 : ctx.d4 v = 0; exact Or.inl ⟨hv, h0⟩; exact Or.inr ⟨hv, by omega⟩
                have hd : Disjoint ((ctx.A c1 ∩ ctx.A c0).filter fun v => ctx.d4 v = 0) ((ctx.A c1 ∩ ctx.A c0).filter fun v => ctx.d4 v = 1) :=
                  disjoint_left.mpr fun v h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
                have h0le : ((ctx.A c1 ∩ ctx.A c0).filter fun v => ctx.d4 v = 0).card ≤ 1 :=
                  (card_le_card fun v hv => mem_filter.mpr ⟨ctx.hAsub c0 (mem_inter.mp (mem_filter.mp hv).1).2, (mem_filter.mp hv).2⟩).trans hW0_le1
                have := card_union_of_disjoint hd; rw [hu] at this; omega
              obtain ⟨v1, hv1⟩ := card_pos.mp hW1_pos
              have hv1_1 := (mem_inter.mp (mem_filter.mp hv1).1).1; have hv1_0 := (mem_inter.mp (mem_filter.mp hv1).1).2
              have hnd3 : 3 ≤ ctx.need v1 := by
                rw [← ctx.hAdeg v1 (ctx.hAsub c0 hv1_0)]
                have hsub : ({c0, c1, c2} : Finset (Fin 7)) ⊆ univ.filter fun c => v1 ∈ ctx.A c :=
                  insert_subset (mem_filter.mpr ⟨mem_univ c0, hv1_0⟩)
                    (insert_subset (mem_filter.mpr ⟨mem_univ c1, hv1_1⟩)
                      (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ c2, hA2_eq0.symm ▸ hv1_0⟩)))
                have hc3 := card_le_card hsub; rw [card_insert_of_notMem (by simp [hne01, hne20.symm]), card_pair hne21.symm] at hc3; exact hc3
              have hv1H := (hnd3_W1 v1 (ctx.hAsub c0 hv1_0) (hst0 v1 hv1_0).2.1 (mem_filter.mp hv1).2 hnd3).2.2.2
              have hpair := hHA_sum_ge {ctx.s, v1} (insert_subset (ctx.hFsub ctx.hsF) (singleton_subset_iff.mpr (ctx.hAsub c0 hv1_0)))
              have hne_sv1 : ctx.s ≠ v1 := fun h => (hst0 v1 hv1_0).2.1 (h ▸ ctx.hsF)
              rw [sum_pair hne_sv1] at hpair; omega
          · -- W c2 = 8: sum_H |A| <= 2!
            have h28 : ctx.W c2 = 8 := by omega
            have hHA_le2 : ∑ cH ∈ ctx.Heavy, (ctx.A cH).card ≤ 2 := by omega
            have hM2 := hL_inter_A0 c2 (mem_insert_of_mem (mem_singleton_self _)) h28
            by_cases hs12 : ctx.s ∈ ctx.A c1 ∧ ctx.s ∈ ctx.A c2
            · -- A c0 ⊆ A c1 ∩ A c2 => >= 2 vertices of A c0 in W1 (>= 2 Heavy slots) + >= 1 for s = 3 > 2!
              have hsub1 := hM1.1 hs12.1; have hsub2 := hM2.1 hs12.2
              have hsH1 := hs_H_slots 2 hL2s
              have hA0W1_ge2 : 2 ≤ ((ctx.A c0).filter fun v => ctx.d4 v = 1).card := by
                have hu : ((ctx.A c0).filter fun v => ctx.d4 v = 0) ∪ ((ctx.A c0).filter fun v => ctx.d4 v = 1) = ctx.A c0 := by
                  ext v; simp only [mem_union, mem_filter]; constructor
                  · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
                  · intro hv; have := ctx.P_q_le3 (ctx.hAsub c0 hv); by_cases h0 : ctx.d4 v = 0; exact Or.inl ⟨hv, h0⟩; exact Or.inr ⟨hv, by omega⟩
                have hd : Disjoint ((ctx.A c0).filter fun v => ctx.d4 v = 0) ((ctx.A c0).filter fun v => ctx.d4 v = 1) :=
                  disjoint_left.mpr fun v h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
                have h0le : ((ctx.A c0).filter fun v => ctx.d4 v = 0).card ≤ 1 :=
                  (card_le_card fun v hv => mem_filter.mpr ⟨ctx.hAsub c0 (mem_filter.mp hv).1, (mem_filter.mp hv).2⟩).trans hW0_le1
                have := card_union_of_disjoint hd; rw [hu] at this; omega
              have hsub_tot := hHA_sum_ge (insert ctx.s ((ctx.A c0).filter fun v => ctx.d4 v = 1))
                (insert_subset (ctx.hFsub ctx.hsF) ((filter_subset _ _).trans (ctx.hAsub c0)))
              have hsn : ctx.s ∉ (ctx.A c0).filter fun v => ctx.d4 v = 1 := fun h => (hst0 ctx.s (mem_filter.mp h).1).2.1 ctx.hsF
              rw [sum_insert hsn] at hsub_tot
              have hsumW1 : ((ctx.A c0).filter fun v => ctx.d4 v = 1).card ≤
                  ∑ v ∈ (ctx.A c0).filter fun v => ctx.d4 v = 1, (ctx.Heavy.filter fun cH => v ∈ ctx.A cH).card := by
                calc _ = ∑ _v ∈ (ctx.A c0).filter fun v => ctx.d4 v = 1, 1 := by simp
                  _ ≤ _ := sum_le_sum fun v hv => by
                      have hv0 := (mem_filter.mp hv).1
                      have hnd3 : 3 ≤ ctx.need v := by
                        rw [← ctx.hAdeg v (ctx.hAsub c0 hv0)]
                        have hsub : ({c0, c1, c2} : Finset (Fin 7)) ⊆ univ.filter fun c => v ∈ ctx.A c :=
                          insert_subset (mem_filter.mpr ⟨mem_univ c0, hv0⟩)
                            (insert_subset (mem_filter.mpr ⟨mem_univ c1, hsub1 hv0⟩)
                              (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ c2, hsub2 hv0⟩)))
                        have hc3 := card_le_card hsub; rw [card_insert_of_notMem (by simp [hne01, hne20.symm]), card_pair hne21.symm] at hc3; exact hc3
                      exact (hnd3_W1 v (ctx.hAsub c0 hv0) (hst0 v hv0).2.1 (mem_filter.mp hv).2 hnd3).2.2.2
              omega
            · -- At least one of c1, c2 misses s => s uses >= 2 Heavy slots!
              -- And |(A c1 ∩ A c2) ∩ A c0| >= 1 (if BOTH miss s: s uses >= 3 > 2! If one contains s, A c0 ⊆ that one and the other has >= 2 in A c0 => >= 2 in A c0 ∩ A c1 ∩ A c2 => >= 1 in W1 => >= 1 Heavy slot + >= 2 for s = 3 > 2!)
              have hLle1 : (ctx.Light.filter fun cL => ctx.s ∈ ctx.A cL).card ≤ 1 := by
                have hsub : ctx.Light.filter (fun cL => ctx.s ∈ ctx.A cL) ⊆ {c1, c2} := fun c hc => by
                  have hcL := (mem_filter.mp hc).1; rw [hL_eq] at hcL
                  rcases mem_insert.mp hcL with rfl | h'; exact absurd ctx.hsF (hst0 ctx.s (mem_filter.mp hc).2).2.1; exact h'
                have hne_pair : ctx.Light.filter (fun cL => ctx.s ∈ ctx.A cL) ≠ {c1, c2} := fun heq => by
                  have h1 : c1 ∈ ctx.Light.filter fun cL => ctx.s ∈ ctx.A cL := heq.symm ▸ mem_insert_self c1 {c2}
                  have h2 : c2 ∈ ctx.Light.filter fun cL => ctx.s ∈ ctx.A cL := heq.symm ▸ mem_insert_of_mem (mem_singleton_self c2)
                  exact hs12 ⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩
                have hle := card_le_card hsub; rw [card_pair hne21.symm] at hle
                by_contra hge; exact hne_pair (eq_of_subset_of_card_le hsub (by rw [card_pair hne21.symm]; omega))
              have hsH2 := hs_H_slots 1 hLle1
              have h3in_ge2 : 2 ≤ (ctx.A c1 ∩ ctx.A c2 ∩ ctx.A c0).card := by
                by_cases hs1 : ctx.s ∈ ctx.A c1
                · have hns2 : ctx.s ∉ ctx.A c2 := fun h => hs12 ⟨hs1, h⟩
                  have hsub1 := hM1.1 hs1; have h2 := hM2.2 hns2
                  have hsub : ctx.A c2 ∩ ctx.A c0 ⊆ ctx.A c1 ∩ ctx.A c2 ∩ ctx.A c0 := fun v hv =>
                    mem_inter.mpr ⟨mem_inter.mpr ⟨hsub1 (mem_inter.mp hv).2, (mem_inter.mp hv).1⟩, (mem_inter.mp hv).2⟩
                  exact h2.trans (card_le_card hsub)
                · by_cases hs2 : ctx.s ∈ ctx.A c2
                  · have hsub2 := hM2.1 hs2; have h2 := hM1.2 hs1
                    have hsub : ctx.A c1 ∩ ctx.A c0 ⊆ ctx.A c1 ∩ ctx.A c2 ∩ ctx.A c0 := fun v hv =>
                      mem_inter.mpr ⟨mem_inter.mpr ⟨(mem_inter.mp hv).1, hsub2 (mem_inter.mp hv).2⟩, (mem_inter.mp hv).2⟩
                    exact h2.trans (card_le_card hsub)
                  · exfalso
                    have hL0 : (ctx.Light.filter fun cL => ctx.s ∈ ctx.A cL).card ≤ 0 := by
                      rw [Nat.le_zero, card_eq_zero, eq_empty_iff_forall_notMem]; intro c hc
                      have hcL := (mem_filter.mp hc).1; have hsA := (mem_filter.mp hc).2; rw [hL_eq] at hcL
                      rcases mem_insert.mp hcL with rfl | h'; exact (hst0 ctx.s hsA).2.1 ctx.hsF
                      rcases mem_insert.mp h' with rfl | h''; exact hs1 hsA
                      rw [mem_singleton.mp h''] at hsA; exact hs2 hsA
                    have := hs_H_slots 0 hL0; have := hHA_sum_ge {ctx.s} (singleton_subset_iff.mpr (ctx.hFsub ctx.hsF))
                    rw [sum_singleton] at this; omega
              have hW1_pos : 1 ≤ ((ctx.A c1 ∩ ctx.A c2 ∩ ctx.A c0).filter fun v => ctx.d4 v = 1).card := by
                let Q := ctx.A c1 ∩ ctx.A c2 ∩ ctx.A c0
                have hu : (Q.filter fun v => ctx.d4 v = 0) ∪ (Q.filter fun v => ctx.d4 v = 1) = Q := by
                  ext v; simp only [mem_union, mem_filter]; constructor
                  · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
                  · intro hv; have := ctx.P_q_le3 (ctx.hAsub c0 (mem_inter.mp hv).2); by_cases h0 : ctx.d4 v = 0; exact Or.inl ⟨hv, h0⟩; exact Or.inr ⟨hv, by omega⟩
                have hd : Disjoint (Q.filter fun v => ctx.d4 v = 0) (Q.filter fun v => ctx.d4 v = 1) :=
                  disjoint_left.mpr fun v h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
                have h0le : (Q.filter fun v => ctx.d4 v = 0).card ≤ 1 :=
                  (card_le_card fun v hv => mem_filter.mpr ⟨ctx.hAsub c0 (mem_inter.mp (mem_filter.mp hv).1).2, (mem_filter.mp hv).2⟩).trans hW0_le1
                have := card_union_of_disjoint hd; rw [hu] at this; change 2 ≤ Q.card at h3in_ge2; change 1 ≤ (Q.filter fun v => ctx.d4 v = 1).card; omega
              obtain ⟨v1, hv1⟩ := card_pos.mp hW1_pos
              have hv1_0 := (mem_inter.mp (mem_filter.mp hv1).1).2
              have hv1_1 := (mem_inter.mp (mem_inter.mp (mem_filter.mp hv1).1).1).1
              have hv1_2 := (mem_inter.mp (mem_inter.mp (mem_filter.mp hv1).1).1).2
              have hnd3 : 3 ≤ ctx.need v1 := by
                rw [← ctx.hAdeg v1 (ctx.hAsub c0 hv1_0)]
                have hsub : ({c0, c1, c2} : Finset (Fin 7)) ⊆ univ.filter fun c => v1 ∈ ctx.A c :=
                  insert_subset (mem_filter.mpr ⟨mem_univ c0, hv1_0⟩)
                    (insert_subset (mem_filter.mpr ⟨mem_univ c1, hv1_1⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ c2, hv1_2⟩)))
                have hc3 := card_le_card hsub; rw [card_insert_of_notMem (by simp [hne01, hne20.symm]), card_pair hne21.symm] at hc3; exact hc3
              have hv1H := (hnd3_W1 v1 (ctx.hAsub c0 hv1_0) (hst0 v1 hv1_0).2.1 (mem_filter.mp hv1).2 hnd3).2.2.2
              have hpair := hHA_sum_ge {ctx.s, v1} (insert_subset (ctx.hFsub ctx.hsF) (singleton_subset_iff.mpr (ctx.hAsub c0 hv1_0)))
              have hne_sv1 : ctx.s ≠ v1 := fun h => (hst0 v1 hv1_0).2.1 (h ▸ ctx.hsF)
              rw [sum_pair hne_sv1] at hpair; omega
        · -- Subcase 2b: P = 6, F.card = 2!
          have hF_2 : ctx.F.card = 2 := by omega
          by_cases haH3 : 3 ≤ ∑ cH ∈ ctx.Heavy, ctx.a cH
          · -- Subcase 2b-i: a_H >= 3 (some Light color has w = 3)!
            -- sum_L |A| = 1 + W c2 + a_H >= 11 (if W c2=7) or >= 12 (if W c2=8); sum_H |A| <= 12 - a_H - W c2 (<=2 or <=1)!
            -- Helper: sum_{v ∈ P \ F} LightA(v) + sum_{v ∈ F} LightA(v) = sum_L |A|!
            have hLA_sum : ∑ v ∈ ctx.P \ ctx.F, (ctx.Light.filter fun cL => v ∈ ctx.A cL).card +
                ∑ v ∈ ctx.F, (ctx.Light.filter fun cL => v ∈ ctx.A cL).card = ∑ cL ∈ ctx.Light, (ctx.A cL).card := by
              have htot : ∑ v ∈ ctx.P, (ctx.Light.filter fun cL => v ∈ ctx.A cL).card = ∑ cL ∈ ctx.Light, (ctx.A cL).card := by
                calc ∑ v ∈ ctx.P, (ctx.Light.filter fun cL => v ∈ ctx.A cL).card
                    = ∑ v ∈ ctx.P, ∑ cL ∈ ctx.Light, if v ∈ ctx.A cL then 1 else 0 := sum_congr rfl fun _ _ => by rw [sum_boole, Nat.cast_id]
                  _ = ∑ cL ∈ ctx.Light, ∑ v ∈ ctx.P, if v ∈ ctx.A cL then 1 else 0 := sum_comm
                  _ = ∑ cL ∈ ctx.Light, (ctx.A cL).card := sum_congr rfl fun cL _ => by
                      rw [sum_boole, Nat.cast_id]; congr 1; ext v; simp only [mem_filter, and_iff_right_iff_imp]; exact fun h => ctx.hAsub cL h
              rw [← htot]; conv_rhs => rw [← union_sdiff_of_subset ctx.hFsub]
              rw [sum_union disjoint_sdiff_self_right, add_comm]
            have hPF4 : (ctx.P \ ctx.F).card = 4 := by rw [card_sdiff_of_subset ctx.hFsub, hP6eq, hF_2]
            -- Count Q3 := (P \ F).filter (fun v => 3 <= LightA(v)): sum_{P\F} LightA <= 2 * 4 + Q3.card = 8 + Q3.card!
            let Q3 := (ctx.P \ ctx.F).filter fun v => 3 ≤ (ctx.Light.filter fun cL => v ∈ ctx.A cL).card
            have hQ3_lb : ∑ v ∈ ctx.P \ ctx.F, (ctx.Light.filter fun cL => v ∈ ctx.A cL).card ≤ 8 + Q3.card := by
              have hpt : ∀ v ∈ ctx.P \ ctx.F, (ctx.Light.filter fun cL => v ∈ ctx.A cL).card ≤
                  2 + if 3 ≤ (ctx.Light.filter fun cL => v ∈ ctx.A cL).card then 1 else 0 := fun v _ => by
                have hle3 : (ctx.Light.filter fun cL => v ∈ ctx.A cL).card ≤ 3 := (card_le_card (filter_subset _ _)).trans (by omega)
                split_ifs <;> omega
              have hs := sum_le_sum hpt
              rw [sum_add_distrib, sum_const, smul_eq_mul, hPF4, sum_boole, Nat.cast_id] at hs; exact hs
            have hQ3_W1 : 2 ≤ Q3.card → ∃ v1 ∈ Q3, ctx.d4 v1 = 1 ∧ 1 ≤ (ctx.Heavy.filter fun cH => v1 ∈ ctx.A cH).card ∧ 9 ≤ ctx.d2 ctx.s := fun h2 => by
              have hu : (Q3.filter fun v => ctx.d4 v = 0) ∪ (Q3.filter fun v => ctx.d4 v = 1) = Q3 := by
                ext v; simp only [mem_union, mem_filter]; constructor
                · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
                · intro hv; have := ctx.P_q_le3 (mem_sdiff.mp (mem_filter.mp hv).1).1; by_cases h0 : ctx.d4 v = 0; exact Or.inl ⟨hv, h0⟩; exact Or.inr ⟨hv, by omega⟩
              have hd : Disjoint (Q3.filter fun v => ctx.d4 v = 0) (Q3.filter fun v => ctx.d4 v = 1) :=
                disjoint_left.mpr fun v h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
              have h0le : (Q3.filter fun v => ctx.d4 v = 0).card ≤ 1 :=
                (card_le_card fun v hv => mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp (mem_filter.mp hv).1).1).1, (mem_filter.mp hv).2⟩).trans hW0_le1
              have h1pos : 1 ≤ (Q3.filter fun v => ctx.d4 v = 1).card := by have := card_union_of_disjoint hd; rw [hu] at this; omega
              obtain ⟨v1, hv1⟩ := card_pos.mp h1pos
              have hv1Q := (mem_filter.mp hv1).1; have hv1P := (mem_sdiff.mp (mem_filter.mp hv1Q).1).1
              have hv1nF := (mem_sdiff.mp (mem_filter.mp hv1Q).1).2
              have hnd3 : 3 ≤ ctx.need v1 := by
                rw [← ctx.hAdeg v1 hv1P]
                exact (mem_filter.mp hv1Q).2.trans (card_le_card fun c hc => mem_filter.mpr ⟨mem_univ c, (mem_filter.mp hc).2⟩)
              obtain ⟨_, hd2_9, _, hH1⟩ := hnd3_W1 v1 hv1P hv1nF (mem_filter.mp hv1).2 hnd3
              have hds9 : 9 ≤ ctx.d2 ctx.s := by have := ctx.hsmax v1 hv1P; change ctx.d2 v1 ≤ ctx.d2 ctx.s at this; omega
              exact ⟨v1, hv1Q, (mem_filter.mp hv1).2, hH1, hds9⟩
            by_cases h27 : ctx.W c2 = 7
            · -- W c2 = 7, a_H >= 3 => sum_L |A| >= 11, sum_H |A| <= 2!
              have hst2 := ctx.stuck_W7_char hc2U h27 (hno c2 hc2U)
              have hHA_le2 : ∑ cH ∈ ctx.Heavy, (ctx.A cH).card ≤ 2 := by omega
              -- s MUST lie in Heavy A (if need s <= 1 => d2 s <= 7 => sum_P need <= 10 => sumW <= 48 < 49!)
              have hex_sH : ∃ cH ∈ ctx.Heavy, ctx.s ∈ ctx.A cH := by
                have hds8 : 8 ≤ ctx.d2 ctx.s := by
                  by_contra hlt
                  have hle10 : ∑ v ∈ ctx.P, ctx.need v ≤ 10 := by
                    have hpt : ∀ v ∈ ctx.P, ctx.need v + (if v ∈ ctx.F then 1 else 0) ≤ 2 := fun v hvP => by
                      have hndv := ctx.hneed_def v; rw [if_pos hvP] at hndv
                      have hle := ctx.hsmax v hvP; change ctx.d2 v ≤ ctx.d2 ctx.s at hle
                      by_cases hF : v ∈ ctx.F
                      · rw [if_pos hF] at hndv ⊢; change ctx.need v = ctx.d2 v - 6 at hndv; omega
                      · rw [if_neg hF] at hndv ⊢; change ctx.need v = ctx.d2 v - 5 at hndv; omega
                    have hs := sum_le_sum hpt
                    have hF_eq : ∑ v ∈ ctx.P, (if v ∈ ctx.F then 1 else 0) = ctx.F.card := by
                      rw [sum_boole, Nat.cast_id]; congr 1; ext v; simp only [mem_filter, and_iff_right_iff_imp]; exact fun h => ctx.hFsub h
                    rw [sum_add_distrib, hF_eq, sum_const, smul_eq_mul] at hs; omega
                  omega
                have hnds2 : 2 ≤ ctx.need ctx.s := by
                  have hnd := ctx.hneed_def ctx.s; rw [if_pos (ctx.hFsub ctx.hsF), if_pos ctx.hsF] at hnd
                  change ctx.need ctx.s = ctx.d2 ctx.s - 6 at hnd; omega
                have hL1 : (ctx.Light.filter fun cL => ctx.s ∈ ctx.A cL).card ≤ 1 := by
                  have hsub : ctx.Light.filter (fun cL => ctx.s ∈ ctx.A cL) ⊆ {c1} := fun c hc => by
                    have hcL := (mem_filter.mp hc).1; have hsA := (mem_filter.mp hc).2; rw [hL_eq] at hcL
                    rcases mem_insert.mp hcL with rfl | h'; exact absurd ctx.hsF (hst0 ctx.s hsA).2.1
                    rcases mem_insert.mp h' with hEq | h''; exact mem_singleton.mpr hEq
                    rw [mem_singleton.mp h''] at hsA; exact absurd ctx.hsF (hst2 ctx.s hsA).2.1
                  exact (card_le_card hsub).trans (by rw [card_singleton])
                have hpos := hs_H_slots 1 hL1
                obtain ⟨cH, hcH⟩ := card_pos.mp (by omega : 0 < (ctx.Heavy.filter fun cH => ctx.s ∈ ctx.A cH).card)
                exact ⟨cH, (mem_filter.mp hcH).1, (mem_filter.mp hcH).2⟩
              -- Hence |A c1 ∩ F| <= 1 (if = 2 then s ∈ A c1 => Hall on c1!), so sum_F LightA <= 1 => sum_{P\F} LightA >= 10 => Q3.card >= 2!
              have hF_LA_le1 : ∑ v ∈ ctx.F, (ctx.Light.filter fun cL => v ∈ ctx.A cL).card ≤ 1 := by
                have hAF1 : (ctx.A c1 ∩ ctx.F).card ≤ 1 := by
                  by_contra h2
                  have heq : ctx.A c1 ∩ ctx.F = ctx.F := eq_of_subset_of_card_le inter_subset_right (by omega)
                  exact hno_s_2F c1 (mem_insert_self _ _) hW1_eq8 ((mem_inter.mp (heq.symm ▸ ctx.hsF)).1) (by omega) hex_sH
                have hF_eq : ∑ v ∈ ctx.F, (ctx.Light.filter fun cL => v ∈ ctx.A cL).card = (ctx.A c1 ∩ ctx.F).card := by
                  calc ∑ v ∈ ctx.F, (ctx.Light.filter fun cL => v ∈ ctx.A cL).card
                      = ∑ v ∈ ctx.F, if v ∈ ctx.A c1 then 1 else 0 := sum_congr rfl fun v hvF => by
                          by_cases h1 : v ∈ ctx.A c1
                          · rw [if_pos h1]; have heq : ctx.Light.filter (fun cL => v ∈ ctx.A cL) = {c1} := by
                              ext c; simp only [mem_filter, mem_singleton]; constructor
                              · rintro ⟨hcL, hvA⟩; rw [hL_eq] at hcL
                                rcases mem_insert.mp hcL with rfl | h'; exact absurd hvF (hst0 v hvA).2.1
                                rcases mem_insert.mp h' with rfl | h''; rfl
                                rw [mem_singleton.mp h''] at hvA; exact absurd hvF (hst2 v hvA).2.1
                              · rintro rfl; exact ⟨hc1L, h1⟩
                            rw [heq, card_singleton]
                          · rw [if_neg h1, card_eq_zero, eq_empty_iff_forall_notMem]; intro c hc
                            have hcL := (mem_filter.mp hc).1; have hvA := (mem_filter.mp hc).2; rw [hL_eq] at hcL
                            rcases mem_insert.mp hcL with rfl | h'; exact (hst0 v hvA).2.1 hvF
                            rcases mem_insert.mp h' with rfl | h''; exact h1 hvA
                            rw [mem_singleton.mp h''] at hvA; exact (hst2 v hvA).2.1 hvF
                    _ = (ctx.A c1 ∩ ctx.F).card := by rw [sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter, inter_comm]
                omega
              obtain ⟨v1, hv1Q, _, hv1H1, hds9⟩ := hQ3_W1 (by omega)
              have hnds3 : 3 ≤ ctx.need ctx.s := by
                have hnd := ctx.hneed_def ctx.s; rw [if_pos (ctx.hFsub ctx.hsF), if_pos ctx.hsF] at hnd
                change ctx.need ctx.s = ctx.d2 ctx.s - 6 at hnd; omega
              have hL1 : (ctx.Light.filter fun cL => ctx.s ∈ ctx.A cL).card ≤ 1 := by
                have hsub : ctx.Light.filter (fun cL => ctx.s ∈ ctx.A cL) ⊆ {c1} := fun c hc => by
                  have hcL := (mem_filter.mp hc).1; have hsA := (mem_filter.mp hc).2; rw [hL_eq] at hcL
                  rcases mem_insert.mp hcL with rfl | h'; exact absurd ctx.hsF (hst0 ctx.s hsA).2.1
                  rcases mem_insert.mp h' with hEq | h''; exact mem_singleton.mpr hEq
                  rw [mem_singleton.mp h''] at hsA; exact absurd ctx.hsF (hst2 ctx.s hsA).2.1
                exact (card_le_card hsub).trans (by rw [card_singleton])
              have hsH2 := hs_H_slots 1 hL1
              have hv1P := (mem_sdiff.mp (mem_filter.mp hv1Q).1).1; have hv1nF := (mem_sdiff.mp (mem_filter.mp hv1Q).1).2
              have hpair := hHA_sum_ge {ctx.s, v1} (insert_subset (ctx.hFsub ctx.hsF) (singleton_subset_iff.mpr hv1P))
              have hne_sv1 : ctx.s ≠ v1 := fun h => hv1nF (h ▸ ctx.hsF)
              rw [sum_pair hne_sv1] at hpair; omega
            · -- W c2 = 8, a_H >= 3 => sum_L |A| >= 12, sum_H |A| <= 1, sumW >= 50 => sum_P need >= 12 => d2 s >= 9 (else hds8_nd gives <= 11)!
              have h28 : ctx.W c2 = 8 := by omega
              have hHA_le1 : ∑ cH ∈ ctx.Heavy, (ctx.A cH).card ≤ 1 := by omega
              have hds9 : 9 ≤ ctx.d2 ctx.s := by by_contra hlt; have := hds8_nd (by omega); omega
              have hnds3 : 3 ≤ ctx.need ctx.s := by
                have hnd := ctx.hneed_def ctx.s; rw [if_pos (ctx.hFsub ctx.hsF), if_pos ctx.hsF] at hnd
                change ctx.need ctx.s = ctx.d2 ctx.s - 6 at hnd; omega
              have hL2s : (ctx.Light.filter fun cL => ctx.s ∈ ctx.A cL).card ≤ 2 := by
                have hsub : ctx.Light.filter (fun cL => ctx.s ∈ ctx.A cL) ⊆ ctx.Light.erase c0 := fun c hc =>
                  mem_erase.mpr ⟨fun h => (hst0 ctx.s (h ▸ (mem_filter.mp hc).2)).2.1 ctx.hsF, (mem_filter.mp hc).1⟩
                exact (card_le_card hsub).trans (by rw [card_erase_of_mem hc0L, hL3])
              have hsH1 := hs_H_slots 2 hL2s
              have hex_sH : ∃ cH ∈ ctx.Heavy, ctx.s ∈ ctx.A cH := by
                obtain ⟨cH, hcH⟩ := card_pos.mp (by omega : 0 < (ctx.Heavy.filter fun cH => ctx.s ∈ ctx.A cH).card)
                exact ⟨cH, (mem_filter.mp hcH).1, (mem_filter.mp hcH).2⟩
              -- Since sum_H |A| <= 1, s MUST be in BOTH A c1 and A c2 (else s needs >= 2 Heavy slots)!
              -- Hence |A c1 ∩ F| = 1 and |A c2 ∩ F| = 1 => sum_F LightA = 2 => sum_{P\F} LightA >= 10 => Q3.card >= 2 => v1 needs a 2nd Heavy slot!
              have hAF_le1 : ∀ cL ∈ ({c1, c2} : Finset (Fin 7)), (ctx.A cL ∩ ctx.F).card ≤ 1 := fun cL hcL => by
                have hWL8 : ctx.W cL = 8 := by rcases mem_insert.mp hcL with rfl | h'; exact hW1_eq8; rw [mem_singleton.mp h']; exact h28
                by_contra h2
                have heq : ctx.A cL ∩ ctx.F = ctx.F := eq_of_subset_of_card_le inter_subset_right (by omega)
                exact hno_s_2F cL hcL hWL8 ((mem_inter.mp (heq.symm ▸ ctx.hsF)).1) (by omega) hex_sH
              have hF_LA_le2 : ∑ v ∈ ctx.F, (ctx.Light.filter fun cL => v ∈ ctx.A cL).card ≤ 2 := by
                have htot : ∑ v ∈ ctx.F, (ctx.Light.filter fun cL => v ∈ ctx.A cL).card =
                    (ctx.A c1 ∩ ctx.F).card + (ctx.A c2 ∩ ctx.F).card := by
                  calc ∑ v ∈ ctx.F, (ctx.Light.filter fun cL => v ∈ ctx.A cL).card
                      = ∑ v ∈ ctx.F, ∑ cL ∈ ctx.Light, if v ∈ ctx.A cL then 1 else 0 := sum_congr rfl fun _ _ => by rw [sum_boole, Nat.cast_id]
                    _ = ∑ cL ∈ ctx.Light, ∑ v ∈ ctx.F, if v ∈ ctx.A cL then 1 else 0 := sum_comm
                    _ = ∑ cL ∈ ctx.Light, (ctx.A cL ∩ ctx.F).card := sum_congr rfl fun cL _ => by
                        rw [sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter, inter_comm]
                    _ = (ctx.A c0 ∩ ctx.F).card + (ctx.A c1 ∩ ctx.F).card + (ctx.A c2 ∩ ctx.F).card := by
                        rw [hL_eq, sum_insert (by simp [hne01, hne20.symm]), sum_pair hne21.symm]; omega
                    _ = (ctx.A c1 ∩ ctx.F).card + (ctx.A c2 ∩ ctx.F).card := by
                        rw [disjoint_iff_inter_eq_empty.mp hA0_disjF, card_empty, zero_add]
                have := hAF_le1 c1 (mem_insert_self _ _); have := hAF_le1 c2 (mem_insert_of_mem (mem_singleton_self _)); omega
              obtain ⟨v1, hv1Q, _, hv1H1, _⟩ := hQ3_W1 (by omega)
              have hv1P := (mem_sdiff.mp (mem_filter.mp hv1Q).1).1; have hv1nF := (mem_sdiff.mp (mem_filter.mp hv1Q).1).2
              have hpair := hHA_sum_ge {ctx.s, v1} (insert_subset (ctx.hFsub ctx.hsF) (singleton_subset_iff.mpr hv1P))
              have hne_sv1 : ctx.s ≠ v1 := fun h => hv1nF (h ▸ ctx.hsF)
              rw [sum_pair hne_sv1] at hpair; omega
          · -- Subcase 2b-ii: P = 6, F.card = 2, a_H = 2 (ALL 3 Light colors have w = 4, single 4-blocks)!
            have haH_eq2 : ∑ cH ∈ ctx.Heavy, ctx.a cH = 2 := by omega
            have hall_wL4 : ∀ cL ∈ ctx.Light, ctx.w cL = 4 ∧ ctx.a cL = 1 := fun cL hcL => by
              have haL3 : ∑ x ∈ ctx.Light, ctx.a x = 3 := by
                have ha_sp : ∑ x ∈ ctx.Light, ctx.a x + ∑ x ∈ ctx.Heavy, ctx.a x = 5 := by
                  rw [← sum_union hdLH, huLH]; exact ctx.hsum_a
                omega
              have ha1 : ctx.a cL = 1 := by
                by_contra hne1
                have h0 : ctx.a cL = 0 := by have := ctx.hlight_sing cL (mem_filter.mp hcL).2; have := ctx.hcnt_ab cL; omega
                have hsp := add_sum_erase ctx.Light ctx.a hcL
                have her : ∑ x ∈ ctx.Light.erase cL, ctx.a x ≤ 2 := by
                  calc _ ≤ ∑ _x ∈ ctx.Light.erase cL, 1 := sum_le_sum fun x hx => by
                        have := ctx.hlight_sing x (mem_filter.mp (mem_of_mem_erase hx)).2; have := ctx.hcnt_ab x; omega
                    _ = 2 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hcL, hL3]
                omega
              have := ctx.hlight_sing cL (mem_filter.mp hcL).2; have := ctx.hcnt_ab cL; have := ctx.hw_ab cL
              exact ⟨by omega, ha1⟩
            have hA0_3 : (ctx.A c0).card = 3 := by have := (hall_wL4 c0 hc0L).1; dsimp only [W] at hW0_7; omega
            have hA1_4 : (ctx.A c1).card = 4 := by have := (hall_wL4 c1 hc1L).1; dsimp only [W] at hW1_eq8; omega
            -- First check if some v ∈ P has 2*d4 v + d3 v <= 1 (so d4=0, d3<=1, d2>=10 => d2 s >= 10 => need s >= 4)!
            by_cases hP_in_P2 : ∀ v ∈ ctx.P, 2 ≤ 2 * ctx.d4 v + ctx.d3 v
            swap
            · push Not at hP_in_P2
              obtain ⟨u0, hu0P, hu0q⟩ := hP_in_P2
              have hdu0_10 : 10 ≤ ctx.d2 u0 := by have := ctx.deg12 u0; omega
              have hds10 : 10 ≤ ctx.d2 ctx.s := by have := ctx.hsmax u0 hu0P; change ctx.d2 u0 ≤ ctx.d2 ctx.s at this; omega
              have hnds4 : 4 ≤ ctx.need ctx.s := by
                have hnd := ctx.hneed_def ctx.s; rw [if_pos (ctx.hFsub ctx.hsF), if_pos ctx.hsF] at hnd
                change ctx.need ctx.s = ctx.d2 ctx.s - 6 at hnd; omega
              have hL2s : (ctx.Light.filter fun cL => ctx.s ∈ ctx.A cL).card ≤ 2 := by
                have hsub : ctx.Light.filter (fun cL => ctx.s ∈ ctx.A cL) ⊆ ctx.Light.erase c0 := fun c hc =>
                  mem_erase.mpr ⟨fun h => (hst0 ctx.s (h ▸ (mem_filter.mp hc).2)).2.1 ctx.hsF, (mem_filter.mp hc).1⟩
                exact (card_le_card hsub).trans (by rw [card_erase_of_mem hc0L, hL3])
              have hsH2 := hs_H_slots 2 hL2s
              have hex_sH : ∃ cH ∈ ctx.Heavy, ctx.s ∈ ctx.A cH := by
                obtain ⟨cH, hcH⟩ := card_pos.mp (by omega : 0 < (ctx.Heavy.filter fun cH => ctx.s ∈ ctx.A cH).card)
                exact ⟨cH, (mem_filter.mp hcH).1, (mem_filter.mp hcH).2⟩
              -- Since need s >= 4: if W c2 = 7 => s uses >= 3 Heavy slots (sum_H |A| = 3!), if W c2 = 8 => sum_H |A| <= 2 so s uses = 2 Heavy slots!
              -- In BOTH cases, ALL Heavy A slots are at s! So EVERY v ∈ P \ {s} has need v <= 3 (Light only)!
              -- Wait: if v ∈ P \ F has d4 = 1 and need v >= 3 => need v = 4 (needs a Heavy slot) => IMPOSSIBLE!
              -- Wait: u0 has d4 u0 = 0 (unique W0 vertex!). Check u0 = s vs u0 ≠ s!
              have hs_eq_u0 : ctx.s = u0 := by
                have hsd40 : ctx.d4 ctx.s = 0 := by have := ctx.deg12 ctx.s; omega
                have hu0d40 : ctx.d4 u0 = 0 := by omega
                by_contra hne
                have hsub : ({ctx.s, u0} : Finset (Fin 13)) ⊆ ctx.P.filter fun v => ctx.d4 v = 0 :=
                  insert_subset (mem_filter.mpr ⟨ctx.hFsub ctx.hsF, hsd40⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hu0P, hu0d40⟩))
                have := card_le_card hsub; rw [card_pair hne] at this; omega
              -- Now ALL 5 vertices of P \ {s} have d4 = 1!
              -- If ANY v ∈ P \ F has LightA(v) = 3 => need v = 4 (needs 1 Heavy slot!) => sum_H |A| >= 1 + (4 - LightA(s))!
              have hLA_sum : ∑ v ∈ ctx.P \ ctx.F, (ctx.Light.filter fun cL => v ∈ ctx.A cL).card +
                  ∑ v ∈ ctx.F, (ctx.Light.filter fun cL => v ∈ ctx.A cL).card = ∑ cL ∈ ctx.Light, (ctx.A cL).card := by
                have htot : ∑ v ∈ ctx.P, (ctx.Light.filter fun cL => v ∈ ctx.A cL).card = ∑ cL ∈ ctx.Light, (ctx.A cL).card := by
                  calc _ = ∑ v ∈ ctx.P, ∑ cL ∈ ctx.Light, if v ∈ ctx.A cL then 1 else 0 := sum_congr rfl fun _ _ => by rw [sum_boole, Nat.cast_id]
                    _ = ∑ cL ∈ ctx.Light, ∑ v ∈ ctx.P, if v ∈ ctx.A cL then 1 else 0 := sum_comm
                    _ = _ := sum_congr rfl fun cL _ => by
                        rw [sum_boole, Nat.cast_id]; congr 1; ext v; simp only [mem_filter, and_iff_right_iff_imp]; exact fun h => ctx.hAsub cL h
                rw [← htot]; conv_rhs => rw [← union_sdiff_of_subset ctx.hFsub]
                rw [sum_union disjoint_sdiff_self_right, add_comm]
              have hPF4 : (ctx.P \ ctx.F).card = 4 := by rw [card_sdiff_of_subset ctx.hFsub, hP6eq, hF_2]
              have hno_PF3 : ∀ v ∈ ctx.P \ ctx.F, (ctx.Light.filter fun cL => v ∈ ctx.A cL).card ≤ 2 := fun v hv => by
                by_contra h3
                have hvP := (mem_sdiff.mp hv).1; have hvnF := (mem_sdiff.mp hv).2
                have hne_vs : v ≠ ctx.s := fun h => hvnF (h ▸ ctx.hsF)
                have hvd4 : ctx.d4 v = 1 := by
                  have := ctx.P_q_le3 hvP; by_contra hne1
                  have h0 : ctx.d4 v = 0 := by omega
                  have hsub : ({ctx.s, v} : Finset (Fin 13)) ⊆ ctx.P.filter fun x => ctx.d4 x = 0 :=
                    insert_subset (mem_filter.mpr ⟨ctx.hFsub ctx.hsF, by have := ctx.deg12 ctx.s; omega⟩)
                      (singleton_subset_iff.mpr (mem_filter.mpr ⟨hvP, h0⟩))
                  have := card_le_card hsub; rw [card_pair hne_vs.symm] at this; omega
                have hnd3 : 3 ≤ ctx.need v := by
                  rw [← ctx.hAdeg v hvP]
                  exact (by omega : 3 ≤ (ctx.Light.filter fun cL => v ∈ ctx.A cL).card).trans
                    (card_le_card fun c hc => mem_filter.mpr ⟨mem_univ c, (mem_filter.mp hc).2⟩)
                have hvH1 := (hnd3_W1 v hvP hvnF hvd4 hnd3).2.2.2
                have hpair := hHA_sum_ge {ctx.s, v} (insert_subset (ctx.hFsub ctx.hsF) (singleton_subset_iff.mpr hvP))
                rw [sum_pair hne_vs.symm] at hpair
                by_cases h27 : ctx.W c2 = 7
                · have hst2 := ctx.stuck_W7_char hc2U h27 (hno c2 hc2U)
                  have hL1 : (ctx.Light.filter fun cL => ctx.s ∈ ctx.A cL).card ≤ 1 := by
                    have hsub : ctx.Light.filter (fun cL => ctx.s ∈ ctx.A cL) ⊆ {c1} := fun c hc => by
                      have hcL := (mem_filter.mp hc).1; have hsA := (mem_filter.mp hc).2; rw [hL_eq] at hcL
                      rcases mem_insert.mp hcL with rfl | h'; exact absurd ctx.hsF (hst0 ctx.s hsA).2.1
                      rcases mem_insert.mp h' with hEq | h''; exact mem_singleton.mpr hEq
                      rw [mem_singleton.mp h''] at hsA; exact absurd ctx.hsF (hst2 ctx.s hsA).2.1
                    exact (card_le_card hsub).trans (by rw [card_singleton])
                  have := hs_H_slots 1 hL1; omega
                · omega
              have hPF_le8 : ∑ v ∈ ctx.P \ ctx.F, (ctx.Light.filter fun cL => v ∈ ctx.A cL).card ≤ 8 := by
                calc _ ≤ ∑ _v ∈ ctx.P \ ctx.F, 2 := sum_le_sum hno_PF3
                  _ = 8 := by rw [sum_const, smul_eq_mul, hPF4]
              -- Yet sum_F LightA <= 1 (if W c2=7, since |A c1 ∩ F|<=1) or <= 2 (if W c2=8, since |A c1 ∩ F|, |A c2 ∩ F| <= 1),
              -- while sum_L |A| = 10 (if W c2=7) or 11 (if W c2=8) => 8 + 1 < 10 and 8 + 2 < 11!!
              have hAF_le1 : ∀ cL ∈ ({c1, c2} : Finset (Fin 7)), ctx.W cL = 8 → (ctx.A cL ∩ ctx.F).card ≤ 1 := fun cL hcL hWL8 => by
                by_contra h2
                have heq : ctx.A cL ∩ ctx.F = ctx.F := eq_of_subset_of_card_le inter_subset_right (by omega)
                exact hno_s_2F cL hcL hWL8 ((mem_inter.mp (heq.symm ▸ ctx.hsF)).1) (by omega) hex_sH
              have hF_LA_le : ∑ v ∈ ctx.F, (ctx.Light.filter fun cL => v ∈ ctx.A cL).card ≤ 1 + (ctx.W c2 - 7) := by
                have htot : ∑ v ∈ ctx.F, (ctx.Light.filter fun cL => v ∈ ctx.A cL).card =
                    (ctx.A c1 ∩ ctx.F).card + (ctx.A c2 ∩ ctx.F).card := by
                  calc _ = ∑ v ∈ ctx.F, ∑ cL ∈ ctx.Light, if v ∈ ctx.A cL then 1 else 0 := sum_congr rfl fun _ _ => by rw [sum_boole, Nat.cast_id]
                    _ = ∑ cL ∈ ctx.Light, ∑ v ∈ ctx.F, if v ∈ ctx.A cL then 1 else 0 := sum_comm
                    _ = ∑ cL ∈ ctx.Light, (ctx.A cL ∩ ctx.F).card := sum_congr rfl fun cL _ => by
                        rw [sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter, inter_comm]
                    _ = (ctx.A c0 ∩ ctx.F).card + (ctx.A c1 ∩ ctx.F).card + (ctx.A c2 ∩ ctx.F).card := by
                        rw [hL_eq, sum_insert (by simp [hne01, hne20.symm]), sum_pair hne21.symm]; omega
                    _ = (ctx.A c1 ∩ ctx.F).card + (ctx.A c2 ∩ ctx.F).card := by
                        rw [disjoint_iff_inter_eq_empty.mp hA0_disjF, card_empty, zero_add]
                have h1 := hAF_le1 c1 (mem_insert_self _ _) hW1_eq8
                by_cases h27 : ctx.W c2 = 7
                · have hst2 := ctx.stuck_W7_char hc2U h27 (hno c2 hc2U)
                  have h0 : (ctx.A c2 ∩ ctx.F).card = 0 := by
                    rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro v hv
                    exact (hst2 v (mem_inter.mp hv).1).2.1 (mem_inter.mp hv).2
                  omega
                · have h2 := hAF_le1 c2 (mem_insert_of_mem (mem_singleton_self _)) (by omega); omega
              omega
            -- Now P ⊆ P2, F.card = 2 (F ≠ P), and ALL 3 Light colors are single 4-blocks!
            -- By hF_blk, EVERY 4-block B has |B ∩ P| <= 1!
            have hB4_le1 : ∀ B ∈ ctx.L.filter fun b => b.card = 4, (B ∩ ctx.P).card ≤ 1 := fun B hB => by
              by_contra h2
              rcases ctx.hF_blk B hB (by omega) with heq | hgt <;> omega
            -- Sum_{v ∈ P} d4 v <= 5 (at most 1 per each of the 5 4-blocks) AND >= 5 (since |W0 ∩ P| <= 1)!
            -- Hence EVERY 4-block B hits P in EXACTLY 1 vertex!
            have hsum_d4_eq : ∑ v ∈ ctx.P, ctx.d4 v = ∑ B ∈ ctx.L.filter fun b => b.card = 4, (B ∩ ctx.P).card := by
              calc ∑ v ∈ ctx.P, ctx.d4 v
                  = ∑ v ∈ ctx.P, ∑ B ∈ ctx.L.filter fun b => b.card = 4, if v ∈ B then 1 else 0 := sum_congr rfl fun v _ => by
                      dsimp only [d4]; rw [sum_boole, Nat.cast_id]; congr 1; ext B; simp only [mem_filter]; tauto
                _ = ∑ B ∈ ctx.L.filter fun b => b.card = 4, ∑ v ∈ ctx.P, if v ∈ B then 1 else 0 := sum_comm
                _ = _ := sum_congr rfl fun B _ => by rw [sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter, inter_comm]
            have hsum_d4_ge5 : 5 ≤ ∑ v ∈ ctx.P, ctx.d4 v := by
              have hu : (ctx.P.filter fun v => ctx.d4 v = 0) ∪ (ctx.P.filter fun v => ctx.d4 v = 1) = ctx.P := by
                ext v; simp only [mem_union, mem_filter]; constructor
                · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
                · intro hv; have := ctx.P_q_le3 hv; by_cases h0 : ctx.d4 v = 0; exact Or.inl ⟨hv, h0⟩; exact Or.inr ⟨hv, by omega⟩
              have hd : Disjoint (ctx.P.filter fun v => ctx.d4 v = 0) (ctx.P.filter fun v => ctx.d4 v = 1) :=
                disjoint_left.mpr fun v h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
              have hW1_5 : 5 ≤ (ctx.P.filter fun v => ctx.d4 v = 1).card := by have := card_union_of_disjoint hd; rw [hu, hP6eq] at this; omega
              calc 5 ≤ (ctx.P.filter fun v => ctx.d4 v = 1).card := hW1_5
                _ = ∑ v ∈ ctx.P.filter fun v => ctx.d4 v = 1, ctx.d4 v := by
                    calc _ = ∑ _v ∈ ctx.P.filter fun v => ctx.d4 v = 1, 1 := by simp
                      _ = _ := sum_congr rfl fun v hv => (mem_filter.mp hv).2.symm
                _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)
            have hB4_eq1 : ∀ B ∈ ctx.L.filter fun b => b.card = 4, (B ∩ ctx.P).card = 1 := fun B hB => by
              have hle := hB4_le1 B hB
              by_contra hne1
              have h0 : (B ∩ ctx.P).card = 0 := by omega
              have hsp := add_sum_erase (ctx.L.filter fun b => b.card = 4) (fun X => (X ∩ ctx.P).card) hB
              have her : ∑ X ∈ (ctx.L.filter fun b => b.card = 4).erase B, (X ∩ ctx.P).card ≤ 4 := by
                calc _ ≤ ∑ _X ∈ (ctx.L.filter fun b => b.card = 4).erase B, 1 := sum_le_sum fun X hX => hB4_le1 X (mem_of_mem_erase hX)
                  _ = 4 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hB, ctx.hn4]
              omega
            -- Hence for EVERY cL ∈ Light, (S cL ∩ P).card = 1, and they are pairwise disjoint (d4 <= 1) and disjoint from A c0!
            have hSL_eq1 : ∀ cL ∈ ctx.Light, (ctx.S cL ∩ ctx.P).card = 1 := fun cL hcL => by
              obtain ⟨BL, hBLeq⟩ := card_eq_one.mp (ctx.hlight_sing cL (mem_filter.mp hcL).2)
              have hSL_eq : ctx.S cL = BL.1 := by rw [ctx.hS_def cL, hBLeq, singleton_biUnion]
              have hBL4 : BL.1.card = 4 := by rw [← hSL_eq, ← ctx.hw_def cL]; exact (hall_wL4 cL hcL).1
              rw [hSL_eq]; exact hB4_eq1 BL.1 (mem_filter.mpr ⟨(mem_filter.mp BL.2).1, hBL4⟩)
            obtain ⟨x0, hx0_eq⟩ := card_eq_one.mp (hSL_eq1 c0 hc0L)
            obtain ⟨x1, hx1_eq⟩ := card_eq_one.mp (hSL_eq1 c1 hc1L)
            obtain ⟨x2, hx2_eq⟩ := card_eq_one.mp (hSL_eq1 c2 hc2L)
            have hx0S := (mem_inter.mp (hx0_eq ▸ mem_singleton_self x0)).1; have hx0P := (mem_inter.mp (hx0_eq ▸ mem_singleton_self x0)).2
            have hx1S := (mem_inter.mp (hx1_eq ▸ mem_singleton_self x1)).1; have hx1P := (mem_inter.mp (hx1_eq ▸ mem_singleton_self x1)).2
            have hx2S := (mem_inter.mp (hx2_eq ▸ mem_singleton_self x2)).1; have hx2P := (mem_inter.mp (hx2_eq ▸ mem_singleton_self x2)).2
            have hSL_disj : ∀ a b : Fin 7, a ∈ ctx.Light → b ∈ ctx.Light → a ≠ b → Disjoint (ctx.S a ∩ ctx.P) (ctx.S b ∩ ctx.P) :=
              fun a b haL hbL hne => disjoint_left.mpr fun v hva hvb => by
                obtain ⟨Ba, hBaeq⟩ := card_eq_one.mp (ctx.hlight_sing a (mem_filter.mp haL).2)
                obtain ⟨Bb, hBbeq⟩ := card_eq_one.mp (ctx.hlight_sing b (mem_filter.mp hbL).2)
                have hSa : ctx.S a = Ba.1 := by rw [ctx.hS_def a, hBaeq, singleton_biUnion]
                have hSb : ctx.S b = Bb.1 := by rw [ctx.hS_def b, hBbeq, singleton_biUnion]
                have hBa4 : Ba.1.card = 4 := by rw [← hSa, ← ctx.hw_def a]; exact (hall_wL4 a haL).1
                have hBb4 : Bb.1.card = 4 := by rw [← hSb, ← ctx.hw_def b]; exact (hall_wL4 b hbL).1
                have hneB : Ba.1 ≠ Bb.1 := fun h => by
                  have hmBa : Ba ∈ ctx.L3.attach.filter fun A => ctx.c3 A = a := hBaeq.symm ▸ mem_singleton_self Ba
                  have hmBb : Bb ∈ ctx.L3.attach.filter fun A => ctx.c3 A = b := hBbeq.symm ▸ mem_singleton_self Bb
                  have hcBa : ctx.c3 Ba = a := (mem_filter.mp hmBa).2
                  have hcBb : ctx.c3 Bb = b := (mem_filter.mp hmBb).2
                  exact hne (by rw [← hcBa, ← hcBb]; congr 1; exact Subtype.ext h)
                have hd4_2 : 2 ≤ ctx.d4 v := by
                  have hsub : ({Ba.1, Bb.1} : Finset (Finset (Fin 13))) ⊆ ctx.L.filter fun B => B.card = 4 ∧ v ∈ B :=
                    insert_subset (mem_filter.mpr ⟨(mem_filter.mp Ba.2).1, hBa4, hSa ▸ (mem_inter.mp hva).1⟩)
                      (singleton_subset_iff.mpr (mem_filter.mpr ⟨(mem_filter.mp Bb.2).1, hBb4, hSb ▸ (mem_inter.mp hvb).1⟩))
                  have := card_le_card hsub; rw [card_pair hneB] at this; exact this
                have := ctx.P_q_le3 (mem_inter.mp hva).2; omega
            have hne_x01 : x0 ≠ x1 := fun h => disjoint_left.mp (hSL_disj c0 c1 hc0L hc1L hne01)
              (hx0_eq.symm ▸ mem_singleton_self x0) (h ▸ hx1_eq.symm ▸ mem_singleton_self x1)
            have hne_x02 : x0 ≠ x2 := fun h => disjoint_left.mp (hSL_disj c0 c2 hc0L hc2L hne20.symm)
              (hx0_eq.symm ▸ mem_singleton_self x0) (h ▸ hx2_eq.symm ▸ mem_singleton_self x2)
            have hne_x12 : x1 ≠ x2 := fun h => disjoint_left.mp (hSL_disj c1 c2 hc1L hc2L hne21.symm)
              (hx1_eq.symm ▸ mem_singleton_self x1) (h ▸ hx2_eq.symm ▸ mem_singleton_self x2)
            -- {x0, x1, x2} is disjoint from A c0 => P = A c0 ⊔ {x0, x1, x2}, so F ⊆ {x0, x1, x2}!
            have hdisj_xA0 : Disjoint ({x0, x1, x2} : Finset (Fin 13)) (ctx.A c0) := disjoint_left.mpr fun v hvx hv0 => by
              rcases mem_insert.mp hvx with hEq | h'; rw [hEq] at hv0; exact hA0_notSL x0 hv0 c0 hc0L hx0S
              rcases mem_insert.mp h' with hEq | h''; rw [hEq] at hv0; exact hA0_notSL x1 hv0 c1 hc1L hx1S
              rw [mem_singleton.mp h''] at hv0; exact hA0_notSL x2 hv0 c2 hc2L hx2S
            have hP_sp : ({x0, x1, x2} : Finset (Fin 13)) ∪ ctx.A c0 = ctx.P := eq_of_subset_of_card_le
              (union_subset (insert_subset hx0P (insert_subset hx1P (singleton_subset_iff.mpr hx2P))) (ctx.hAsub c0))
              (by rw [card_union_of_disjoint hdisj_xA0, card_insert_of_notMem (by simp [hne_x01, hne_x02]), card_pair hne_x12]; omega)
            have hF_sub_x : ctx.F ⊆ {x0, x1, x2} := fun f hfF => by
              rcases mem_union.mp (hP_sp.symm ▸ ctx.hFsub hfF) with hx | h0; exact hx; exact absurd hfF (hst0 f h0).2.1
            -- Key: for c1 (W c1 = 8, |A c1| = 4, x1 ∉ A c1), if {x0, x2} ⊆ A c1 then Hall holds on c1!
            -- Wait: {x0, x2} hits F (since |F| = 2 and F ⊆ {x0, x1, x2})!
            -- So f ∈ {x0, x2} ∩ F has Hbonus f c1 >= 1 AND f ∈ F => score >= 4!
            -- And the other vertex u ∈ {x0, x2} \ {f} has Hbonus u c1 >= 1 => score >= 3!
            -- Hence ¬({x0, x2} ⊆ A c1), so A c1 misses one of {x0, x2} (plus x1 ∉ A c1) => A c0 ⊆ A c1!!
            have h0_sub1 : ctx.A c0 ⊆ ctx.A c1 := by
              have hx1n : x1 ∉ ctx.A c1 := fun h => (ctx.hAval c1 x1 h).1 hx1S
              have hnot_both : ¬ (x0 ∈ ctx.A c1 ∧ x2 ∈ ctx.A c1) := fun ⟨h0, h2⟩ => by
                have hHb0 : 1 ≤ ctx.Hbonus x0 c1 :=
                  by
                    have hpos : 1 ≤ (univ.filter fun c' : Fin 7 => c' ≠ c1 ∧ x0 ∈ ctx.S c' ∧
                        (ctx.w c' ≤ 4 ∨ ∃ A : ↑ctx.L3, ctx.c3 A = c' ∧ x0 ∈ A.1 ∧ ctx.w c1 + A.1.card < ctx.w c')).card :=
                      card_pos.mpr ⟨c0, mem_filter.mpr ⟨mem_univ c0, hne01, hx0S, Or.inl hw0_4⟩⟩
                    exact hpos.trans (ctx.Hbonus_ge_light_and_heavy x0 c1)
                have hHb2 : 1 ≤ ctx.Hbonus x2 c1 :=
                  by
                    have hpos : 1 ≤ (univ.filter fun c' : Fin 7 => c' ≠ c1 ∧ x2 ∈ ctx.S c' ∧
                        (ctx.w c' ≤ 4 ∨ ∃ A : ↑ctx.L3, ctx.c3 A = c' ∧ x2 ∈ A.1 ∧ ctx.w c1 + A.1.card < ctx.w c')).card :=
                      card_pos.mpr ⟨c2, mem_filter.mpr ⟨mem_univ c2, hne21, hx2S, Or.inl (mem_filter.mp hc2L).2⟩⟩
                    exact hpos.trans (ctx.Hbonus_ge_light_and_heavy x2 c1)
                have honeF : x0 ∈ ctx.F ∨ x2 ∈ ctx.F := by
                  by_contra hne; push Not at hne
                  have hsub : ctx.F ⊆ {x1} := fun f hf => by
                    have hm := hF_sub_x hf
                    rcases mem_insert.mp hm with hEq | h'; rw [hEq] at hf; exact absurd hf hne.1
                    rcases mem_insert.mp h' with hEq | h''; exact mem_singleton.mpr hEq
                    rw [mem_singleton.mp h''] at hf; exact absurd hf hne.2
                  have := card_le_card hsub; rw [card_singleton] at this; omega
                have hw1_eq4 := (hall_wL4 c1 hc1L).1
                rcases honeF with h0F | h2F
                · have hsc0 : (ctx.A c1).card ≤ ctx.score U c1 x0 := by
                    have hms := ctx.master_score hc1U h0; rw [if_pos h0F] at hms; omega
                  have hsc2 : (ctx.A c1).card - 1 ≤ ctx.score U c1 x2 := by
                    have hms := ctx.master_score hc1U h2; omega
                  exact hno_W8_2good c1 hc1U hW1_eq8 x0 h0 x2 h2 hne_x02 hsc0 hsc2
                · have hsc2 : (ctx.A c1).card ≤ ctx.score U c1 x2 := by
                    have hms := ctx.master_score hc1U h2; rw [if_pos h2F] at hms; omega
                  have hsc0 : (ctx.A c1).card - 1 ≤ ctx.score U c1 x0 := by
                    have hms := ctx.master_score hc1U h0; omega
                  exact hno_W8_2good c1 hc1U hW1_eq8 x2 h2 x0 h0 hne_x02.symm hsc2 hsc0
              -- Since x1 ∉ A c1 and ¬(x0 ∈ A c1 ∧ x2 ∈ A c1), |A c1 ∩ {x0, x1, x2}| <= 1 => |A c1 ∩ A c0| >= 3 => A c0 ⊆ A c1!
              have hsp : (ctx.A c1 ∩ {x0, x1, x2}).card + (ctx.A c1 ∩ ctx.A c0).card = (ctx.A c1).card := by
                have hu : (ctx.A c1 ∩ {x0, x1, x2}) ∪ (ctx.A c1 ∩ ctx.A c0) = ctx.A c1 := by
                  ext v; simp only [mem_union, mem_inter]; constructor
                  · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
                  · intro h; rcases mem_union.mp (hP_sp.symm ▸ ctx.hAsub c1 h) with hx | h0; exact Or.inl ⟨h, hx⟩; exact Or.inr ⟨h, h0⟩
                have hd : Disjoint (ctx.A c1 ∩ {x0, x1, x2}) (ctx.A c1 ∩ ctx.A c0) :=
                  disjoint_left.mpr fun v h1 h2 => disjoint_left.mp hdisj_xA0 (mem_inter.mp h1).2 (mem_inter.mp h2).2
                rw [← card_union_of_disjoint hd, hu]
              have hle1 : (ctx.A c1 ∩ {x0, x1, x2}).card ≤ 1 := by
                by_cases h0 : x0 ∈ ctx.A c1
                · have h2 : x2 ∉ ctx.A c1 := fun h => hnot_both ⟨h0, h⟩
                  have hsub : ctx.A c1 ∩ {x0, x1, x2} ⊆ {x0} := fun v hv => by
                    rcases mem_insert.mp (mem_inter.mp hv).2 with hEq | h'; exact mem_singleton.mpr hEq
                    rcases mem_insert.mp h' with rfl | h''; exact absurd (mem_inter.mp hv).1 hx1n
                    rw [mem_singleton.mp h''] at hv; exact absurd (mem_inter.mp hv).1 h2
                  exact (card_le_card hsub).trans (by rw [card_singleton])
                · have hsub : ctx.A c1 ∩ {x0, x1, x2} ⊆ {x2} := fun v hv => by
                    rcases mem_insert.mp (mem_inter.mp hv).2 with rfl | h'; exact absurd (mem_inter.mp hv).1 h0
                    rcases mem_insert.mp h' with rfl | h''; exact absurd (mem_inter.mp hv).1 hx1n
                    exact h''
                  exact (card_le_card hsub).trans (by rw [card_singleton])
              have heq0 : ctx.A c1 ∩ ctx.A c0 = ctx.A c0 := eq_of_subset_of_card_le inter_subset_right (by omega)
              exact heq0 ▸ inter_subset_left
            -- Exact same for c2: A c0 ⊆ A c2!
            have h0_sub2 : ctx.A c0 ⊆ ctx.A c2 := by
              by_cases h27 : ctx.W c2 = 7
              · have hst2 := ctx.stuck_W7_char hc2U h27 (hno c2 hc2U)
                have hA2_notSL : ∀ v ∈ ctx.A c2, ∀ cL ∈ ctx.Light, v ∉ ctx.S cL := fun v hvA cL hcL hvS => by
                  by_cases hEq : cL = c2; exact (ctx.hAval c2 v hvA).1 (hEq ▸ hvS)
                  have h1 : 1 ≤ (univ.filter fun c' : Fin 7 => c' ≠ c2 ∧ v ∈ ctx.S c' ∧
                        (ctx.w c' ≤ 4 ∨ ∃ A : ↑ctx.L3, ctx.c3 A = c' ∧ v ∈ A.1 ∧ ctx.w c2 + A.1.card < ctx.w c')).card :=
                    card_pos.mpr ⟨cL, mem_filter.mpr ⟨mem_univ cL, hEq, hvS, Or.inl (mem_filter.mp hcL).2⟩⟩
                  have := ctx.Hbonus_ge_light_and_heavy v c2; have := (hst2 v hvA).1; omega
                have hsub0 : ctx.A c2 ⊆ ctx.A c0 := fun v hv => by
                  rcases mem_union.mp (hP_sp.symm ▸ ctx.hAsub c2 hv) with hx | h0
                  · exfalso
                    rcases mem_insert.mp hx with hEq | h'; rw [hEq] at hv; exact hA2_notSL x0 hv c0 hc0L hx0S
                    rcases mem_insert.mp h' with hEq | h''; rw [hEq] at hv; exact hA2_notSL x1 hv c1 hc1L hx1S
                    rw [mem_singleton.mp h''] at hv; exact hA2_notSL x2 hv c2 hc2L hx2S
                  · exact h0
                have hA2_3 : (ctx.A c2).card = 3 := by have := (hall_wL4 c2 hc2L).1; dsimp only [W] at h27; omega
                exact (eq_of_subset_of_card_le hsub0 (by omega)).symm.subset
              · have h28 : ctx.W c2 = 8 := by omega
                have hA2_4 : (ctx.A c2).card = 4 := by have := (hall_wL4 c2 hc2L).1; dsimp only [W] at h28; omega
                have hx2n : x2 ∉ ctx.A c2 := fun h => (ctx.hAval c2 x2 h).1 hx2S
                have hnot_both : ¬ (x0 ∈ ctx.A c2 ∧ x1 ∈ ctx.A c2) := fun ⟨h0, h1⟩ => by
                  have hHb0 : 1 ≤ ctx.Hbonus x0 c2 :=
                    by
                    have hpos : 1 ≤ (univ.filter fun c' : Fin 7 => c' ≠ c2 ∧ x0 ∈ ctx.S c' ∧
                        (ctx.w c' ≤ 4 ∨ ∃ A : ↑ctx.L3, ctx.c3 A = c' ∧ x0 ∈ A.1 ∧ ctx.w c2 + A.1.card < ctx.w c')).card :=
                      card_pos.mpr ⟨c0, mem_filter.mpr ⟨mem_univ c0, hne20.symm, hx0S, Or.inl hw0_4⟩⟩
                    exact hpos.trans (ctx.Hbonus_ge_light_and_heavy x0 c2)
                  have hHb1 : 1 ≤ ctx.Hbonus x1 c2 :=
                    by
                    have hpos : 1 ≤ (univ.filter fun c' : Fin 7 => c' ≠ c2 ∧ x1 ∈ ctx.S c' ∧
                        (ctx.w c' ≤ 4 ∨ ∃ A : ↑ctx.L3, ctx.c3 A = c' ∧ x1 ∈ A.1 ∧ ctx.w c2 + A.1.card < ctx.w c')).card :=
                      card_pos.mpr ⟨c1, mem_filter.mpr ⟨mem_univ c1, hne21.symm, hx1S, Or.inl hw1_4⟩⟩
                    exact hpos.trans (ctx.Hbonus_ge_light_and_heavy x1 c2)
                  have honeF : x0 ∈ ctx.F ∨ x1 ∈ ctx.F := by
                    by_contra hne; push Not at hne
                    have hsub : ctx.F ⊆ {x2} := fun f hf => by
                      have hm := hF_sub_x hf
                      rcases mem_insert.mp hm with rfl | h'; exact absurd hf hne.1
                      rcases mem_insert.mp h' with rfl | h''; exact absurd hf hne.2
                      exact h''
                    have := card_le_card hsub; rw [card_singleton] at this; omega
                  have hw2_eq4 := (hall_wL4 c2 hc2L).1
                  rcases honeF with h0F | h1F
                  · have hsc0 : (ctx.A c2).card ≤ ctx.score U c2 x0 := by
                      have hms := ctx.master_score hc2U h0; rw [if_pos h0F] at hms; omega
                    have hsc1 : (ctx.A c2).card - 1 ≤ ctx.score U c2 x1 := by
                      have hms := ctx.master_score hc2U h1; omega
                    exact hno_W8_2good c2 hc2U h28 x0 h0 x1 h1 hne_x01 hsc0 hsc1
                  · have hsc1 : (ctx.A c2).card ≤ ctx.score U c2 x1 := by
                      have hms := ctx.master_score hc2U h1; rw [if_pos h1F] at hms; omega
                    have hsc0 : (ctx.A c2).card - 1 ≤ ctx.score U c2 x0 := by
                      have hms := ctx.master_score hc2U h0; omega
                    exact hno_W8_2good c2 hc2U h28 x1 h1 x0 h0 hne_x01.symm hsc1 hsc0
                have hsp : (ctx.A c2 ∩ {x0, x1, x2}).card + (ctx.A c2 ∩ ctx.A c0).card = (ctx.A c2).card := by
                  have hu : (ctx.A c2 ∩ {x0, x1, x2}) ∪ (ctx.A c2 ∩ ctx.A c0) = ctx.A c2 := by
                    ext v; simp only [mem_union, mem_inter]; constructor
                    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
                    · intro h; rcases mem_union.mp (hP_sp.symm ▸ ctx.hAsub c2 h) with hx | h0; exact Or.inl ⟨h, hx⟩; exact Or.inr ⟨h, h0⟩
                  have hd : Disjoint (ctx.A c2 ∩ {x0, x1, x2}) (ctx.A c2 ∩ ctx.A c0) :=
                    disjoint_left.mpr fun v h1 h2 => disjoint_left.mp hdisj_xA0 (mem_inter.mp h1).2 (mem_inter.mp h2).2
                  rw [← card_union_of_disjoint hd, hu]
                have hle1 : (ctx.A c2 ∩ {x0, x1, x2}).card ≤ 1 := by
                  by_cases h0 : x0 ∈ ctx.A c2
                  · have h1 : x1 ∉ ctx.A c2 := fun h => hnot_both ⟨h0, h⟩
                    have hsub : ctx.A c2 ∩ {x0, x1, x2} ⊆ {x0} := fun v hv => by
                      rcases mem_insert.mp (mem_inter.mp hv).2 with hEq | h'; exact mem_singleton.mpr hEq
                      rcases mem_insert.mp h' with rfl | h''; exact absurd (mem_inter.mp hv).1 h1
                      rw [mem_singleton.mp h''] at hv; exact absurd (mem_inter.mp hv).1 hx2n
                    exact (card_le_card hsub).trans (by rw [card_singleton])
                  · have hsub : ctx.A c2 ∩ {x0, x1, x2} ⊆ {x1} := fun v hv => by
                      rcases mem_insert.mp (mem_inter.mp hv).2 with rfl | h'; exact absurd (mem_inter.mp hv).1 h0
                      rcases mem_insert.mp h' with hEq | h''; exact mem_singleton.mpr hEq
                      rw [mem_singleton.mp h''] at hv; exact absurd (mem_inter.mp hv).1 hx2n
                    exact (card_le_card hsub).trans (by rw [card_singleton])
                have heq0 : ctx.A c2 ∩ ctx.A c0 = ctx.A c0 := eq_of_subset_of_card_le inter_subset_right (by omega)
                exact heq0 ▸ inter_subset_left
            -- BOOM! ALL 3 vertices of A c0 lie in A c0 ∩ A c1 ∩ A c2 (need >= 3)!
            -- At P = 6, |W0 ∩ P| <= 1, so >= 2 vertices of A c0 have d4 = 1 (need = 4, d2 = 9, >= 1 Heavy slot EACH)!
            -- Hence d2 s >= 9 (need s >= 3), so s uses >= 2 Heavy slots (if W c2=7) or >= 1 Heavy slot (if W c2=8)!
            -- Total Heavy slots >= 2 + 2 = 4 > 3 (if W c2=7) or >= 2 + 1 = 3 > 2 (if W c2=8)!
            have hA0W1_ge2 : 2 ≤ ((ctx.A c0).filter fun v => ctx.d4 v = 1).card := by
              have hu : ((ctx.A c0).filter fun v => ctx.d4 v = 0) ∪ ((ctx.A c0).filter fun v => ctx.d4 v = 1) = ctx.A c0 := by
                ext v; simp only [mem_union, mem_filter]; constructor
                · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
                · intro hv; have := ctx.P_q_le3 (ctx.hAsub c0 hv); by_cases h0 : ctx.d4 v = 0; exact Or.inl ⟨hv, h0⟩; exact Or.inr ⟨hv, by omega⟩
              have hd : Disjoint ((ctx.A c0).filter fun v => ctx.d4 v = 0) ((ctx.A c0).filter fun v => ctx.d4 v = 1) :=
                disjoint_left.mpr fun v h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
              have h0le : ((ctx.A c0).filter fun v => ctx.d4 v = 0).card ≤ 1 :=
                (card_le_card fun v hv => mem_filter.mpr ⟨ctx.hAsub c0 (mem_filter.mp hv).1, (mem_filter.mp hv).2⟩).trans hW0_le1
              have := card_union_of_disjoint hd; rw [hu] at this; omega
            obtain ⟨v1, hv1⟩ := card_pos.mp (by omega : 0 < ((ctx.A c0).filter fun v => ctx.d4 v = 1).card)
            have hv1_0 := (mem_filter.mp hv1).1
            have hA0_nd3 : ∀ v ∈ ctx.A c0, 3 ≤ ctx.need v := fun v hv0 => by
              rw [← ctx.hAdeg v (ctx.hAsub c0 hv0)]
              have hsub : ({c0, c1, c2} : Finset (Fin 7)) ⊆ univ.filter fun c => v ∈ ctx.A c :=
                insert_subset (mem_filter.mpr ⟨mem_univ c0, hv0⟩)
                  (insert_subset (mem_filter.mpr ⟨mem_univ c1, h0_sub1 hv0⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ c2, h0_sub2 hv0⟩)))
              have hc3 := card_le_card hsub; rw [card_insert_of_notMem (by simp [hne01, hne20.symm]), card_pair hne21.symm] at hc3; exact hc3
            have hv1d2 := (hnd3_W1 v1 (ctx.hAsub c0 hv1_0) (hst0 v1 hv1_0).2.1 (mem_filter.mp hv1).2 (hA0_nd3 v1 hv1_0)).2.1
            have hds9 : 9 ≤ ctx.d2 ctx.s := by have := ctx.hsmax v1 (ctx.hAsub c0 hv1_0); change ctx.d2 v1 ≤ ctx.d2 ctx.s at this; omega
            have hnds3 : 3 ≤ ctx.need ctx.s := by
              have hnd := ctx.hneed_def ctx.s; rw [if_pos (ctx.hFsub ctx.hsF), if_pos ctx.hsF] at hnd
              change ctx.need ctx.s = ctx.d2 ctx.s - 6 at hnd; omega
            have hsub_tot := hHA_sum_ge (insert ctx.s ((ctx.A c0).filter fun v => ctx.d4 v = 1))
              (insert_subset (ctx.hFsub ctx.hsF) ((filter_subset _ _).trans (ctx.hAsub c0)))
            have hsn : ctx.s ∉ (ctx.A c0).filter fun v => ctx.d4 v = 1 := fun h => (hst0 ctx.s (mem_filter.mp h).1).2.1 ctx.hsF
            rw [sum_insert hsn] at hsub_tot
            have hsumW1 : ((ctx.A c0).filter fun v => ctx.d4 v = 1).card ≤
                ∑ v ∈ (ctx.A c0).filter fun v => ctx.d4 v = 1, (ctx.Heavy.filter fun cH => v ∈ ctx.A cH).card := by
              calc _ = ∑ _v ∈ (ctx.A c0).filter fun v => ctx.d4 v = 1, 1 := by simp
                _ ≤ _ := sum_le_sum fun v hv =>
                    (hnd3_W1 v (ctx.hAsub c0 (mem_filter.mp hv).1) (hst0 v (mem_filter.mp hv).1).2.1 (mem_filter.mp hv).2 (hA0_nd3 v (mem_filter.mp hv).1)).2.2.2
            by_cases h27 : ctx.W c2 = 7
            · have hst2 := ctx.stuck_W7_char hc2U h27 (hno c2 hc2U)
              have hL1 : (ctx.Light.filter fun cL => ctx.s ∈ ctx.A cL).card ≤ 1 := by
                have hsub : ctx.Light.filter (fun cL => ctx.s ∈ ctx.A cL) ⊆ {c1} := fun c hc => by
                  have hcL := (mem_filter.mp hc).1; have hsA := (mem_filter.mp hc).2; rw [hL_eq] at hcL
                  rcases mem_insert.mp hcL with rfl | h'; exact absurd ctx.hsF (hst0 ctx.s hsA).2.1
                  rcases mem_insert.mp h' with hEq | h''; exact mem_singleton.mpr hEq
                  rw [mem_singleton.mp h''] at hsA; exact absurd ctx.hsF (hst2 ctx.s hsA).2.1
                exact (card_le_card hsub).trans (by rw [card_singleton])
              have := hs_H_slots 1 hL1; omega
            · have hL2 : (ctx.Light.filter fun cL => ctx.s ∈ ctx.A cL).card ≤ 2 := by
                have hsub : ctx.Light.filter (fun cL => ctx.s ∈ ctx.A cL) ⊆ ctx.Light.erase c0 := fun c hc =>
                  mem_erase.mpr ⟨fun h => (hst0 ctx.s (h ▸ (mem_filter.mp hc).2)).2.1 ctx.hsF, (mem_filter.mp hc).1⟩
                exact (card_le_card hsub).trans (by rw [card_erase_of_mem hc0L, hL3])
              have := hs_H_slots 2 hL2; omega

end CtxH2
end E19L1H1H2_H2
end

open Finset E19H43Core E19L1H1Core E19L1H1H2 E19L1H1H2_H2 in
set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro L L3 P hsize hlin hcov hL3eq hW12 hb4 hn4 hno3 hno6 h7 hPne U x S w A Lt av pA ls hUsub hUne hbranch
  have hpack := E19H2R1Pack.exists_pack L hsize hlin hcov hL3eq hW12 hb4 hn4 hno3 hno6 h7 hPne
  obtain ⟨hn3_eq, hc3_prop, hw_ab, hcnt_ab, ha_le2, hsum_a, hsum_b, hw_ge3,
    hinter_all, hw2min, hlight_sing, hsF, hFsub, _hstar,
    hsmax, hF_ge2, hF_q2, hF_blk3, hF_blk, hAsub, hAval, hAdeg, hmove, hswap2⟩ := hpack.choose_spec
  let c3 := x.1
  let s := x.2.1
  let F := x.2.2.1
  let a : Fin 7 → ℕ := fun c => (L3.attach.filter fun X => c3 X = c ∧ X.1.card = 4).card
  let b : Fin 7 → ℕ := fun c => (L3.attach.filter fun X => c3 X = c ∧ X.1.card = 3).card
  let need : Fin 13 → ℕ := fun v => if v ∈ P then
    (if v ∈ F then (L.filter fun e => e.card = 2 ∧ v ∈ e).card - 6 else (L.filter fun e => e.card = 2 ∧ v ∈ e).card - 5) else 0
  have hprof := profile_bounds_h2 hw_ab ha_le2 hsum_a hsum_b (by omega) (by omega) hw_ge3
  obtain ⟨_hsum_w, hw_split, hH_le4, hL_ge3, _h12_le1, _h11_5, h11_6, h11_pair_raw⟩ := hprof
  have hH_le4' : (univ.filter fun c : Fin 7 => 6 ≤ w c).card ≤ 4 := hH_le4
  have hL_ge3' : 3 ≤ (univ.filter fun c : Fin 7 => w c ≤ 4).card := hL_ge3
  have h11_le2 : (univ.filter fun c : Fin 7 => 11 ≤ w c).card ≤ 2 := h11_6 rfl
  have h11_pair : ∀ c₁ c₂ : Fin 7, c₁ ≠ c₂ → 11 ≤ w c₁ → 11 ≤ w c₂ →
      w c₁ = 11 ∧ w c₂ = 11 ∧ a c₁ = 2 ∧ a c₂ = 2 ∧ b c₁ = 1 ∧ b c₂ = 1 ∧
      (∀ c : Fin 7, c ≠ c₁ → c ≠ c₂ → w c ≤ 4) := fun c₁ c₂ hne h1 h2 =>
    (h11_pair_raw c₁ c₂ hne h1 h2).2
  have hsumW_b := sumW_bounds_h2 L hsize hlin hcov hb4 hn4 (by omega) (by omega) F hFsub hF_ge2 hF_blk
  have hsumW_eq : ∑ c : Fin 7, (w c + (A c).card) = 20 + 3 * (L.filter fun e => e.card = 3).card + ∑ v ∈ P, need v := by
    have hsw : ∑ c : Fin 7, w c = 20 + 3 * (L.filter fun e => e.card = 3).card := by
      calc ∑ c : Fin 7, w c = ∑ c : Fin 7, (4 * a c + 3 * b c) := sum_congr rfl fun c _ => hw_ab c
        _ = 4 * ∑ c : Fin 7, a c + 3 * ∑ c : Fin 7, b c := by rw [sum_add_distrib, ← mul_sum, ← mul_sum]
        _ = 20 + 3 * (L.filter fun e => e.card = 3).card := by rw [hsum_a, hsum_b, hn3_eq]
    have hsA : ∑ c : Fin 7, (A c).card = ∑ v ∈ P, need v := by
      calc ∑ c : Fin 7, (A c).card
          = ∑ c : Fin 7, ∑ v ∈ P, if v ∈ A c then 1 else 0 := sum_congr rfl fun c _ => by
              rw [sum_boole, Nat.cast_id]; congr 1; ext v; simp only [mem_filter, iff_and_self]; exact fun h => hAsub c h
        _ = ∑ v ∈ P, ∑ c : Fin 7, if v ∈ A c then 1 else 0 := sum_comm
        _ = ∑ v ∈ P, need v := sum_congr rfl fun v hv => by rw [sum_boole, Nat.cast_id]; exact hAdeg v hv
    rw [sum_add_distrib, hsw, hsA]
  let ctx : CtxH2 := {
    L := L, hsize := hsize, hlin := hlin, hcov := hcov, hW12 := hW12, hb4 := hb4, hn4 := hn4, hn3_eq := hn3_eq,
    c3 := c3, hc3 := hc3_prop, S := S, hS_def := fun _ => rfl, a := a, b := b, w := w,
    ha_def := fun _ => rfl, hb_def := fun _ => rfl, hw_def := fun _ => rfl,
    hw_ab := hw_ab, hcnt_ab := hcnt_ab, ha_le2 := ha_le2, hsum_a := hsum_a, hsum_b := hsum_b,
    hw_ge3 := hw_ge3, hw_split := hw_split, hH_le4 := hH_le4', hL_ge3 := hL_ge3', h11_le2 := h11_le2,
    h11_pair := h11_pair, hinter_all := hinter_all, hw2min := hw2min, hlight_sing := hlight_sing,
    s := s, P := P, F := F, hP_def := rfl, hsF := hsF, hFsub := hFsub, hsmax := hsmax,
    hF_ge2 := hF_ge2, hF_q2 := hF_q2, hF_blk3 := hF_blk3, hF_blk := hF_blk,
    hP_le6 := hsumW_b.2.1 hn3_eq,
    need := need, hneed_def := fun _ => rfl, A := A, hAsub := hAsub, hAval := hAval, hAdeg := hAdeg,
    hmove := hmove, hswap2 := hswap2,
    hsumW_P4 := fun h => hsumW_eq ▸ hsumW_b.2.2.1 h,
    hsumW_P5 := fun h => hsumW_eq ▸ hsumW_b.2.2.2.1 h
  }
  by_contra hno
  have hno' : ∀ c ∈ U, ¬ ctx.CanLast U c := fun c hcU hcl => hno ⟨c, hcU, hcl⟩
  rcases hbranch with hP3 | ⟨hP4, ⟨c0, hc0UL, hW0_7⟩ | ⟨c0, hc0UL, hW0_8, cLow, hcLowL, hcLowU, hWLow6⟩⟩
  · exact ctx.peel_P_le3 hUsub hUne hP3 hno'
  · by_cases hex8 : ∃ c1 ∈ U ∩ ctx.Light, 8 ≤ ctx.W c1
    · obtain ⟨c1, hc1UL, hW1_8⟩ := hex8
      exact ctx.no_WL7_and_WL8 hUsub hP4 hno' (mem_inter.mp hc0UL).1 (mem_inter.mp hc0UL).2 hW0_7
        (mem_inter.mp hc1UL).1 (mem_inter.mp hc1UL).2 hW1_8
    · push Not at hex8
      have hUL7 : ∀ c ∈ U ∩ ctx.Light, ctx.W c = 7 := fun c hc => by
        have h7 := ctx.all_W_ge7 hno' c (mem_inter.mp hc).1
        have hlt := hex8 c hc; omega
      exact ctx.peel_WL_eq7 hUsub hP4 hno' ⟨c0, hc0UL⟩ hUL7
  · exact ctx.peel_WL_eq8_K1 hUsub hP4 hno' (mem_inter.mp hc0UL).1 (mem_inter.mp hc0UL).2 hW0_8
      hcLowU hcLowL hWLow6
