import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1

/-!
# Proof of `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H4.R1.H3.R1.H3.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H4`

Closes `6 <= |P|, WL = 8 (K0)` peeling branch for `n = 13, n_4 = 5, n_3 = 6`.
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
-- Section 9: peel_WL_eq8_K0_Pge6 (P.card = 6, K0: all Light >= 7, U∩Light >= 8)
-- ============================================================================

lemma P6_need_parity (ctx : CtxH2) {v : Fin 13} (hvP : v ∈ ctx.P) (hd4 : ctx.d4 v = 1) :
    (v ∉ ctx.F → ctx.need v = 2 ∨ ctx.need v = 4) ∧
    (v ∈ ctx.F → ctx.need v = 1 ∨ ctx.need v = 3) := by
  have hq3 := ctx.P_q_le3 hvP
  have hd12 := ctx.deg12 v
  have hnd := ctx.hneed_def v
  rw [if_pos hvP] at hnd
  change ctx.need v = if v ∈ ctx.F then ctx.d2 v - 6 else ctx.d2 v - 5 at hnd
  constructor
  · intro hvnF; rw [if_neg hvnF] at hnd; omega
  · intro hvF; rw [if_pos hvF] at hnd; omega

lemma P6_need_s_ge3 (ctx : CtxH2) (hP6 : ctx.P.card = 6)
    (hsum : 12 ≤ ∑ v ∈ ctx.P, ctx.need v) : 3 ≤ ctx.need ctx.s := by
  have hP4 : 4 ≤ ctx.P.card := by omega
  have hF2 : 2 ≤ ctx.F.card := ctx.hF_ge2 hP4
  have hW0_1 : (ctx.P.filter fun v => ctx.d4 v = 0).card ≤ 1 := by
    have := ctx.two_W0P_add_P_le9; omega
  have hnd_s := ctx.hneed_def ctx.s
  rw [if_pos (ctx.hFsub ctx.hsF), if_pos ctx.hsF] at hnd_s
  change ctx.need ctx.s = ctx.d2 ctx.s - 6 at hnd_s
  by_contra hlt
  have hds8 : ctx.d2 ctx.s ≤ 8 := by omega
  by_cases hds7 : ctx.d2 ctx.s ≤ 7
  · have hsum_le : ∑ v ∈ ctx.P, ctx.need v ≤ 12 - ctx.F.card := by
      have hpt : ∀ v ∈ ctx.P, ctx.need v + (if v ∈ ctx.F then 1 else 0) ≤ 2 := fun v hv => by
        have hle : ctx.d2 v ≤ ctx.d2 ctx.s := ctx.hsmax v hv
        have hnd := ctx.hneed_def v; rw [if_pos hv] at hnd
        change ctx.need v = if v ∈ ctx.F then ctx.d2 v - 6 else ctx.d2 v - 5 at hnd
        split_ifs at hnd ⊢ <;> omega
      have h1 := sum_le_sum hpt
      rw [sum_add_distrib] at h1
      have hFsum : ∑ v ∈ ctx.P, (if v ∈ ctx.F then (1 : ℕ) else 0) = ctx.F.card := by
        rw [sum_boole, Nat.cast_id]; congr 1; ext v; simp only [mem_filter]; exact and_iff_right_iff_imp.mpr fun h => ctx.hFsub h
      rw [hFsum] at h1; simp [hP6] at h1; omega
    omega
  · have hds_eq8 : ctx.d2 ctx.s = 8 := by omega
    have hs_d40 : ctx.d4 ctx.s = 0 := by
      have hq3 := ctx.P_q_le3 (ctx.hFsub ctx.hsF); have hd12 := ctx.deg12 ctx.s; omega
    have hother_d41 : ∀ v ∈ ctx.P.erase ctx.s, ctx.d4 v = 1 := fun v hv => by
      have hvP := mem_of_mem_erase hv; have hne := (mem_erase.mp hv).1
      have hq3 := ctx.P_q_le3 hvP
      by_contra hne1
      have hd40 : ctx.d4 v = 0 := by omega
      have hsub : ({ctx.s, v} : Finset (Fin 13)) ⊆ ctx.P.filter fun x => ctx.d4 x = 0 := by
        intro x hx
        rcases mem_insert.mp hx with rfl | hx'
        · exact mem_filter.mpr ⟨ctx.hFsub ctx.hsF, hs_d40⟩
        · rw [mem_singleton.mp hx']; exact mem_filter.mpr ⟨hvP, hd40⟩
      have hc := card_le_card hsub; rw [card_pair hne.symm] at hc; omega
    have hpt : ∀ v ∈ ctx.P.erase ctx.s, ctx.need v + (if v ∈ ctx.F then 1 else 0) ≤ 2 := fun v hv => by
      have hvP := mem_of_mem_erase hv
      have hd41 := hother_d41 v hv
      have hle : ctx.d2 v ≤ 8 := hds_eq8 ▸ ctx.hsmax v hvP
      have hq3 := ctx.P_q_le3 hvP; have hd12 := ctx.deg12 v
      have hnd := ctx.hneed_def v; rw [if_pos hvP] at hnd
      change ctx.need v = if v ∈ ctx.F then ctx.d2 v - 6 else ctx.d2 v - 5 at hnd
      split_ifs at hnd ⊢ <;> omega
    have h1 := sum_le_sum hpt
    rw [sum_add_distrib] at h1
    have hFsum : ∑ v ∈ ctx.P.erase ctx.s, (if v ∈ ctx.F then (1 : ℕ) else 0) = ctx.F.card - 1 := by
      rw [sum_boole, Nat.cast_id]
      have hEq : (ctx.P.erase ctx.s).filter (fun v => v ∈ ctx.F) = ctx.F.erase ctx.s := by
        ext v; simp only [mem_filter, mem_erase]; exact ⟨fun ⟨⟨hne, _⟩, hvF⟩ => ⟨hne, hvF⟩, fun ⟨hne, hvF⟩ => ⟨⟨hne, ctx.hFsub hvF⟩, hvF⟩⟩
      rw [hEq, card_erase_of_mem ctx.hsF]
    rw [hFsum] at h1
    have hsp := add_sum_erase ctx.P ctx.need (ctx.hFsub ctx.hsF)
    have hcer : (ctx.P.erase ctx.s).card = 5 := by rw [card_erase_of_mem (ctx.hFsub ctx.hsF), hP6]
    simp [hcer] at h1; omega

lemma P6_empty_w6_hit (ctx : CtxH2) {cH cL : Fin 7} (hwH : ctx.w cH = 6) (hAH : ctx.A cH = ∅)
    (hWL : 8 ≤ ctx.W cL) {v : Fin 13} (hvA : v ∈ ctx.A cL) (hd4 : ctx.d4 v = 1) :
    v ∈ ctx.S cH ∧ ctx.d3 v = 1 ∧ ctx.d2 v = 7 ∧ ctx.need v = 2 - if v ∈ ctx.F then 1 else 0 := by
  have hvP := ctx.hAsub cL hvA
  have hq3 := ctx.P_q_le3 hvP
  have hd12 := ctx.deg12 v
  have hd2_ge7 : 7 ≤ ctx.d2 v := by omega
  have hvSH : v ∈ ctx.S cH := by
    by_contra hnS
    have hav := ctx.avail_ge_H (v := v) (c := cH) hnS
    have hnA : v ∉ ctx.A cH := by rw [hAH]; exact notMem_empty v
    have hm := ctx.move1 hvA hnS hnA (by omega)
    dsimp only [W] at hm hWL; rw [hAH, card_empty, hwH] at hm; omega
  have haH0 : ctx.a cH = 0 := by have := ctx.hw_ab cH; omega
  have hd3_ge1 : 1 ≤ ctx.d3 v := by
    have hv_bi := ctx.hS_def cH ▸ hvSH
    obtain ⟨B, hBF, hvB⟩ := mem_biUnion.mp hv_bi
    have hBc : ctx.c3 B = cH := (mem_filter.mp hBF).2
    have hBL : B.1 ∈ ctx.L := (mem_filter.mp B.2).1
    have hB3 : 3 ≤ B.1.card := (mem_filter.mp B.2).2
    have hB4 : B.1.card ≤ 4 := ctx.hb4 B.1 hBL
    have hBne4 : B.1.card ≠ 4 := fun h4 => by
      have hpos : 1 ≤ ctx.a cH := by
        rw [ctx.ha_def cH]; exact card_pos.mpr ⟨B, mem_filter.mpr ⟨mem_attach _ _, hBc, h4⟩⟩
      omega
    exact card_pos.mpr ⟨B.1, mem_filter.mpr ⟨hBL, by omega, hvB⟩⟩
  have hd3_1 : ctx.d3 v = 1 := by omega
  have hd2_7 : ctx.d2 v = 7 := by omega
  have hnd := ctx.hneed_def v; rw [if_pos hvP] at hnd
  change ctx.need v = if v ∈ ctx.F then ctx.d2 v - 6 else ctx.d2 v - 5 at hnd
  exact ⟨hvSH, hd3_1, hd2_7, by split_ifs at hnd ⊢ <;> omega⟩

lemma P6_moveNF_F_le (ctx : CtxH2) {c1 c2 : Fin 7}
    (hc1L : c1 ∈ ctx.Light) (hc2L : c2 ∈ ctx.Light)
    (hW1 : ctx.W c1 = 8) (hW2 : ctx.W c2 = 7)
    (hFlt : (ctx.A c1 ∩ ctx.F).card < (ctx.A c2 ∩ ctx.F).card) :
    ctx.A c1 \ ctx.F ⊆ ctx.S c2 ∪ ctx.A c2 := fun v hv => by
  have hv1 := (mem_sdiff.mp hv).1; have hvnF := (mem_sdiff.mp hv).2
  by_cases hvS : v ∈ ctx.S c2
  · exact mem_union_left _ hvS
  · by_cases hvA : v ∈ ctx.A c2
    · exact mem_union_right _ hvA
    · exfalso
      have hw1 : ctx.w c1 ≤ 4 := (mem_filter.mp hc1L).2
      have hw2 : ctx.w c2 ≤ 4 := (mem_filter.mp hc2L).2
      have hav := ctx.avail_light_ge2 (ctx.hAsub c1 hv1) hw2 hvS
      have hnf := ctx.moveNF hv1 hvS hvA (by omega) hw1 hw2 (by omega) hvnF
      have hsp1 := card_sdiff_add_card_inter (ctx.A c1) ctx.F
      have hsp2 := card_sdiff_add_card_inter (ctx.A c2) ctx.F
      dsimp only [W, Wnf] at hW1 hW2 hnf; omega

lemma P6_F2_every_4blk_hits_P (ctx : CtxH2) (hP6 : ctx.P.card = 6) (hF2 : ctx.F.card = 2) :
    (∀ b ∈ ctx.L.filter fun e => e.card = 4, (b ∩ ctx.P).card = 1) ∧
    (∀ c : Fin 7, ctx.w c = 4 → (ctx.S c ∩ ctx.P).card = 1) := by
  have hle1 : ∀ b ∈ ctx.L.filter fun e => e.card = 4, (b ∩ ctx.P).card ≤ 1 := fun b hb => by
    by_contra hgt
    have := ctx.hF_blk b hb (by omega); omega
  have hD4_ge5 : 5 ≤ ∑ v ∈ ctx.P, ctx.d4 v := by
    have hW0_1 : (ctx.P.filter fun v => ctx.d4 v = 0).card ≤ 1 := by
      have := ctx.two_W0P_add_P_le9; omega
    have h1 : (ctx.P.filter fun v => ctx.d4 v = 1).card ≤ ∑ v ∈ ctx.P, ctx.d4 v := by
      calc (ctx.P.filter fun v => ctx.d4 v = 1).card
          = ∑ v ∈ ctx.P, if ctx.d4 v = 1 then 1 else 0 := by rw [sum_boole, Nat.cast_id]
        _ ≤ ∑ v ∈ ctx.P, ctx.d4 v := sum_le_sum fun v _ => by split_ifs <;> omega
    have hu : (ctx.P.filter fun v => ctx.d4 v = 0) ∪ (ctx.P.filter fun v => ctx.d4 v = 1) = ctx.P := by
      ext v; simp only [mem_union, mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hv; have := ctx.P_q_le3 hv; by_cases h0 : ctx.d4 v = 0; exact Or.inl ⟨hv, h0⟩; exact Or.inr ⟨hv, by omega⟩
    have hd : Disjoint (ctx.P.filter fun v => ctx.d4 v = 0) (ctx.P.filter fun v => ctx.d4 v = 1) :=
      disjoint_left.mpr fun v h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    have hsp := card_union_of_disjoint hd; rw [hu, hP6] at hsp; omega
  have hsum_eq : ∑ b ∈ ctx.L.filter (fun e => e.card = 4), (b ∩ ctx.P).card = ∑ v ∈ ctx.P, ctx.d4 v := by
    calc ∑ b ∈ ctx.L.filter (fun e => e.card = 4), (b ∩ ctx.P).card
        = ∑ b ∈ ctx.L.filter (fun e => e.card = 4), ∑ v ∈ ctx.P, if v ∈ b then 1 else 0 :=
            sum_congr rfl fun b _ => by rw [sum_boole, Nat.cast_id]; congr 1; ext v; simp [and_comm]
      _ = ∑ v ∈ ctx.P, ∑ b ∈ ctx.L.filter (fun e => e.card = 4), if v ∈ b then 1 else 0 := sum_comm
      _ = ∑ v ∈ ctx.P, ctx.d4 v := sum_congr rfl fun v _ => by
            rw [sum_boole, Nat.cast_id]; dsimp only [d4]; congr 1; ext b; simp [and_assoc]
  have hall1 : ∀ b ∈ ctx.L.filter fun e => e.card = 4, (b ∩ ctx.P).card = 1 := fun b hb => by
    by_contra hne
    have hb0 : (b ∩ ctx.P).card = 0 := by have := hle1 b hb; omega
    have hsp := add_sum_erase (ctx.L.filter fun e => e.card = 4) (fun x => (x ∩ ctx.P).card) hb
    have hrest : ∑ x ∈ (ctx.L.filter fun e => e.card = 4).erase b, (x ∩ ctx.P).card ≤ 4 := by
      calc _ ≤ ∑ _x ∈ (ctx.L.filter fun e => e.card = 4).erase b, 1 := sum_le_sum fun x hx => hle1 x (mem_of_mem_erase hx)
        _ = 4 := by rw [sum_const, smul_eq_mul, mul_one, card_erase_of_mem hb, ctx.hn4]
    omega
  refine ⟨hall1, fun c hwc => ?_⟩
  have hac : ctx.a c = 1 := by have := ctx.hw_ab c; omega
  have h1 : ((ctx.L3.attach.filter fun X => ctx.c3 X = c ∧ X.1.card = 4)).card = 1 := by
    rw [← ctx.ha_def c]; exact hac
  obtain ⟨B, hB_eq⟩ := card_eq_one.mp h1
  have hB_m : B ∈ ctx.L3.attach.filter fun X => ctx.c3 X = c ∧ X.1.card = 4 := hB_eq.symm ▸ mem_singleton_self B
  have hBc : ctx.c3 B = c := (mem_filter.mp hB_m).2.1
  have hB4 : B.1.card = 4 := (mem_filter.mp hB_m).2.2
  have hsing : (ctx.L3.attach.filter fun X => ctx.c3 X = c) = {B} := by
    obtain ⟨B', hB'⟩ := card_eq_one.mp (ctx.hlight_sing c (by omega))
    have hEq : B = B' := mem_singleton.mp (hB' ▸ mem_filter.mpr ⟨mem_attach _ _, hBc⟩)
    exact hEq ▸ hB'
  have hS_eq : ctx.S c = B.1 := by rw [ctx.hS_def c, hsing, singleton_biUnion]
  rw [hS_eq]
  exact hall1 B.1 (mem_filter.mpr ⟨(mem_filter.mp B.2).1, hB4⟩)

lemma P6_W8_no_2good (ctx : CtxH2) {U : Finset (Fin 7)} (hno : ∀ c ∈ U, ¬ ctx.CanLast U c)
    {cL : Fin 7} (hcU : cL ∈ U) (hW8 : ctx.W cL = 8)
    {v1 v2 : Fin 13} (hv1 : v1 ∈ ctx.A cL) (hv2 : v2 ∈ ctx.A cL) (hne : v1 ≠ v2)
    (h1 : (ctx.A cL).card ≤ ctx.score U cL v1) (h2 : (ctx.A cL).card - 1 ≤ ctx.score U cL v2) : False := by
  have hsc_all : ∀ v ∈ ctx.A cL, (ctx.A cL).card - 2 ≤ ctx.score U cL v := fun v hv => by
    have := ctx.master_score hcU hv; dsimp only [W] at hW8; omega
  refine hno cL hcU (Or.inl fun b => ?_)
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
        rw [card_erase_of_mem (mem_erase.mpr ⟨hne.symm, hv2⟩), card_erase_of_mem hv1] at hc; omega
      · have h0 : ((ctx.A cL).filter fun v => ctx.score U cL v ≤ b).card = 0 := by
          rw [card_eq_zero, eq_empty_iff_forall_notMem]
          intro v hv; have := hsc_all v (mem_filter.mp hv).1; have := (mem_filter.mp hv).2; omega
        omega

lemma P6_W8_tutte4_U_sing (ctx : CtxH2) {U : Finset (Fin 7)} (hno : ∀ c ∈ U, ¬ ctx.CanLast U c)
    {c0 : Fin 7} (hUeq : U = {c0}) (hw0 : ctx.w c0 = 4) (hW0 : ctx.W c0 = 8)
    (hge3 : 3 ≤ ((ctx.A c0).filter fun v => 3 ≤ ctx.score U c0 v).card)
    (hno_d3 : ∀ v ∈ ctx.A c0, ctx.d4 v + ctx.d3 v ≤ 2) : False := by
  have hc0U : c0 ∈ U := hUeq.symm ▸ mem_singleton_self c0
  have hA0_4 : (ctx.A c0).card = 4 := by dsimp only [W] at hW0; omega
  have hpast0 : ∀ v ∈ ctx.A c0, ctx.pastA U c0 v = 0 := fun v _ => by
    dsimp only [pastA]; rw [hUeq, card_eq_zero, eq_empty_iff_forall_notMem]
    intro c' hc'; exact (mem_filter.mp hc').2.1 (mem_singleton.mp (mem_filter.mp hc').1)
  refine hno c0 hc0U (Or.inr (Or.inr (Or.inl ⟨by omega, hA0_4, fun v hv => by rw [ctx.dL3_eq v]; exact hno_d3 v hv,
    fun v hv => by have := ctx.master_score hc0U hv; dsimp only [score] at this; omega, ?_, ?_⟩)))
  · refine hge3.trans (card_le_card fun v hv => ?_)
    have hvA := (mem_filter.mp hv).1; have hsc := (mem_filter.mp hv).2
    refine mem_filter.mpr ⟨hvA, ?_⟩
    dsimp only [score] at hsc; omega
  · have hEq : (ctx.A c0).filter (fun v => ctx.pastA U c0 v = 0) = ctx.A c0 :=
      filter_true_of_mem fun v hv => hpast0 v hv
    rw [hEq, hA0_4]; omega

-- Helper: if cL ∈ Light, v ∈ A c0, v ∈ S cL, cL ≠ c0 => 1 <= Hbonus v c0!
lemma P6_Hbonus_of_SL (ctx : CtxH2) {c0 cL : Fin 7} (hne : cL ≠ c0)
    (hcL : cL ∈ ctx.Light) {v : Fin 13} (hvS : v ∈ ctx.S cL) : 1 ≤ ctx.Hbonus v c0 := by
  have hpos : 1 ≤ (univ.filter fun c' : Fin 7 => c' ≠ c0 ∧ v ∈ ctx.S c' ∧
      (ctx.w c' ≤ 4 ∨ ∃ A : ↑ctx.L3, ctx.c3 A = c' ∧ v ∈ A.1 ∧ ctx.w c0 + A.1.card < ctx.w c')).card :=
    card_pos.mpr ⟨cL, mem_filter.mpr ⟨mem_univ cL, hne, hvS, Or.inl (mem_filter.mp hcL).2⟩⟩
  exact hpos.trans (ctx.Hbonus_ge_light_and_heavy v c0)

-- Helper: if ∃ v1 ≠ v2 in A c0 with bon(v1) >= 2 and bon(v2) >= 1, kill c0!
-- Even simpler: if ∑ v ∈ A c0, bon v >= |A c0| + 1 AND ≥ 2 vertices have bon >= 1, kill!
lemma P6_kill_of_sum_bon (ctx : CtxH2) {U : Finset (Fin 7)} (hno : ∀ c ∈ U, ¬ ctx.CanLast U c)
    {c0 : Fin 7} (hc0U : c0 ∈ U) (hW0 : ctx.W c0 = 8)
    (bon : Fin 13 → ℕ)
    (hbon_le : ∀ v ∈ ctx.A c0, (ctx.A c0).card - 2 + bon v ≤ ctx.score U c0 v)
    (hsum : (ctx.A c0).card + 1 ≤ ∑ v ∈ ctx.A c0, bon v)
    (h2pos : 2 ≤ ((ctx.A c0).filter fun v => 1 ≤ bon v).card) : False := by
  have hex2 : ∃ v1 ∈ ctx.A c0, 2 ≤ bon v1 := by
    by_contra hall1; push Not at hall1
    have hle : ∑ v ∈ ctx.A c0, bon v ≤ (ctx.A c0).card := by
      calc _ ≤ ∑ _v ∈ ctx.A c0, 1 := sum_le_sum fun v hv => by have := hall1 v hv; omega
        _ = (ctx.A c0).card := by simp
    omega
  obtain ⟨v1, hv1A, hbon1⟩ := hex2
  obtain ⟨v2, hv2m⟩ := card_pos.mp (by
    have hc := card_erase_of_mem (mem_filter.mpr ⟨hv1A, by omega⟩ : v1 ∈ (ctx.A c0).filter fun v => 1 ≤ bon v)
    omega : 0 < (((ctx.A c0).filter fun v => 1 ≤ bon v).erase v1).card)
  have hne : v1 ≠ v2 := (mem_erase.mp hv2m).1.symm
  have hv2A : v2 ∈ ctx.A c0 := (mem_filter.mp (mem_of_mem_erase hv2m)).1
  have hbon2 : 1 ≤ bon v2 := (mem_filter.mp (mem_of_mem_erase hv2m)).2
  have hsc1 := hbon_le v1 hv1A; have hsc2 := hbon_le v2 hv2A
  exact ctx.P6_W8_no_2good hno hc0U hW0 hv1A hv2A hne (by omega) (by omega)

-- ============================================================================
-- Branch 2: Heavy.card = 3 (P.card = 6, K0)
-- ============================================================================
set_option maxHeartbeats 1200000 in
lemma P6_K0_Heavy3 (ctx : CtxH2) {U : Finset (Fin 7)} (hUsub : U ⊆ ctx.Active)
    (hP6 : ctx.P.card = 6) (hno : ∀ c ∈ U, ¬ ctx.CanLast U c)
    (hall8L : ∀ c ∈ U ∩ ctx.Light, 8 ≤ ctx.W c)
    {c0 : Fin 7} (hc0U : c0 ∈ U) (hc0L : c0 ∈ ctx.Light) (hW0_8 : ctx.W c0 = 8)
    (hK0 : ∀ c ∈ ctx.Light, c ∉ U → 7 ≤ ctx.W c)
    (hH3 : ctx.Heavy.card = 3) : False := by
  have hP4 : 4 ≤ ctx.P.card := by omega
  have hF2 : 2 ≤ ctx.F.card := ctx.hF_ge2 hP4
  have hsum51 : ∑ c : Fin 7, ctx.W c ≤ 51 := ctx.sumW_P5 (by omega)
  have hL4 : ctx.Light.card = 4 := by have := ctx.light_add_heavy; omega
  obtain ⟨_, _, hH3_f, _⟩ := ctx.heavy_profile_6
  obtain ⟨hHsum, haH1⟩ := hH3_f hH3
  have huLH : ctx.Light ∪ ctx.Heavy = univ := by
    ext c; simp only [Light, Heavy, mem_union, mem_filter, mem_univ, true_and, iff_true]; exact ctx.hw_split c
  have hdLH : Disjoint ctx.Light ctx.Heavy := disjoint_left.mpr fun c h1 h2 => by
    have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hsum_all : ∑ c : Fin 7, ctx.W c = ∑ cL ∈ ctx.Light, ctx.W cL + ∑ cH ∈ ctx.Heavy, ctx.w cH + ∑ cH ∈ ctx.Heavy, (ctx.A cH).card := by
    have h1 : ∑ c : Fin 7, ctx.W c = ∑ cL ∈ ctx.Light, ctx.W cL + ∑ cH ∈ ctx.Heavy, ctx.W cH := by
      conv_lhs => rw [← huLH]; exact sum_union hdLH
    have h2 : ∑ cH ∈ ctx.Heavy, ctx.W cH = ∑ cH ∈ ctx.Heavy, ctx.w cH + ∑ cH ∈ ctx.Heavy, (ctx.A cH).card := by
      dsimp only [W]; exact sum_add_distrib
    omega
  let UL := U ∩ ctx.Light
  have hUL_sub : UL ⊆ ctx.Light := inter_subset_right
  have hc0UL : c0 ∈ UL := mem_inter.mpr ⟨hc0U, hc0L⟩
  have hUL_pos : 1 ≤ UL.card := card_pos.mpr ⟨c0, hc0UL⟩
  have hsumL_lb : 7 * ctx.Light.card + UL.card ≤ ∑ cL ∈ ctx.Light, ctx.W cL := by
    have hsp : ∑ cL ∈ ctx.Light, ctx.W cL = ∑ cL ∈ UL, ctx.W cL + ∑ cL ∈ ctx.Light \ UL, ctx.W cL :=
      (sum_sdiff hUL_sub).symm.trans (add_comm _ _)
    have h1 : 8 * UL.card ≤ ∑ cL ∈ UL, ctx.W cL := by
      calc _ = ∑ _c ∈ UL, 8 := by simp [mul_comm]
        _ ≤ _ := sum_le_sum fun c hc => hall8L c hc
    have h2 : 7 * (ctx.Light \ UL).card ≤ ∑ cL ∈ ctx.Light \ UL, ctx.W cL := by
      calc _ = ∑ _c ∈ ctx.Light \ UL, 7 := by simp [mul_comm]
        _ ≤ _ := sum_le_sum fun c hc => hK0 c (mem_sdiff.mp hc).1 (fun hU => (mem_sdiff.mp hc).2 (mem_inter.mpr ⟨hU, (mem_sdiff.mp hc).1⟩))
    have hcs : UL.card + (ctx.Light \ UL).card = ctx.Light.card := by
      rw [card_sdiff_of_subset hUL_sub]; have := card_le_card hUL_sub; omega
    omega
  have haH_eq1 : ∑ cH ∈ ctx.Heavy, ctx.a cH = 1 := by omega
  have hHA0 : ∑ cH ∈ ctx.Heavy, (ctx.A cH).card = 0 := by omega
  have hUL_eq1 : UL.card = 1 := by omega
  have hsumL_29 : ∑ cL ∈ ctx.Light, ctx.W cL = 29 := by omega
  have hUL_sing : UL = {c0} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hc0UL) (by rw [card_singleton, hUL_eq1])).symm
  have hU_sing : U = {c0} := by
    ext c; simp only [mem_singleton]; constructor
    · intro hcU
      rcases ctx.hw_split c with h4 | h6
      · exact mem_singleton.mp (hUL_sing ▸ mem_inter.mpr ⟨hcU, mem_filter.mpr ⟨mem_univ c, h4⟩⟩)
      · exfalso
        have hpos : 1 ≤ (ctx.A c).card := card_pos.mpr (mem_filter.mp (hUsub hcU)).2
        have := single_le_sum (s := ctx.Heavy) (f := fun x => (ctx.A x).card) (fun _ _ => Nat.zero_le _) (mem_filter.mpr ⟨mem_univ c, h6⟩)
        omega
    · rintro rfl; exact hc0U
  have hall_L_a1 : ∀ cL ∈ ctx.Light, ctx.a cL = 1 ∧ ctx.w cL = 4 := by
    have hsum_aL : ∑ cL ∈ ctx.Light, ctx.a cL = 4 := by
      have hsp : ∑ c : Fin 7, ctx.a c = ∑ cL ∈ ctx.Light, ctx.a cL + ∑ cH ∈ ctx.Heavy, ctx.a cH := by
        conv_lhs => rw [← huLH]; exact sum_union hdLH
      have := ctx.hsum_a; omega
    have ha_le1 : ∀ cL ∈ ctx.Light, ctx.a cL ≤ 1 := fun cL hcL => by
      have := (mem_filter.mp hcL).2; have := ctx.hw_ab cL; omega
    intro cL hcL
    have ha1 : ctx.a cL = 1 := by
      by_contra hne
      have ha0 : ctx.a cL = 0 := by have := ha_le1 cL hcL; omega
      have hsp := add_sum_erase ctx.Light ctx.a hcL
      have hrest : ∑ x ∈ ctx.Light.erase cL, ctx.a x ≤ 3 := by
        calc _ ≤ ∑ _x ∈ ctx.Light.erase cL, 1 := sum_le_sum fun x hx => ha_le1 x (mem_of_mem_erase hx)
          _ = 3 := by rw [sum_const, smul_eq_mul, mul_one, card_erase_of_mem hcL, hL4]
      omega
    have hw4 : ctx.w cL = 4 := by have := ctx.hw_ab cL; have := (mem_filter.mp hcL).2; omega
    exact ⟨ha1, hw4⟩
  have hw0_4 : ctx.w c0 = 4 := (hall_L_a1 c0 hc0L).2
  have hA0_4 : (ctx.A c0).card = 4 := by dsimp only [W] at hW0_8; omega
  have hLout_W7 : ∀ cL ∈ ctx.Light.erase c0, ctx.W cL = 7 ∧ (ctx.A cL).card = 3 ∧ cL ∉ U := fun cL hcL => by
    have hne : cL ≠ c0 := (mem_erase.mp hcL).1
    have hcLL : cL ∈ ctx.Light := mem_of_mem_erase hcL
    have hnU : cL ∉ U := by rw [hU_sing, mem_singleton]; exact hne
    have hge7 := hK0 cL hcLL hnU
    have hle7 : ctx.W cL ≤ 7 := by
      have hsp := add_sum_erase ctx.Light ctx.W hc0L
      have hsp2 := add_sum_erase (ctx.Light.erase c0) ctx.W hcL
      have hrest : 14 ≤ ∑ x ∈ (ctx.Light.erase c0).erase cL, ctx.W x := by
        calc 14 = ∑ _x ∈ (ctx.Light.erase c0).erase cL, 7 := by
              rw [sum_const, smul_eq_mul, card_erase_of_mem hcL, card_erase_of_mem hc0L, hL4]
          _ ≤ _ := sum_le_sum fun x hx => hK0 x (mem_of_mem_erase (mem_of_mem_erase hx)) (by
              rw [hU_sing, mem_singleton]; exact (mem_erase.mp (mem_of_mem_erase hx)).1)
      omega
    have hw4 := (hall_L_a1 cL hcLL).2
    dsimp only [W] at hge7 hle7; exact ⟨by dsimp only [W]; omega, by omega, hnU⟩
  -- Every cL ∈ Light.erase c0 has |A c0 ∩ A cL| >= 1, so ∑_{A c0} saved U v >= 3!
  have hsav_sum : 3 ≤ ∑ v ∈ ctx.A c0, ctx.saved U v := by
    have h1 : ∑ cL ∈ ctx.Light.erase c0, (ctx.A c0 ∩ ctx.A cL).card ≤ ∑ v ∈ ctx.A c0, ctx.saved U v := by
      calc ∑ cL ∈ ctx.Light.erase c0, (ctx.A c0 ∩ ctx.A cL).card
          = ∑ cL ∈ ctx.Light.erase c0, ∑ v ∈ ctx.A c0, if v ∈ ctx.A cL then 1 else 0 :=
              sum_congr rfl fun cL _ => by rw [sum_boole, Nat.cast_id]; rfl
        _ = ∑ v ∈ ctx.A c0, ∑ cL ∈ ctx.Light.erase c0, if v ∈ ctx.A cL then 1 else 0 := sum_comm
        _ ≤ ∑ v ∈ ctx.A c0, ctx.saved U v := sum_le_sum fun v _ => by
              rw [sum_boole, Nat.cast_id]; dsimp only [saved]
              exact card_le_card fun cL hcL => mem_filter.mpr ⟨mem_univ cL, (hLout_W7 cL (mem_filter.mp hcL).1).2.2, (mem_filter.mp hcL).2⟩
    have h2 : 3 ≤ ∑ cL ∈ ctx.Light.erase c0, (ctx.A c0 ∩ ctx.A cL).card := by
      calc 3 = ∑ _cL ∈ ctx.Light.erase c0, 1 := by rw [sum_const, smul_eq_mul, mul_one, card_erase_of_mem hc0L, hL4]
        _ ≤ _ := sum_le_sum fun cL hcL => by
              have hu := card_union_add_card_inter (ctx.A c0) (ctx.A cL)
              have hle := card_le_card (union_subset (ctx.hAsub c0) (ctx.hAsub cL))
              have h3 := (hLout_W7 cL hcL).2.1; omega
    omega
  -- Split on whether (A c0 ∩ F).Nonempty!
  by_cases hAF : (ctx.A c0 ∩ ctx.F).Nonempty
  · let bon : Fin 13 → ℕ := fun v => (if v ∈ ctx.F then 1 else 0) + ctx.saved U v
    have hbon_sc : ∀ v ∈ ctx.A c0, (ctx.A c0).card - 2 + bon v ≤ ctx.score U c0 v := fun v hv => by
      have := ctx.master_score hc0U hv; dsimp only [bon]; omega
    have hsum_bon : ∑ v ∈ ctx.A c0, bon v = (ctx.A c0 ∩ ctx.F).card + ∑ v ∈ ctx.A c0, ctx.saved U v := by
      dsimp only [bon]; rw [sum_add_distrib, sum_boole, Nat.cast_id]; rfl
    have hAF_pos : 1 ≤ (ctx.A c0 ∩ ctx.F).card := card_pos.mpr hAF
    by_cases hge5 : 5 ≤ ∑ v ∈ ctx.A c0, bon v
    · have h2pos : 2 ≤ ((ctx.A c0).filter fun v => 1 ≤ bon v).card := by
        by_contra hlt
        obtain ⟨v1, hv1m⟩ := card_pos.mp (by
          by_contra h0; push Not at h0
          have hzero : ∑ v ∈ ctx.A c0, bon v = 0 := sum_eq_zero fun v hv => by
            by_contra hne; exact (not_lt.mpr h0) (card_pos.mpr ⟨v, mem_filter.mpr ⟨hv, by omega⟩⟩)
          omega : 0 < ((ctx.A c0).filter fun v => 1 ≤ bon v).card)
        have hsing : ((ctx.A c0).filter fun v => 1 ≤ bon v) = {v1} :=
          (eq_of_subset_of_card_le (singleton_subset_iff.mpr hv1m) (by rw [card_singleton]; omega)).symm
        have hbon_le4 : bon v1 ≤ 4 := by
          dsimp only [bon, saved]
          have hsub : univ.filter (fun c' : Fin 7 => c' ∉ U ∧ v1 ∈ ctx.A c') ⊆ ctx.Light.erase c0 := fun c' hc' => by
            have hc'nU := (mem_filter.mp hc').2.1; have hv1A' := (mem_filter.mp hc').2.2
            rcases ctx.hw_split c' with h4 | h6
            · exact mem_erase.mpr ⟨fun h => hc'nU (h ▸ hc0U), mem_filter.mpr ⟨mem_univ c', h4⟩⟩
            · exfalso
              have hpos : 1 ≤ (ctx.A c').card := card_pos.mpr ⟨v1, hv1A'⟩
              have := single_le_sum (s := ctx.Heavy) (f := fun x => (ctx.A x).card) (fun _ _ => Nat.zero_le _) (mem_filter.mpr ⟨mem_univ c', h6⟩)
              omega
          have hc := (card_le_card hsub).trans (by rw [card_erase_of_mem hc0L, hL4])
          split_ifs <;> omega
        have hsum_eq : ∑ v ∈ ctx.A c0, bon v = bon v1 := by
          rw [← sum_filter_ne_zero]
          have hEq : (ctx.A c0).filter (fun v => bon v ≠ 0) = {v1} := by
            rw [← hsing]; ext v; simp only [mem_filter]; exact and_congr_right fun _ => by omega
          rw [hEq, sum_singleton]
        omega
      exact ctx.P6_kill_of_sum_bon hno hc0U hW0_8 bon hbon_sc (by omega) h2pos
    · -- ∑ bon = 4: EVERY v ∈ A c0 has bon v = 1 (else either ∑ >= 5 or some v has bon >= 2 & another >= 1!)
      have hsum4 : ∑ v ∈ ctx.A c0, bon v = 4 := by omega
      have hall_bon1 : ∀ v ∈ ctx.A c0, bon v = 1 := by
        by_contra hnot; push Not at hnot
        obtain ⟨v0, hv0A, hne1⟩ := hnot
        by_cases h0 : bon v0 = 0
        · have hsp := add_sum_erase (ctx.A c0) bon hv0A
          have hex2 : ∃ v1 ∈ (ctx.A c0).erase v0, 2 ≤ bon v1 := by
            by_contra hle1; push Not at hle1
            have hle : ∑ v ∈ (ctx.A c0).erase v0, bon v ≤ 3 := by
              calc _ ≤ ∑ _v ∈ (ctx.A c0).erase v0, 1 := sum_le_sum fun v hv => by have := hle1 v hv; omega
                _ = 3 := by rw [sum_const, smul_eq_mul, mul_one, card_erase_of_mem hv0A, hA0_4]
            omega
          obtain ⟨v1, hv1e, hbon1⟩ := hex2
          have hv1A := mem_of_mem_erase hv1e
          -- Can all other 2 vertices of (A c0).erase v0 have bon = 0? Then bon v1 = 4 => saved v1 = 3 AND v1 ∈ F!
          -- Wait: if bon v1 = 4, then v1 ∈ A c0 ∩ F and saved v1 = 3 => ALL 3 cL ∈ Light.erase c0 contain v1!
          -- Since each cL has |A cL| = 3, A cL = {v1} ∪ (P \ A c0), so (A c0 ∩ F) = {v1}, and EVERY cL has |A cL ∩ F| = |F| >= 2 > 1 = |A c0 ∩ F|!
          -- Then moveNF kills c0 via A c0 \ F ⊆ S cL ∪ A cL!
          by_cases hother : ∃ v2 ∈ (ctx.A c0).erase v1, 1 ≤ bon v2
          · obtain ⟨v2, hv2e, hbon2⟩ := hother
            exact ctx.P6_W8_no_2good hno hc0U hW0_8 hv1A (mem_of_mem_erase hv2e) (mem_erase.mp hv2e).1.symm
              (by have := hbon_sc v1 hv1A; omega) (by have := hbon_sc v2 (mem_of_mem_erase hv2e); omega)
          · push Not at hother
            have hbon1_eq4 : bon v1 = 4 := by
              have hsp1 := add_sum_erase (ctx.A c0) bon hv1A
              have hzero : ∑ v ∈ (ctx.A c0).erase v1, bon v = 0 := sum_eq_zero fun v hv => by have := hother v hv; omega
              omega
            have hv1F : v1 ∈ ctx.F := by
              by_contra hnF
              dsimp only [bon, saved] at hbon1_eq4; rw [if_neg hnF] at hbon1_eq4
              have hsub : univ.filter (fun c' : Fin 7 => c' ∉ U ∧ v1 ∈ ctx.A c') ⊆ ctx.Light.erase c0 := fun c' hc' => by
                rcases ctx.hw_split c' with h4 | h6
                · exact mem_erase.mpr ⟨fun h => (mem_filter.mp hc').2.1 (h ▸ hc0U), mem_filter.mpr ⟨mem_univ c', h4⟩⟩
                · exfalso
                  have hpos : 1 ≤ (ctx.A c').card := card_pos.mpr ⟨v1, (mem_filter.mp hc').2.2⟩
                  have := single_le_sum (s := ctx.Heavy) (f := fun x => (ctx.A x).card) (fun _ _ => Nat.zero_le _) (mem_filter.mpr ⟨mem_univ c', h6⟩)
                  omega
              have hc := (card_le_card hsub).trans (by rw [card_erase_of_mem hc0L, hL4]); omega
            have hAF_eq1 : (ctx.A c0 ∩ ctx.F).card = 1 := by
              have hsub : ctx.A c0 ∩ ctx.F ⊆ {v1} := fun v hv => by
                rw [mem_singleton]; by_contra hne
                have := hother v (mem_erase.mpr ⟨hne, (mem_inter.mp hv).1⟩)
                dsimp only [bon] at this; rw [if_pos (mem_inter.mp hv).2] at this; omega
              exact le_antisymm ((card_le_card hsub).trans (by simp)) hAF_pos
            -- Pick any cL ∈ Light.erase c0; A cL ∩ A c0 = {v1}, so A cL = {v1} ∪ (P \ A c0) => F ⊆ A cL => |A cL ∩ F| = |F| >= 2 > 1!
            obtain ⟨cL, hcLe⟩ := card_pos.mp (by rw [card_erase_of_mem hc0L, hL4]; omega : 0 < (ctx.Light.erase c0).card)
            have hcLL := mem_of_mem_erase hcLe
            have ⟨hWL7, hAL3, hcLnU⟩ := hLout_W7 cL hcLe
            have hAL_sub : ctx.A cL ⊆ insert v1 (ctx.P \ ctx.A c0) := fun v hv => by
              by_cases hvA0 : v ∈ ctx.A c0
              · by_cases hEq : v = v1
                · exact mem_insert.mpr (Or.inl hEq)
                · exfalso
                  have h1 : 1 ≤ ctx.saved U v := card_pos.mpr ⟨cL, mem_filter.mpr ⟨mem_univ cL, hcLnU, hv⟩⟩
                  have := hother v (mem_erase.mpr ⟨hEq, hvA0⟩); dsimp only [bon] at this; omega
              · exact mem_insert_of_mem (mem_sdiff.mpr ⟨ctx.hAsub cL hv, hvA0⟩)
            have hAL_eq : ctx.A cL = insert v1 (ctx.P \ ctx.A c0) :=
              eq_of_subset_of_card_le hAL_sub (by
                rw [card_insert_of_notMem (by simp [hv1A]), card_sdiff_of_subset (ctx.hAsub c0), hP6, hA0_4, hAL3])
            have hF_subAL : ctx.F ⊆ ctx.A cL := fun f hf => by
              rw [hAL_eq]
              by_cases hf0 : f ∈ ctx.A c0
              · have hfeq : f = v1 := by
                  by_contra hne; have := hother f (mem_erase.mpr ⟨hne, hf0⟩)
                  dsimp only [bon] at this; rw [if_pos hf] at this; omega
                exact mem_insert.mpr (Or.inl hfeq)
              · exact mem_insert_of_mem (mem_sdiff.mpr ⟨ctx.hFsub hf, hf0⟩)
            have hALF : ctx.F.card ≤ (ctx.A cL ∩ ctx.F).card := by
              rw [inter_eq_right.mpr hF_subAL]
            have hcov_nf := ctx.P6_moveNF_F_le hc0L hcLL hW0_8 hWL7 (by omega)
            -- Now v0 ∈ (A c0).erase v1 has v0 ∉ F and v0 ∉ A cL, so v0 ∈ S cL => Hbonus v0 c0 >= 1 => score v0 >= 3, and score v1 >= 6!
            have hv0_ne1 : v0 ≠ v1 := fun h => by rw [h] at h0; omega
            have hv0nF : v0 ∉ ctx.F := fun hf => by dsimp only [bon] at h0; rw [if_pos hf] at h0; omega
            have hv0nAL : v0 ∉ ctx.A cL := fun h => by
              have h1 : 1 ≤ ctx.saved U v0 := card_pos.mpr ⟨cL, mem_filter.mpr ⟨mem_univ cL, hcLnU, h⟩⟩
              dsimp only [bon] at h0; omega
            have hv0SL : v0 ∈ ctx.S cL := by
              rcases mem_union.mp (hcov_nf (mem_sdiff.mpr ⟨hv0A, hv0nF⟩)) with hS | hA
              · exact hS
              · exact absurd hA hv0nAL
            have hHb : 1 ≤ ctx.Hbonus v0 c0 := ctx.P6_Hbonus_of_SL (mem_erase.mp hcLe).1 hcLL hv0SL
            have hsc0 := ctx.master_score hc0U hv0A
            have hsc1 := hbon_sc v1 hv1A
            exact ctx.P6_W8_no_2good hno hc0U hW0_8 hv1A hv0A hv0_ne1.symm (by omega) (by omega)
        · have hge2 : 2 ≤ bon v0 := by omega
          have hex_other : ∃ v2 ∈ (ctx.A c0).erase v0, 1 ≤ bon v2 := by
            by_contra h0; push Not at h0
            have hsp := add_sum_erase (ctx.A c0) bon hv0A
            have hzero : ∑ v ∈ (ctx.A c0).erase v0, bon v = 0 := sum_eq_zero fun v hv => by have := h0 v hv; omega
            have hbon0_4 : bon v0 = 4 := by omega
            -- Exact same contradiction as bon v1 = 4 above!
            have hv0F : v0 ∈ ctx.F := by
              by_contra hnF; dsimp only [bon, saved] at hbon0_4; rw [if_neg hnF] at hbon0_4
              have hsub : univ.filter (fun c' : Fin 7 => c' ∉ U ∧ v0 ∈ ctx.A c') ⊆ ctx.Light.erase c0 := fun c' hc' => by
                rcases ctx.hw_split c' with h4 | h6
                · exact mem_erase.mpr ⟨fun h => (mem_filter.mp hc').2.1 (h ▸ hc0U), mem_filter.mpr ⟨mem_univ c', h4⟩⟩
                · exfalso
                  have hpos : 1 ≤ (ctx.A c').card := card_pos.mpr ⟨v0, (mem_filter.mp hc').2.2⟩
                  have := single_le_sum (s := ctx.Heavy) (f := fun x => (ctx.A x).card) (fun _ _ => Nat.zero_le _) (mem_filter.mpr ⟨mem_univ c', h6⟩)
                  omega
              have hc := (card_le_card hsub).trans (by rw [card_erase_of_mem hc0L, hL4]); omega
            obtain ⟨v2, hv2e⟩ := card_pos.mp (by rw [card_erase_of_mem hv0A, hA0_4]; omega : 0 < ((ctx.A c0).erase v0).card)
            obtain ⟨cL, hcLe⟩ := card_pos.mp (by rw [card_erase_of_mem hc0L, hL4]; omega : 0 < (ctx.Light.erase c0).card)
            have hcLL := mem_of_mem_erase hcLe
            have ⟨hWL7, hAL3, hcLnU⟩ := hLout_W7 cL hcLe
            have hAF_eq1 : (ctx.A c0 ∩ ctx.F).card = 1 := by
              have hsub : ctx.A c0 ∩ ctx.F ⊆ {v0} := fun v hv => by
                rw [mem_singleton]; by_contra hne
                have := h0 v (mem_erase.mpr ⟨hne, (mem_inter.mp hv).1⟩)
                dsimp only [bon] at this; rw [if_pos (mem_inter.mp hv).2] at this; omega
              exact le_antisymm ((card_le_card hsub).trans (by simp)) hAF_pos
            have hAL_sub : ctx.A cL ⊆ insert v0 (ctx.P \ ctx.A c0) := fun v hv => by
              by_cases hvA0 : v ∈ ctx.A c0
              · by_cases hEq : v = v0; exact mem_insert.mpr (Or.inl hEq)
                exfalso; have h1 : 1 ≤ ctx.saved U v := card_pos.mpr ⟨cL, mem_filter.mpr ⟨mem_univ cL, hcLnU, hv⟩⟩
                have := h0 v (mem_erase.mpr ⟨hEq, hvA0⟩); dsimp only [bon] at this; omega
              · exact mem_insert_of_mem (mem_sdiff.mpr ⟨ctx.hAsub cL hv, hvA0⟩)
            have hAL_eq : ctx.A cL = insert v0 (ctx.P \ ctx.A c0) :=
              eq_of_subset_of_card_le hAL_sub (by
                rw [card_insert_of_notMem (by simp [hv0A]), card_sdiff_of_subset (ctx.hAsub c0), hP6, hA0_4, hAL3])
            have hF_subAL : ctx.F ⊆ ctx.A cL := fun f hf => by
              rw [hAL_eq]
              by_cases hf0 : f ∈ ctx.A c0
              · have hfeq : f = v0 := by
                  by_contra hne; have := h0 f (mem_erase.mpr ⟨hne, hf0⟩)
                  dsimp only [bon] at this; rw [if_pos hf] at this; omega
                exact mem_insert.mpr (Or.inl hfeq)
              · exact mem_insert_of_mem (mem_sdiff.mpr ⟨ctx.hFsub hf, hf0⟩)
            have hcov_nf := ctx.P6_moveNF_F_le hc0L hcLL hW0_8 hWL7 (by rw [inter_eq_right.mpr hF_subAL]; omega)
            have hv2A := mem_of_mem_erase hv2e
            have hv2nF : v2 ∉ ctx.F := fun hf => by have := h0 v2 hv2e; dsimp only [bon] at this; rw [if_pos hf] at this; omega
            have hv2nAL : v2 ∉ ctx.A cL := fun h => by
              have h1 : 1 ≤ ctx.saved U v2 := card_pos.mpr ⟨cL, mem_filter.mpr ⟨mem_univ cL, hcLnU, h⟩⟩
              have := h0 v2 hv2e; dsimp only [bon] at this; omega
            have hv2SL : v2 ∈ ctx.S cL := by
              rcases mem_union.mp (hcov_nf (mem_sdiff.mpr ⟨hv2A, hv2nF⟩)) with hS | hA
              · exact hS
              · exact absurd hA hv2nAL
            have hHb := ctx.P6_Hbonus_of_SL (mem_erase.mp hcLe).1 hcLL hv2SL
            have hsc2 := ctx.master_score hc0U hv2A; have hsc0 := hbon_sc v0 hv0A
            exact ctx.P6_W8_no_2good hno hc0U hW0_8 hv0A hv2A (mem_erase.mp hv2e).1.symm (by omega) (by omega)
          obtain ⟨v2, hv2e, hbon2⟩ := hex_other
          exact ctx.P6_W8_no_2good hno hc0U hW0_8 hv0A (mem_of_mem_erase hv2e) (mem_erase.mp hv2e).1.symm
            (by have := hbon_sc v0 hv0A; omega) (by have := hbon_sc v2 (mem_of_mem_erase hv2e); omega)
      -- Now EVERY v ∈ A c0 has bon v = 1 => score v >= 3 AND d4 v + d3 v <= 2 => Tutte r=4 kills c0!
      refine ctx.P6_W8_tutte4_U_sing hno hU_sing hw0_4 hW0_8 ?_ ?_
      · have hEq : (ctx.A c0).filter (fun v => 3 ≤ ctx.score U c0 v) = ctx.A c0 :=
          filter_true_of_mem fun v hv => by have := hbon_sc v hv; have := hall_bon1 v hv; omega
        rw [hEq, hA0_4]; omega
      · intro v hv
        have hb1 := hall_bon1 v hv; dsimp only [bon] at hb1
        have hq3 := ctx.P_q_le3 (ctx.hAsub c0 hv); have hd12 := ctx.deg12 v
        have hnd := ctx.hneed_def v; rw [if_pos (ctx.hAsub c0 hv)] at hnd
        change ctx.need v = if v ∈ ctx.F then ctx.d2 v - 6 else ctx.d2 v - 5 at hnd
        have hps := ctx.pastA_add_saved hc0U hv
        split_ifs at hb1 hnd <;> omega
  · -- A c0 ∩ F = ∅ => F = P \ A c0 (size 2)!
    have hdisjF : Disjoint (ctx.A c0) ctx.F := disjoint_left.mpr fun v hv0 hvF => hAF ⟨v, mem_inter.mpr ⟨hv0, hvF⟩⟩
    have hF_eq : ctx.F = ctx.P \ ctx.A c0 :=
      eq_of_subset_of_card_le (subset_sdiff.mpr ⟨ctx.hFsub, hdisjF.symm⟩)
        (by rw [card_sdiff_of_subset (ctx.hAsub c0), hP6, hA0_4]; omega)
    have hAF0 : (ctx.A c0 ∩ ctx.F).card = 0 := by rw [disjoint_iff_inter_eq_empty.mp hdisjF, card_empty]
    by_cases hex_F : ∃ cL ∈ ctx.Light.erase c0, 1 ≤ (ctx.A cL ∩ ctx.F).card
    · obtain ⟨cL, hcLe, hALF⟩ := hex_F
      have hcLL := mem_of_mem_erase hcLe
      have ⟨hWL7, _, hcLnU⟩ := hLout_W7 cL hcLe
      have hcov_nf := ctx.P6_moveNF_F_le hc0L hcLL hW0_8 hWL7 (by omega)
      -- Every v ∈ A c0 is in S cL ∪ A cL => score v >= 3 AND d4 v + d3 v <= 2 (since w cL = 4 => b cL = 0!)
      have hall_sc3 : ∀ v ∈ ctx.A c0, 3 ≤ ctx.score U c0 v := fun v hv => by
        have hvnF : v ∉ ctx.F := fun hf => disjoint_left.mp hdisjF hv hf
        have hms := ctx.master_score hc0U hv
        rcases mem_union.mp (hcov_nf (mem_sdiff.mpr ⟨hv, hvnF⟩)) with hS | hA
        · have := ctx.P6_Hbonus_of_SL (mem_erase.mp hcLe).1 hcLL hS; omega
        · have : 1 ≤ ctx.saved U v := card_pos.mpr ⟨cL, mem_filter.mpr ⟨mem_univ cL, hcLnU, hA⟩⟩; omega
      have hall_dL3 : ∀ v ∈ ctx.A c0, ctx.d4 v + ctx.d3 v ≤ 2 := fun v hv => by
        have hvnF : v ∉ ctx.F := fun hf => disjoint_left.mp hdisjF hv hf
        have hq3 := ctx.P_q_le3 (ctx.hAsub c0 hv); have hd12 := ctx.deg12 v
        rcases mem_union.mp (hcov_nf (mem_sdiff.mpr ⟨hv, hvnF⟩)) with hS | hA
        · -- v ∈ S cL and w cL = 4 (b cL = 0) => d4 v = 1!
          have hb0 : ctx.b cL = 0 := by have := (hall_L_a1 cL hcLL).2; have := ctx.hw_ab cL; omega
          have hd4_ge1 : 1 ≤ ctx.d4 v := by
            have hv_bi := ctx.hS_def cL ▸ hS
            obtain ⟨B, hBF, hvB⟩ := mem_biUnion.mp hv_bi
            have hBc := (mem_filter.mp hBF).2
            have hBL := (mem_filter.mp B.2).1; have hB3 := (mem_filter.mp B.2).2; have hB4 := ctx.hb4 B.1 hBL
            have hBne3 : B.1.card ≠ 3 := fun h3 => by
              have hpos : 1 ≤ ctx.b cL := by rw [ctx.hb_def cL]; exact card_pos.mpr ⟨B, mem_filter.mpr ⟨mem_attach _ _, hBc, h3⟩⟩
              omega
            exact card_pos.mpr ⟨B.1, mem_filter.mpr ⟨hBL, by omega, hvB⟩⟩
          omega
        · have hsav : 1 ≤ ctx.saved U v := card_pos.mpr ⟨cL, mem_filter.mpr ⟨mem_univ cL, hcLnU, hA⟩⟩
          have hps := ctx.pastA_add_saved hc0U hv
          have hnd := ctx.hneed_def v; rw [if_pos (ctx.hAsub c0 hv), if_neg hvnF] at hnd
          change ctx.need v = ctx.d2 v - 5 at hnd; omega
      refine ctx.P6_W8_tutte4_U_sing hno hU_sing hw0_4 hW0_8 ?_ hall_dL3
      have hEq : (ctx.A c0).filter (fun v => 3 ≤ ctx.score U c0 v) = ctx.A c0 := filter_true_of_mem hall_sc3
      rw [hEq, hA0_4]; omega
    · push Not at hex_F
      -- Every cL ∈ Light.erase c0 has A cL ⊆ A c0 (size 3) => ∑_{A c0} saved >= 9!
      have hsav9 : 9 ≤ ∑ v ∈ ctx.A c0, ctx.saved U v := by
        have h1 : ∑ cL ∈ ctx.Light.erase c0, (ctx.A c0 ∩ ctx.A cL).card ≤ ∑ v ∈ ctx.A c0, ctx.saved U v := by
          calc ∑ cL ∈ ctx.Light.erase c0, (ctx.A c0 ∩ ctx.A cL).card
              = ∑ cL ∈ ctx.Light.erase c0, ∑ v ∈ ctx.A c0, if v ∈ ctx.A cL then 1 else 0 :=
                  sum_congr rfl fun cL _ => by rw [sum_boole, Nat.cast_id]; rfl
            _ = ∑ v ∈ ctx.A c0, ∑ cL ∈ ctx.Light.erase c0, if v ∈ ctx.A cL then 1 else 0 := sum_comm
            _ ≤ _ := sum_le_sum fun v _ => by
                  rw [sum_boole, Nat.cast_id]; dsimp only [saved]
                  exact card_le_card fun cL hcL => mem_filter.mpr ⟨mem_univ cL, (hLout_W7 cL (mem_filter.mp hcL).1).2.2, (mem_filter.mp hcL).2⟩
        have h2 : 9 ≤ ∑ cL ∈ ctx.Light.erase c0, (ctx.A c0 ∩ ctx.A cL).card := by
          calc 9 = ∑ _cL ∈ ctx.Light.erase c0, 3 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hc0L, hL4]
            _ ≤ _ := sum_le_sum fun cL hcL => by
                  have hsub : ctx.A cL ⊆ ctx.A c0 := fun v hv => by
                    by_contra hn0
                    have hvF : v ∈ ctx.F := hF_eq.symm ▸ mem_sdiff.mpr ⟨ctx.hAsub cL hv, hn0⟩
                    have hpos : 1 ≤ (ctx.A cL ∩ ctx.F).card := card_pos.mpr ⟨v, mem_inter.mpr ⟨hv, hvF⟩⟩
                    have := hex_F cL hcL; omega
                  rw [inter_eq_right.mpr hsub]; exact (hLout_W7 cL hcL).2.1.ge
        omega
      have h2pos : 2 ≤ ((ctx.A c0).filter fun v => 1 ≤ ctx.saved U v).card := by
        obtain ⟨cL, hcLe⟩ := card_pos.mp (by rw [card_erase_of_mem hc0L, hL4]; omega : 0 < (ctx.Light.erase c0).card)
        have hsub : ctx.A cL ⊆ (ctx.A c0).filter fun v => 1 ≤ ctx.saved U v := fun v hv => by
          have hv0 : v ∈ ctx.A c0 := by
            by_contra hn0
            have hvF : v ∈ ctx.F := hF_eq.symm ▸ mem_sdiff.mpr ⟨ctx.hAsub cL hv, hn0⟩
            have := hex_F cL hcLe; have : 1 ≤ (ctx.A cL ∩ ctx.F).card := card_pos.mpr ⟨v, mem_inter.mpr ⟨hv, hvF⟩⟩; omega
          exact mem_filter.mpr ⟨hv0, card_pos.mpr ⟨cL, mem_filter.mpr ⟨mem_univ cL, (hLout_W7 cL hcLe).2.2, hv⟩⟩⟩
        have := (hLout_W7 cL hcLe).2.1; exact (by omega : 2 ≤ (ctx.A cL).card).trans (card_le_card hsub)
      exact ctx.P6_kill_of_sum_bon hno hc0U hW0_8 (ctx.saved U)
        (fun v hv => by have := ctx.master_score hc0U hv; omega) (by omega) h2pos

-- ============================================================================
-- Branch 3a: Heavy.card = 4, UL.card = 3 (P.card = 6, K0)
-- ============================================================================
set_option maxHeartbeats 1200000 in
lemma P6_K0_H4_UL3 (ctx : CtxH2) {U : Finset (Fin 7)} (hUsub : U ⊆ ctx.Active)
    (hP6 : ctx.P.card = 6) (hno : ∀ c ∈ U, ¬ ctx.CanLast U c)
    (hall8L : ∀ c ∈ U ∩ ctx.Light, 8 ≤ ctx.W c)
    {c0 : Fin 7} (hc0U : c0 ∈ U) (hc0L : c0 ∈ ctx.Light) (hW0_8 : ctx.W c0 = 8)
    (hH4 : ctx.Heavy.card = 4) (hL3 : ctx.Light.card = 3)
    (hUL3 : (U ∩ ctx.Light).card = 3) : False := by
  have hP4 : 4 ≤ ctx.P.card := by omega
  have hF2 : 2 ≤ ctx.F.card := ctx.hF_ge2 hP4
  have hsum51 : ∑ c : Fin 7, ctx.W c ≤ 51 := ctx.sumW_P5 (by omega)
  have hW0_1 : (ctx.P.filter fun v => ctx.d4 v = 0).card ≤ 1 := by
    have := ctx.two_W0P_add_P_le9; omega
  have hsw_nd : ∑ c : Fin 7, ctx.W c = 38 + ∑ v ∈ ctx.P, ctx.need v := ctx.sumW_eq_need
  obtain ⟨_, _, _, hH4_f⟩ := ctx.heavy_profile_6
  obtain ⟨hHsum, haH2, hHchar⟩ := hH4_f hH4
  have huLH : ctx.Light ∪ ctx.Heavy = univ := by
    ext c; simp only [Light, Heavy, mem_union, mem_filter, mem_univ, true_and, iff_true]; exact ctx.hw_split c
  have hdLH : Disjoint ctx.Light ctx.Heavy := disjoint_left.mpr fun c h1 h2 => by
    have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hsum_all : ∑ c : Fin 7, ctx.W c = ∑ cL ∈ ctx.Light, ctx.W cL + ∑ cH ∈ ctx.Heavy, ctx.w cH + ∑ cH ∈ ctx.Heavy, (ctx.A cH).card := by
    have h1 : ∑ c : Fin 7, ctx.W c = ∑ cL ∈ ctx.Light, ctx.W cL + ∑ cH ∈ ctx.Heavy, ctx.W cH := by
      conv_lhs => rw [← huLH]; exact sum_union hdLH
    have h2 : ∑ cH ∈ ctx.Heavy, ctx.W cH = ∑ cH ∈ ctx.Heavy, ctx.w cH + ∑ cH ∈ ctx.Heavy, (ctx.A cH).card := by
      dsimp only [W]; exact sum_add_distrib
    omega
  have hUL_eqL : U ∩ ctx.Light = ctx.Light :=
    eq_of_subset_of_card_le inter_subset_right (by rw [hUL3, hL3])
  have hallL8 : ∀ cL ∈ ctx.Light, 8 ≤ ctx.W cL := fun cL hcL => hall8L cL (hUL_eqL.symm ▸ hcL)
  have hallLU : ∀ cL ∈ ctx.Light, cL ∈ U := fun cL hcL => (mem_inter.mp (hUL_eqL.symm ▸ hcL)).1
  have hsumL24 : 24 ≤ ∑ cL ∈ ctx.Light, ctx.W cL := by
    calc 24 = ∑ _cL ∈ ctx.Light, 8 := by simp [hL3]
      _ ≤ _ := sum_le_sum hallL8
  have hA0_4 : 4 ≤ (ctx.A c0).card := by have := (mem_filter.mp hc0L).2; dsimp only [W] at hW0_8; omega
  have haH_le3 : ∑ cH ∈ ctx.Heavy, ctx.a cH ≤ 3 := by omega
  have hHA_le1 : ∑ cH ∈ ctx.Heavy, (ctx.A cH).card ≤ 1 := by omega
  -- If aH = 2, cannot have HA = 0 (no_two_empty_w6_of_A3)!
  have hHA_pos_of_a2 : ∑ cH ∈ ctx.Heavy, ctx.a cH = 2 → 1 ≤ ∑ cH ∈ ctx.Heavy, (ctx.A cH).card := fun ha2 => by
    by_contra h0
    have h2w6 := ctx.heavy4_two_w6_of_a2 hH4 ha2
    have hEq : (ctx.Heavy.filter fun c => ctx.w c = 6 ∧ ctx.A c = ∅) = ctx.Heavy.filter fun c => ctx.w c = 6 := by
      ext c; simp only [mem_filter]; refine and_congr_right fun hcH => and_iff_left_of_imp fun _ => ?_
      rw [← card_eq_zero]; have := single_le_sum (f := fun x => (ctx.A x).card) (fun _ _ => Nat.zero_le _) hcH; omega
    exact ctx.no_two_empty_w6_of_A3 hP4 (c0 := c0) (by omega) (by omega) (by rw [hEq]; exact h2w6)
  -- In ALL cases (aH=2 with HA=1, or aH=3 with HA=0): sumW = 51 (sum need = 13) AND ∃ empty w=6 color cH0!
  have hsum_need13 : ∑ v ∈ ctx.P, ctx.need v = 13 := by
    by_cases ha2 : ∑ cH ∈ ctx.Heavy, ctx.a cH = 2
    · have := hHA_pos_of_a2 ha2; omega
    · omega
  have hex_ew6 : ∃ cH0 ∈ ctx.Heavy, ctx.w cH0 = 6 ∧ ctx.A cH0 = ∅ := by
    by_cases ha2 : ∑ cH ∈ ctx.Heavy, ctx.a cH = 2
    · have h2w6 := ctx.heavy4_two_w6_of_a2 hH4 ha2
      have h1ne : ((ctx.Heavy.filter fun c => ctx.w c = 6).filter fun c => (ctx.A c).Nonempty).card ≤ 1 := by
        have hle : ((ctx.Heavy.filter fun c => ctx.w c = 6).filter fun c => (ctx.A c).Nonempty).card ≤
            ∑ cH ∈ ctx.Heavy, (ctx.A cH).card := by
          calc _ = ∑ _c ∈ ((ctx.Heavy.filter fun c => ctx.w c = 6).filter fun c => (ctx.A c).Nonempty), 1 := by simp
            _ ≤ ∑ c ∈ ((ctx.Heavy.filter fun c => ctx.w c = 6).filter fun c => (ctx.A c).Nonempty), (ctx.A c).card :=
                sum_le_sum fun c hc => card_pos.mpr (mem_filter.mp hc).2
            _ ≤ _ := sum_le_sum_of_subset ((filter_subset _ _).trans (filter_subset _ _))
        omega
      have hpos : 1 ≤ ((ctx.Heavy.filter fun c => ctx.w c = 6) \
          ((ctx.Heavy.filter fun c => ctx.w c = 6).filter fun c => (ctx.A c).Nonempty)).card := by
        rw [card_sdiff_of_subset (filter_subset _ _)]; omega
      obtain ⟨cH0, hcH0⟩ := card_pos.mp hpos
      have hm1 := (mem_sdiff.mp hcH0).1; have hm2 := (mem_sdiff.mp hcH0).2
      refine ⟨cH0, (mem_filter.mp hm1).1, (mem_filter.mp hm1).2, ?_⟩
      by_contra hne; exact hm2 (mem_filter.mpr ⟨hm1, nonempty_iff_ne_empty.mpr hne⟩)
    · have ha3 : ∑ cH ∈ ctx.Heavy, ctx.a cH = 3 := by omega
      have hHA0 : ∑ cH ∈ ctx.Heavy, (ctx.A cH).card = 0 := by omega
      obtain ⟨cH0, hcH0⟩ := card_pos.mp (ctx.heavy4_one_w6_of_a3 hH4 ha3)
      refine ⟨cH0, (mem_filter.mp hcH0).1, (mem_filter.mp hcH0).2, ?_⟩
      rw [← card_eq_zero]; have := single_le_sum (f := fun x => (ctx.A x).card) (fun _ _ => Nat.zero_le _) (mem_filter.mp hcH0).1; omega
  obtain ⟨cH0, hcH0H, hwH0, hAH0⟩ := hex_ew6
  -- For EVERY v ∈ P with d4 v = 1: need v + [v ∈ F] <= 2!
  have hd41_ub : ∀ v ∈ ctx.P, ctx.d4 v = 1 → ctx.need v + (if v ∈ ctx.F then 1 else 0) ≤ 2 := fun v hvP hd41 => by
    by_cases hexL : ∃ cL ∈ ctx.Light, v ∈ ctx.A cL
    · obtain ⟨cL, hcLL, hvAL⟩ := hexL
      have hhit := ctx.P6_empty_w6_hit hwH0 hAH0 (hallL8 cL hcLL) hvAL hd41
      split_ifs at hhit ⊢ <;> omega
    · push Not at hexL
      have hnd_le : ctx.need v ≤ ∑ cH ∈ ctx.Heavy, (ctx.A cH).card := by
        rw [← ctx.hAdeg v hvP]
        have hsub : univ.filter (fun c => v ∈ ctx.A c) ⊆ ctx.Heavy.filter fun c => v ∈ ctx.A c := fun c hc => by
          rcases ctx.hw_split c with h4 | h6
          · exact absurd (mem_filter.mp hc).2 (hexL c (mem_filter.mpr ⟨mem_univ c, h4⟩))
          · exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ c, h6⟩, (mem_filter.mp hc).2⟩
        calc (univ.filter fun c => v ∈ ctx.A c).card
            ≤ (ctx.Heavy.filter fun c => v ∈ ctx.A c).card := card_le_card hsub
          _ = ∑ _c ∈ ctx.Heavy.filter (fun c => v ∈ ctx.A c), 1 := by simp
          _ ≤ ∑ c ∈ ctx.Heavy.filter (fun c => v ∈ ctx.A c), (ctx.A c).card :=
              sum_le_sum fun c hc => card_pos.mpr ⟨v, (mem_filter.mp hc).2⟩
          _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)
      split_ifs <;> omega
  -- If W0_P = 0: ∑_P need <= 12 - |F| <= 10 < 13!
  by_cases hW0_ne : (ctx.P.filter fun v => ctx.d4 v = 0).Nonempty
  swap
  · have hsum_le : ∑ v ∈ ctx.P, ctx.need v ≤ 12 - ctx.F.card := by
      have h1 := sum_le_sum fun v hv => hd41_ub v hv (by
        have hq3 := ctx.P_q_le3 hv
        by_contra hne1; exact hW0_ne ⟨v, mem_filter.mpr ⟨hv, by omega⟩⟩)
      rw [sum_add_distrib] at h1
      have hFsum : ∑ v ∈ ctx.P, (if v ∈ ctx.F then (1 : ℕ) else 0) = ctx.F.card := by
        rw [sum_boole, Nat.cast_id]; congr 1; ext v; simp only [mem_filter]; exact and_iff_right_iff_imp.mpr fun h => ctx.hFsub h
      rw [hFsum] at h1; simp [hP6] at h1; omega
    omega
  obtain ⟨v0, hv0m⟩ := hW0_ne
  have hv0P := (mem_filter.mp hv0m).1; have hv0_d40 := (mem_filter.mp hv0m).2
  have hother_d41 : ∀ v ∈ ctx.P.erase v0, ctx.d4 v = 1 := fun v hv => by
    have hvP := mem_of_mem_erase hv; have hne := (mem_erase.mp hv).1; have hq3 := ctx.P_q_le3 hvP
    by_contra hne1
    have hsub : ({v0, v} : Finset (Fin 13)) ⊆ ctx.P.filter fun x => ctx.d4 x = 0 := by
      intro x hx; rcases mem_insert.mp hx with rfl | hx'
      · exact hv0m
      · rw [mem_singleton.mp hx']; exact mem_filter.mpr ⟨hvP, by omega⟩
    have hc := card_le_card hsub; rw [card_pair hne.symm] at hc; omega
  have hrest_ub : ∑ v ∈ ctx.P.erase v0, ctx.need v + (ctx.F.erase v0).card ≤ 10 := by
    have h1 := sum_le_sum fun v hv => hd41_ub v (mem_of_mem_erase hv) (hother_d41 v hv)
    rw [sum_add_distrib] at h1
    have hFsum : ∑ v ∈ ctx.P.erase v0, (if v ∈ ctx.F then (1 : ℕ) else 0) = (ctx.F.erase v0).card := by
      rw [sum_boole, Nat.cast_id]; congr 1; ext v; simp only [mem_filter, mem_erase]
      exact ⟨fun ⟨⟨hne, _⟩, hf⟩ => ⟨hne, hf⟩, fun ⟨hne, hf⟩ => ⟨⟨hne, ctx.hFsub hf⟩, hf⟩⟩
    have hcer : (ctx.P.erase v0).card = 5 := by rw [card_erase_of_mem hv0P, hP6]
    rw [hFsum] at h1; simp [hcer] at h1; omega
  have hv0_nd_ub : ctx.need v0 ≤ 3 + ∑ cH ∈ ctx.Heavy, (ctx.A cH).card := by
    rw [← ctx.hAdeg v0 hv0P]
    have hsub : univ.filter (fun c => v0 ∈ ctx.A c) ⊆ ctx.Light ∪ (ctx.Heavy.filter fun c => v0 ∈ ctx.A c) := fun c hc => by
      rcases ctx.hw_split c with h4 | h6
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ c, h4⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ c, h6⟩, (mem_filter.mp hc).2⟩)
    have h1 := (card_le_card hsub).trans (card_union_le _ _)
    have h2 : (ctx.Heavy.filter fun c => v0 ∈ ctx.A c).card ≤ ∑ cH ∈ ctx.Heavy, (ctx.A cH).card := by
      calc _ = ∑ _c ∈ ctx.Heavy.filter (fun c => v0 ∈ ctx.A c), 1 := by simp
        _ ≤ ∑ c ∈ ctx.Heavy.filter (fun c => v0 ∈ ctx.A c), (ctx.A c).card := sum_le_sum fun c hc => card_pos.mpr ⟨v0, (mem_filter.mp hc).2⟩
        _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)
    omega
  have hsp_nd := add_sum_erase ctx.P ctx.need hv0P
  have hFer_ge1 : 1 ≤ (ctx.F.erase v0).card := by
    by_cases hv0F : v0 ∈ ctx.F
    · rw [card_erase_of_mem hv0F]; omega
    · rw [erase_eq_of_notMem hv0F]; omega
  -- So HA = 1, need v0 = 4, (F.erase v0).card = 1 (hence v0 ∈ F, |F| = 2), sumL = 24, aH = 2!
  have hHA1 : ∑ cH ∈ ctx.Heavy, (ctx.A cH).card = 1 := by omega
  have hv0_nd4 : ctx.need v0 = 4 := by omega
  have hv0F : v0 ∈ ctx.F := by
    by_contra hnF; rw [erase_eq_of_notMem hnF] at hrest_ub; omega
  have hsumL_24eq : ∑ cL ∈ ctx.Light, ctx.W cL = 24 := by omega
  have hallL8eq : ∀ cL ∈ ctx.Light, ctx.W cL = 8 := fun cL hcL => by
    by_contra hne
    have hsp := add_sum_erase ctx.Light ctx.W hcL
    have hrest : 16 ≤ ∑ x ∈ ctx.Light.erase cL, ctx.W x := by
      calc 16 = ∑ _x ∈ ctx.Light.erase cL, 8 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hcL, hL3]
        _ ≤ _ := sum_le_sum fun x hx => hallL8 x (mem_of_mem_erase hx)
    have := hallL8 cL hcL; omega
  -- Find the unique heavy color cH1 with |A cH1| = 1, and show v0 ∈ A cH1 and ∀ cL ∈ Light, v0 ∈ A cL!
  obtain ⟨cH1, hcH1H, hAH1_pos⟩ : ∃ cH1 ∈ ctx.Heavy, 1 ≤ (ctx.A cH1).card := by
    by_contra h0; push Not at h0
    have hzero : ∑ cH ∈ ctx.Heavy, (ctx.A cH).card = 0 := sum_eq_zero fun c hc => by have := h0 c hc; omega
    omega
  have hAH1_1 : (ctx.A cH1).card = 1 := by
    have := single_le_sum (s := ctx.Heavy) (f := fun x => (ctx.A x).card) (fun _ _ => Nat.zero_le _) hcH1H; omega
  have hotherH0 : ∀ cH ∈ ctx.Heavy, cH ≠ cH1 → ctx.A cH = ∅ := fun cH hcH hne => by
    rw [← card_eq_zero]
    have hsp := add_sum_erase ctx.Heavy (fun x => (ctx.A x).card) hcH1H
    have := single_le_sum (s := ctx.Heavy.erase cH1) (f := fun x => (ctx.A x).card) (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨hne, hcH⟩)
    omega
  have hv0_in_all : (∀ cL ∈ ctx.Light, v0 ∈ ctx.A cL) ∧ v0 ∈ ctx.A cH1 := by
    have hsub : univ.filter (fun c => v0 ∈ ctx.A c) ⊆ insert cH1 ctx.Light := fun c hc => by
      rcases ctx.hw_split c with h4 | h6
      · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ c, h4⟩)
      · by_cases hEq : c = cH1
        · exact mem_insert.mpr (Or.inl hEq)
        · exfalso; have hmA := (mem_filter.mp hc).2; rw [hotherH0 c (mem_filter.mpr ⟨mem_univ c, h6⟩) hEq] at hmA; exact notMem_empty v0 hmA
    have hcH1_nL : cH1 ∉ ctx.Light := fun h => disjoint_left.mp hdLH h hcH1H
    have hEq : univ.filter (fun c => v0 ∈ ctx.A c) = insert cH1 ctx.Light :=
      eq_of_subset_of_card_le hsub (by rw [ctx.hAdeg v0 hv0P, hv0_nd4, card_insert_of_notMem hcH1_nL, hL3])
    exact ⟨fun cL hcL => (mem_filter.mp (show cL ∈ univ.filter (fun c => v0 ∈ ctx.A c) by rw [hEq]; exact mem_insert_of_mem hcL)).2,
      (mem_filter.mp (show cH1 ∈ univ.filter (fun c => v0 ∈ ctx.A c) by rw [hEq]; exact mem_insert_self cH1 ctx.Light)).2⟩
  -- Now check cH1 ∈ U vs cH1 ∉ U!
  by_cases hcH1U : cH1 ∈ U
  · -- cH1 ∈ U has |A cH1| = 1, A cH1 = {v0}, v0 ∈ F, w cH1 ∈ {6, 7}!
    -- Wait: aH = 2, so w cH1 = 6 (else two w=6 colors are empty => no_two_empty_w6_of_A3!).
    have hwH1_6 : ctx.w cH1 = 6 := by
      by_contra hne6
      have ha2 : ∑ cH ∈ ctx.Heavy, ctx.a cH = 2 := by omega
      have h2w6 := ctx.heavy4_two_w6_of_a2 hH4 ha2
      have hsub : ctx.Heavy.filter (fun c => ctx.w c = 6) ⊆ ctx.Heavy.filter fun c => ctx.w c = 6 ∧ ctx.A c = ∅ := fun c hc =>
        mem_filter.mpr ⟨(mem_filter.mp hc).1, (mem_filter.mp hc).2,
          hotherH0 c (mem_filter.mp hc).1 (fun h => hne6 (h ▸ (mem_filter.mp hc).2))⟩
      exact ctx.no_two_empty_w6_of_A3 hP4 (c0 := c0) (by omega) (by omega) (h2w6.trans (card_le_card hsub))
    have hsc1 : 1 ≤ ctx.score U cH1 v0 := by
      have hms := ctx.master_score hcH1U hv0_in_all.2; rw [if_pos hv0F, hwH1_6] at hms; omega
    refine hno cH1 hcH1U (Or.inl fun b => ?_)
    by_cases hb0 : b = 0
    · subst hb0
      have hsing : ctx.A cH1 = {v0} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hv0_in_all.2) (by rw [card_singleton, hAH1_1])).symm
      rw [hsing]; exact Nat.le_zero.mpr (card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun v hv => by have hEq := mem_singleton.mp (mem_filter.mp hv).1; subst hEq; have := (mem_filter.mp hv).2; omega))
    · exact (card_le_card (filter_subset _ _)).trans (by omega)
  · -- cH1 ∉ U => saved U v0 >= 1! And pick f2 ∈ F.erase v0: need f2 >= 1 and f2 ∉ A cH1 => ∃ cL ∈ Light, f2 ∈ A cL!
    obtain ⟨f2, hf2m⟩ := card_pos.mp hFer_ge1
    have hf2_ne : f2 ≠ v0 := (mem_erase.mp hf2m).1
    have hf2F : f2 ∈ ctx.F := mem_of_mem_erase hf2m
    have hf2_d41 := hother_d41 f2 (mem_erase.mpr ⟨hf2_ne, ctx.hFsub hf2F⟩)
    have hf2_nd1 : 1 ≤ ctx.need f2 := by
      have hpar := (ctx.P6_need_parity (ctx.hFsub hf2F) hf2_d41).2 hf2F; omega
    have hAH1_sing : ctx.A cH1 = {v0} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hv0_in_all.2) (by rw [card_singleton, hAH1_1])).symm
    obtain ⟨cL, hcLm⟩ := card_pos.mp (by rw [ctx.hAdeg f2 (ctx.hFsub hf2F)]; omega : 0 < (univ.filter fun c : Fin 7 => f2 ∈ ctx.A c).card)
    have hf2AL : f2 ∈ ctx.A cL := (mem_filter.mp hcLm).2
    have hcLL : cL ∈ ctx.Light := by
      rcases ctx.hw_split cL with h4 | h6
      · exact mem_filter.mpr ⟨mem_univ cL, h4⟩
      · exfalso
        by_cases hEq : cL = cH1
        · subst hEq; rw [hAH1_sing, mem_singleton] at hf2AL; exact hf2_ne hf2AL
        · rw [hotherH0 cL (mem_filter.mpr ⟨mem_univ cL, h6⟩) hEq] at hf2AL; exact notMem_empty f2 hf2AL
    have hcLU := hallLU cL hcLL
    have hWL8 := hallL8eq cL hcLL
    have hv0AL := hv0_in_all.1 cL hcLL
    have hsav0 : 1 ≤ ctx.saved U v0 := card_pos.mpr ⟨cH1, mem_filter.mpr ⟨mem_univ cH1, hcH1U, hv0_in_all.2⟩⟩
    have hsc_v0 : (ctx.A cL).card ≤ ctx.score U cL v0 := by
      have hms := ctx.master_score hcLU hv0AL; rw [if_pos hv0F] at hms; dsimp only [W] at hWL8; omega
    have hsc_f2 : (ctx.A cL).card - 1 ≤ ctx.score U cL f2 := by
      have hms := ctx.master_score hcLU hf2AL; rw [if_pos hf2F] at hms; dsimp only [W] at hWL8; omega
    exact ctx.P6_W8_no_2good hno hcLU hWL8 hv0AL hf2AL hf2_ne.symm hsc_v0 hsc_f2

-- ============================================================================
-- Branch 3b: Heavy.card = 4, UL.card <= 2, w c0 = 3 (|A c0| = 5)
-- ============================================================================
set_option maxHeartbeats 1200000 in
lemma P6_K0_H4_wc0_eq3 (ctx : CtxH2) {U : Finset (Fin 7)} (hUsub : U ⊆ ctx.Active)
    (hP6 : ctx.P.card = 6) (hno : ∀ c ∈ U, ¬ ctx.CanLast U c)
    (hall8L : ∀ c ∈ U ∩ ctx.Light, 8 ≤ ctx.W c)
    {c0 : Fin 7} (hc0U : c0 ∈ U) (hc0L : c0 ∈ ctx.Light) (hW0_8 : ctx.W c0 = 8)
    (hK0 : ∀ c ∈ ctx.Light, c ∉ U → 7 ≤ ctx.W c)
    (hH4 : ctx.Heavy.card = 4) (hL3 : ctx.Light.card = 3)
    (hUL_le2 : (U ∩ ctx.Light).card ≤ 2) (hw0_3 : ctx.w c0 = 3) : False := by
  have hP4 : 4 ≤ ctx.P.card := by omega
  have hF2 : 2 ≤ ctx.F.card := ctx.hF_ge2 hP4
  have hsum51 : ∑ c : Fin 7, ctx.W c ≤ 51 := ctx.sumW_P5 (by omega)
  have hA0_5 : (ctx.A c0).card = 5 := by dsimp only [W] at hW0_8; omega
  have hsw_nd : ∑ c : Fin 7, ctx.W c = 38 + ∑ v ∈ ctx.P, ctx.need v := ctx.sumW_eq_need
  obtain ⟨_, _, _, hH4_f⟩ := ctx.heavy_profile_6
  obtain ⟨hHsum, haH2, hHchar⟩ := hH4_f hH4
  have huLH : ctx.Light ∪ ctx.Heavy = univ := by
    ext c; simp only [Light, Heavy, mem_union, mem_filter, mem_univ, true_and, iff_true]; exact ctx.hw_split c
  have hdLH : Disjoint ctx.Light ctx.Heavy := disjoint_left.mpr fun c h1 h2 => by
    have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hsum_all : ∑ c : Fin 7, ctx.W c = ∑ cL ∈ ctx.Light, ctx.W cL + ∑ cH ∈ ctx.Heavy, ctx.w cH + ∑ cH ∈ ctx.Heavy, (ctx.A cH).card := by
    have h1 : ∑ c : Fin 7, ctx.W c = ∑ cL ∈ ctx.Light, ctx.W cL + ∑ cH ∈ ctx.Heavy, ctx.W cH := by
      conv_lhs => rw [← huLH]; exact sum_union hdLH
    have h2 : ∑ cH ∈ ctx.Heavy, ctx.W cH = ∑ cH ∈ ctx.Heavy, ctx.w cH + ∑ cH ∈ ctx.Heavy, (ctx.A cH).card := by
      dsimp only [W]; exact sum_add_distrib
    omega
  -- Since w c0 = 3, a c0 = 0 => ∑_L a <= 2 => aH >= 3 (Hsum >= 27)!
  have ha0_0 : ctx.a c0 = 0 := by have := ctx.hw_ab c0; omega
  have haH_ge3 : 3 ≤ ∑ cH ∈ ctx.Heavy, ctx.a cH := by
    have hsp : ∑ c : Fin 7, ctx.a c = ∑ cL ∈ ctx.Light, ctx.a cL + ∑ cH ∈ ctx.Heavy, ctx.a cH := by
      conv_lhs => rw [← huLH]; exact sum_union hdLH
    have hL_le2 : ∑ cL ∈ ctx.Light, ctx.a cL ≤ 2 := by
      rw [← add_sum_erase ctx.Light ctx.a hc0L, ha0_0, zero_add]
      calc _ ≤ ∑ _x ∈ ctx.Light.erase c0, 1 := sum_le_sum fun x hx => by
            have := (mem_filter.mp (mem_of_mem_erase hx)).2; have := ctx.hw_ab x; omega
        _ = 2 := by rw [sum_const, smul_eq_mul, mul_one, card_erase_of_mem hc0L, hL3]
    have := ctx.hsum_a; omega
  -- P \ A c0 has size 1!
  have hPmA_1 : (ctx.P \ ctx.A c0).card = 1 := by rw [card_sdiff_of_subset (ctx.hAsub c0), hP6, hA0_5]
  obtain ⟨p0, hp0_eq⟩ := card_eq_one.mp hPmA_1
  have hAF_ge1 : 1 ≤ (ctx.A c0 ∩ ctx.F).card := by
    have hu := card_union_add_card_inter (ctx.A c0) ctx.F
    have hle := card_le_card (union_subset (ctx.hAsub c0) ctx.hFsub); omega
  let UL := U ∩ ctx.Light
  have hUL_sub : UL ⊆ ctx.Light := inter_subset_right
  have hc0UL : c0 ∈ UL := mem_inter.mpr ⟨hc0U, hc0L⟩
  have hUL_pos : 1 ≤ UL.card := card_pos.mpr ⟨c0, hc0UL⟩
  -- Split on UL.card = 1 vs UL.card = 2!
  by_cases hUL1 : UL.card = 1
  · -- UL = {c0}, Light \ UL = {c1, c2} (both ∉ U, W >= 7, |A| >= 3)!
    have hUL_eq : UL = {c0} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hc0UL) (by rw [card_singleton, hUL1])).symm
    have hL_er2 : (ctx.Light.erase c0).card = 2 := by rw [card_erase_of_mem hc0L, hL3]
    obtain ⟨c1, c2, hne12, hLer_eq⟩ := card_eq_two.mp hL_er2
    have hc1m : c1 ∈ ctx.Light.erase c0 := hLer_eq.symm ▸ mem_insert_self c1 {c2}
    have hc2m : c2 ∈ ctx.Light.erase c0 := hLer_eq.symm ▸ mem_insert_of_mem (mem_singleton_self c2)
    have hne10 : c1 ≠ c0 := (mem_erase.mp hc1m).1; have hc1L : c1 ∈ ctx.Light := mem_of_mem_erase hc1m
    have hne20 : c2 ≠ c0 := (mem_erase.mp hc2m).1; have hc2L : c2 ∈ ctx.Light := mem_of_mem_erase hc2m
    have hc1nU : c1 ∉ U := fun hU => hne10 (mem_singleton.mp (hUL_eq ▸ mem_inter.mpr ⟨hU, hc1L⟩))
    have hc2nU : c2 ∉ U := fun hU => hne20 (mem_singleton.mp (hUL_eq ▸ mem_inter.mpr ⟨hU, hc2L⟩))
    have hW1_7 := hK0 c1 hc1L hc1nU; have hW2_7 := hK0 c2 hc2L hc2nU
    have hA1_3 : 3 ≤ (ctx.A c1).card := by have := (mem_filter.mp hc1L).2; dsimp only [W] at hW1_7; omega
    have hA2_3 : 3 ≤ (ctx.A c2).card := by have := (mem_filter.mp hc2L).2; dsimp only [W] at hW2_7; omega
    have hI1 : 2 ≤ (ctx.A c0 ∩ ctx.A c1).card := by
      have hu := card_union_add_card_inter (ctx.A c0) (ctx.A c1)
      have hle := card_le_card (union_subset (ctx.hAsub c0) (ctx.hAsub c1)); omega
    have hI2 : 2 ≤ (ctx.A c0 ∩ ctx.A c2).card := by
      have hu := card_union_add_card_inter (ctx.A c0) (ctx.A c2)
      have hle := card_le_card (union_subset (ctx.hAsub c0) (ctx.hAsub c2)); omega
    -- Every v ∈ A c0 ∩ A c1 has saved >= 1 (score >= 4); same for A c0 ∩ A c2; every f ∈ A c0 ∩ F has score >= 4!
    let bon : Fin 13 → ℕ := fun v => (if v ∈ ctx.F then 1 else 0) +
      (if v ∈ ctx.A c1 then 1 else 0) + (if v ∈ ctx.A c2 then 1 else 0) + ctx.Hbonus v c0
    have hbon_sc : ∀ v ∈ ctx.A c0, (ctx.A c0).card - 2 + bon v ≤ ctx.score U c0 v := fun v hv => by
      have hms := ctx.master_score hc0U hv
      have hsav : (if v ∈ ctx.A c1 then 1 else 0) + (if v ∈ ctx.A c2 then 1 else 0) ≤ ctx.saved U v := by
        dsimp only [saved]
        have hsub : ({c1, c2} : Finset (Fin 7)).filter (fun c => v ∈ ctx.A c) ⊆ univ.filter fun c => c ∉ U ∧ v ∈ ctx.A c := fun c hc => by
          rcases mem_insert.mp (mem_filter.mp hc).1 with rfl | h'
          · exact mem_filter.mpr ⟨mem_univ _, hc1nU, (mem_filter.mp hc).2⟩
          · rcases mem_singleton.mp h' with rfl; exact mem_filter.mpr ⟨mem_univ _, hc2nU, (mem_filter.mp hc).2⟩
        have hc := card_le_card hsub
        rw [filter_insert, filter_singleton] at hc
        split_ifs at hc ⊢ <;> simp_all [hne12] <;> omega
      dsimp only [bon]; omega
    have h2pos : 2 ≤ ((ctx.A c0).filter fun v => 1 ≤ bon v).card := by
      refine hI1.trans (card_le_card fun v hv => mem_filter.mpr ⟨(mem_inter.mp hv).1, ?_⟩)
      dsimp only [bon]; rw [if_pos (mem_inter.mp hv).2]; omega
    have hsum_bon : ∑ v ∈ ctx.A c0, bon v = (ctx.A c0 ∩ ctx.F).card + (ctx.A c0 ∩ ctx.A c1).card +
        (ctx.A c0 ∩ ctx.A c2).card + ∑ v ∈ ctx.A c0, ctx.Hbonus v c0 := by
      dsimp only [bon]; rw [sum_add_distrib, sum_add_distrib, sum_add_distrib,
        sum_boole, sum_boole, sum_boole, Nat.cast_id, Nat.cast_id, Nat.cast_id]
      rfl
    -- If ∑ bon >= 6, P6_kill_of_sum_bon kills c0 immediately!
    by_cases hge6 : 6 ≤ ∑ v ∈ ctx.A c0, bon v
    · exact ctx.P6_kill_of_sum_bon hno hc0U hW0_8 bon hbon_sc (by omega) h2pos
    -- So ∑ bon = 5, |A c0 ∩ F| = 1, |A c0 ∩ A c1| = 2, |A c0 ∩ A c2| = 2, ∑_{A c0} Hbonus = 0!
    have hAF_1 : (ctx.A c0 ∩ ctx.F).card = 1 := by omega
    have hI1_2 : (ctx.A c0 ∩ ctx.A c1).card = 2 := by omega
    have hI2_2 : (ctx.A c0 ∩ ctx.A c2).card = 2 := by omega
    have hHb0 : ∀ v ∈ ctx.A c0, ctx.Hbonus v c0 = 0 := fun v hv => by
      have hsum0 : ∑ x ∈ ctx.A c0, ctx.Hbonus x c0 = 0 := by omega
      have := single_le_sum (s := ctx.A c0) (f := fun x => ctx.Hbonus x c0) (fun _ _ => Nat.zero_le _) hv; omega
    -- Also |A c1| = 3, |A c2| = 3 (hence w c1 = 4, w c2 = 4!), |F| = 2, AND p0 ∈ A c1 ∩ A c2!
    have hA1_3eq : (ctx.A c1).card = 3 := by
      have hu := card_union_add_card_inter (ctx.A c0) (ctx.A c1)
      have hle := card_le_card (union_subset (ctx.hAsub c0) (ctx.hAsub c1)); omega
    have hA2_3eq : (ctx.A c2).card = 3 := by
      have hu := card_union_add_card_inter (ctx.A c0) (ctx.A c2)
      have hle := card_le_card (union_subset (ctx.hAsub c0) (ctx.hAsub c2)); omega
    have hw1_4 : ctx.w c1 = 4 := by have := (mem_filter.mp hc1L).2; dsimp only [W] at hW1_7; omega
    have hw2_4 : ctx.w c2 = 4 := by have := (mem_filter.mp hc2L).2; dsimp only [W] at hW2_7; omega
    have hF_2eq : ctx.F.card = 2 := by
      have hu := card_union_add_card_inter (ctx.A c0) ctx.F
      have hle := card_le_card (union_subset (ctx.hAsub c0) ctx.hFsub); omega
    have hp0_in1 : p0 ∈ ctx.A c1 := by
      have hsub : ctx.A c1 \ ctx.A c0 ⊆ {p0} := fun v hv => hp0_eq ▸ mem_sdiff.mpr ⟨ctx.hAsub c1 (mem_sdiff.mp hv).1, (mem_sdiff.mp hv).2⟩
      have hpos : 1 ≤ (ctx.A c1 \ ctx.A c0).card := by
        have := card_sdiff_add_card_inter (ctx.A c1) (ctx.A c0); rw [inter_comm] at this; omega
      obtain ⟨x, hx⟩ := card_pos.mp hpos
      have hEq := mem_singleton.mp (hsub hx); exact hEq ▸ (mem_sdiff.mp hx).1
    have hp0_in2 : p0 ∈ ctx.A c2 := by
      have hsub : ctx.A c2 \ ctx.A c0 ⊆ {p0} := fun v hv => hp0_eq ▸ mem_sdiff.mpr ⟨ctx.hAsub c2 (mem_sdiff.mp hv).1, (mem_sdiff.mp hv).2⟩
      have hpos : 1 ≤ (ctx.A c2 \ ctx.A c0).card := by
        have := card_sdiff_add_card_inter (ctx.A c2) (ctx.A c0); rw [inter_comm] at this; omega
      obtain ⟨x, hx⟩ := card_pos.mp hpos
      have hEq := mem_singleton.mp (hsub hx); exact hEq ▸ (mem_sdiff.mp hx).1
    -- By P6_F2_every_4blk_hits_P: (S c1 ∩ P).card = 1!
    -- Wait: ∀ v ∈ A c0, Hbonus v c0 = 0 => v ∉ S c1! AND p0 ∈ A c1 => p0 ∉ S c1!
    -- So S c1 ∩ P = ∅, contradicting (S c1 ∩ P).card = 1!
    have hS1_1 := (ctx.P6_F2_every_4blk_hits_P hP6 hF_2eq).2 c1 hw1_4
    obtain ⟨x, hxm⟩ := card_pos.mp (by omega : 0 < (ctx.S c1 ∩ ctx.P).card)
    have hxS1 := (mem_inter.mp hxm).1; have hxP := (mem_inter.mp hxm).2
    by_cases hx0 : x ∈ ctx.A c0
    · have := ctx.P6_Hbonus_of_SL hne10 hc1L hxS1; have := hHb0 x hx0; omega
    · have hEq : x = p0 := mem_singleton.mp (hp0_eq ▸ mem_sdiff.mpr ⟨hxP, hx0⟩)
      exact (ctx.hAval c1 p0 hp0_in1).1 (hEq ▸ hxS1)
  · -- UL.card = 2! Let UL = {c0, c1}, Light \ UL = {c2} (c2 ∉ U, W c2 >= 7)!
    have hUL2 : UL.card = 2 := by change UL.card ≤ 2 at hUL_le2; omega
    have hL_diff1 : (ctx.Light \ UL).card = 1 := by rw [card_sdiff_of_subset hUL_sub, hL3, hUL2]
    obtain ⟨c2, hc2_eq⟩ := card_eq_one.mp hL_diff1
    have hc2m : c2 ∈ ctx.Light \ UL := hc2_eq.symm ▸ mem_singleton_self c2
    have hc2L : c2 ∈ ctx.Light := (mem_sdiff.mp hc2m).1
    have hc2nU : c2 ∉ U := fun hU => (mem_sdiff.mp hc2m).2 (mem_inter.mpr ⟨hU, hc2L⟩)
    have hne20 : c2 ≠ c0 := fun h => hc2nU (h ▸ hc0U)
    have hUL_er1 : (UL.erase c0).card = 1 := by rw [card_erase_of_mem hc0UL, hUL2]
    obtain ⟨c1, hc1_eq⟩ := card_eq_one.mp hUL_er1
    have hc1m : c1 ∈ UL.erase c0 := hc1_eq.symm ▸ mem_singleton_self c1
    have hne10 : c1 ≠ c0 := (mem_erase.mp hc1m).1
    have hc1U : c1 ∈ U := (mem_inter.mp (mem_of_mem_erase hc1m)).1
    have hc1L : c1 ∈ ctx.Light := (mem_inter.mp (mem_of_mem_erase hc1m)).2
    have hne21 : c2 ≠ c1 := fun h => hc2nU (h ▸ hc1U)
    have hL_eq : ctx.Light = {c0, c1, c2} := by
      have hsub : ({c0, c1, c2} : Finset (Fin 7)) ⊆ ctx.Light := by
        intro c hc; rcases mem_insert.mp hc with rfl | h'; exact hc0L
        rcases mem_insert.mp h' with rfl | h''; exact hc1L; rw [mem_singleton.mp h'']; exact hc2L
      refine (eq_of_subset_of_card_le hsub ?_).symm
      rw [card_insert_of_notMem (by simp [hne10.symm, hne20.symm]), card_pair hne21.symm, hL3]
    have hW1_8 : 8 ≤ ctx.W c1 := hall8L c1 (mem_of_mem_erase hc1m)
    have hW2_7 : 7 ≤ ctx.W c2 := hK0 c2 hc2L hc2nU
    have hsumL_23 : 23 ≤ ∑ cL ∈ ctx.Light, ctx.W cL := by
      rw [hL_eq, sum_insert (by simp [hne10.symm, hne20.symm]), sum_pair hne21.symm]; omega
    -- Since aH >= 3 (Hsum >= 27) and sumL >= 23, sumW >= 50 => 12 <= ∑_P need => 3 <= need s!
    have hnds3 : 3 ≤ ctx.need ctx.s := ctx.P6_need_s_ge3 hP6 (by omega)
    have hHA_le1 : ∑ cH ∈ ctx.Heavy, (ctx.A cH).card ≤ 1 := by omega
    have hA2_3 : 3 ≤ (ctx.A c2).card := by have := (mem_filter.mp hc2L).2; dsimp only [W] at hW2_7; omega
    have hI02 : 2 ≤ (ctx.A c0 ∩ ctx.A c2).card := by
      have hu := card_union_add_card_inter (ctx.A c0) (ctx.A c2)
      have hle := card_le_card (union_subset (ctx.hAsub c0) (ctx.hAsub c2)); omega
    -- s CANNOT be in A c0 ∩ A c2 (else score U c0 s >= 5 and |A c0 ∩ A c2| >= 2 gives v2 != s with score >= 4)!
    have hsn02 : ¬ (ctx.s ∈ ctx.A c0 ∧ ctx.s ∈ ctx.A c2) := fun ⟨hs0, hs2⟩ => by
      obtain ⟨v2, hv2m⟩ := card_pos.mp (by rw [card_erase_of_mem (mem_inter.mpr ⟨hs0, hs2⟩)]; omega :
        0 < ((ctx.A c0 ∩ ctx.A c2).erase ctx.s).card)
      have hne := (mem_erase.mp hv2m).1
      have hv2_0 := (mem_inter.mp (mem_of_mem_erase hv2m)).1
      have hv2_2 := (mem_inter.mp (mem_of_mem_erase hv2m)).2
      have hsav_s : 1 ≤ ctx.saved U ctx.s := card_pos.mpr ⟨c2, mem_filter.mpr ⟨mem_univ c2, hc2nU, hs2⟩⟩
      have hsav_2 : 1 ≤ ctx.saved U v2 := card_pos.mpr ⟨c2, mem_filter.mpr ⟨mem_univ c2, hc2nU, hv2_2⟩⟩
      have hms_s := ctx.master_score hc0U hs0; rw [if_pos ctx.hsF] at hms_s
      have hms_2 := ctx.master_score hc0U hv2_0
      exact ctx.P6_W8_no_2good hno hc0U hW0_8 hs0 hv2_0 hne.symm (by omega) (by omega)
    -- Therefore s MUST be in some Heavy cH1 (since need s >= 3 and s misses at least one of {c0, c2})!
    have hex_sH : ∃ cH1 ∈ ctx.Heavy, ctx.s ∈ ctx.A cH1 := by
      by_contra hnoH; push Not at hnoH
      have hsub : univ.filter (fun c => ctx.s ∈ ctx.A c) ⊆ ctx.Light := fun c hc => by
        rcases ctx.hw_split c with h4 | h6
        · exact mem_filter.mpr ⟨mem_univ c, h4⟩
        · exact absurd (mem_filter.mp hc).2 (hnoH c (mem_filter.mpr ⟨mem_univ c, h6⟩))
      have hEq : univ.filter (fun c => ctx.s ∈ ctx.A c) = ctx.Light :=
        eq_of_subset_of_card_le hsub (by rw [ctx.hAdeg ctx.s (ctx.hFsub ctx.hsF), hL3]; omega)
      exact hsn02 ⟨(mem_filter.mp (show c0 ∈ univ.filter (fun c => ctx.s ∈ ctx.A c) by rw [hEq]; exact hc0L)).2, (mem_filter.mp (show c2 ∈ univ.filter (fun c => ctx.s ∈ ctx.A c) by rw [hEq]; exact hc2L)).2⟩
    obtain ⟨cH1, hcH1H, hsAH1⟩ := hex_sH
    have hHA1 : ∑ cH ∈ ctx.Heavy, (ctx.A cH).card = 1 := by
      have hpos : 1 ≤ (ctx.A cH1).card := card_pos.mpr ⟨ctx.s, hsAH1⟩
      have := single_le_sum (s := ctx.Heavy) (f := fun x => (ctx.A x).card) (fun _ _ => Nat.zero_le _) hcH1H; omega
    have hAH1_1 : (ctx.A cH1).card = 1 := by
      have hpos : 1 ≤ (ctx.A cH1).card := card_pos.mpr ⟨ctx.s, hsAH1⟩
      have := single_le_sum (s := ctx.Heavy) (f := fun x => (ctx.A x).card) (fun _ _ => Nat.zero_le _) hcH1H; omega
    have haH3 : ∑ cH ∈ ctx.Heavy, ctx.a cH = 3 := by omega
    have hsumL_23eq : ∑ cL ∈ ctx.Light, ctx.W cL = 23 := by omega
    have hW1_8eq : ctx.W c1 = 8 := by rw [hL_eq, sum_insert (by simp [hne10.symm, hne20.symm]), sum_pair hne21.symm] at hsumL_23eq; omega
    have hW2_7eq : ctx.W c2 = 7 := by rw [hL_eq, sum_insert (by simp [hne10.symm, hne20.symm]), sum_pair hne21.symm] at hsumL_23eq; omega
    have hotherH0 : ∀ cH ∈ ctx.Heavy, cH ≠ cH1 → ctx.A cH = ∅ := fun cH hcH hne => by
      rw [← card_eq_zero]
      have hsp := add_sum_erase ctx.Heavy (fun x => (ctx.A x).card) hcH1H
      have := single_le_sum (s := ctx.Heavy.erase cH1) (f := fun x => (ctx.A x).card) (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨hne, hcH⟩)
      omega
    -- Split on cH1 ∈ U vs cH1 ∉ U!
    by_cases hcH1U : cH1 ∈ U
    · -- |A cH1| = 1, A cH1 = {s}, s ∈ F, w cH1 ∈ {6, 7, 8}!
      have hAH1_sing : ctx.A cH1 = {ctx.s} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hsAH1) (by rw [card_singleton, hAH1_1])).symm
      have hwH1_le8 := (hHchar cH1 hcH1H).2.2
      have hwH1_ge6 : 6 ≤ ctx.w cH1 := (mem_filter.mp hcH1H).2
      have hsc_ge1 : 1 ≤ ctx.score U cH1 ctx.s := by
        have hms := ctx.master_score hcH1U hsAH1; rw [if_pos ctx.hsF] at hms
        by_cases hw6 : ctx.w cH1 = 6
        · omega
        · by_cases hw7 : ctx.w cH1 = 7
          · -- W cH1 = 8 > 7 = W c2 => moveH(cH1 -> c2) gives s ∈ S c2 ∪ A c2 => Hbonus + saved >= 1!
            have hbon1 : 1 ≤ ctx.Hbonus ctx.s cH1 + ctx.saved U ctx.s := by
              by_cases hsS2 : ctx.s ∈ ctx.S c2
              · have := ctx.P6_Hbonus_of_SL (c0 := cH1) (fun h => disjoint_left.mp hdLH (h ▸ hc2L) hcH1H) hc2L hsS2; omega
              · by_cases hsA2 : ctx.s ∈ ctx.A c2
                · have : 1 ≤ ctx.saved U ctx.s := card_pos.mpr ⟨c2, mem_filter.mpr ⟨mem_univ c2, hc2nU, hsA2⟩⟩; omega
                · exfalso
                  have hav := ctx.avail_light_ge2 (ctx.hFsub ctx.hsF) (mem_filter.mp hc2L).2 hsS2
                  have hm := ctx.moveH hsAH1 hsS2 hsA2 (by omega) hwH1_ge6 (mem_filter.mp hc2L).2
                  dsimp only [W] at hm hW2_7eq; omega
            omega
          · -- w cH1 = 8 => a cH1 = 2; with aH = 3, TWO w=6 colors in Heavy are empty => no_two_empty_w6_of_A3!
            exfalso
            have haH1_2 : ctx.a cH1 = 2 := by have := (hHchar cH1 hcH1H).2.1; omega
            have hsum_er : ∑ c ∈ ctx.Heavy.erase cH1, ctx.a c = 1 := by
              have := add_sum_erase ctx.Heavy ctx.a hcH1H; omega
            have h2w6 : 2 ≤ (ctx.Heavy.filter fun c => ctx.w c = 6 ∧ ctx.A c = ∅).card := by
              have hsub : (ctx.Heavy.erase cH1).filter (fun c => ctx.a c = 0) ⊆
                  ctx.Heavy.filter fun c => ctx.w c = 6 ∧ ctx.A c = ∅ := fun c hc => by
                have hcH := mem_of_mem_erase (mem_filter.mp hc).1
                have hne := (mem_erase.mp (mem_filter.mp hc).1).1
                have ha0 := (mem_filter.mp hc).2
                exact mem_filter.mpr ⟨hcH, by have := (hHchar c hcH).2.1; omega, hotherH0 c hcH hne⟩
              have hge2 : 2 ≤ ((ctx.Heavy.erase cH1).filter fun c => ctx.a c = 0).card := by
                have h1 : ((ctx.Heavy.erase cH1).filter fun c => 1 ≤ ctx.a c).card ≤ 1 := by
                  calc _ = ∑ _c ∈ (ctx.Heavy.erase cH1).filter (fun c => 1 ≤ ctx.a c), 1 := by simp
                    _ ≤ ∑ c ∈ (ctx.Heavy.erase cH1).filter (fun c => 1 ≤ ctx.a c), ctx.a c :=
                        sum_le_sum fun c hc => (mem_filter.mp hc).2
                    _ ≤ ∑ c ∈ ctx.Heavy.erase cH1, ctx.a c := sum_le_sum_of_subset (filter_subset _ _)
                    _ = 1 := hsum_er
                have hu : ((ctx.Heavy.erase cH1).filter fun c => ctx.a c = 0) ∪
                    ((ctx.Heavy.erase cH1).filter fun c => 1 ≤ ctx.a c) = ctx.Heavy.erase cH1 := by
                  ext c; simp only [mem_union, mem_filter]; constructor
                  · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
                  · intro h; by_cases h0 : ctx.a c = 0; exact Or.inl ⟨h, h0⟩; exact Or.inr ⟨h, by omega⟩
                have hd : Disjoint ((ctx.Heavy.erase cH1).filter fun c => ctx.a c = 0)
                    ((ctx.Heavy.erase cH1).filter fun c => 1 ≤ ctx.a c) :=
                  disjoint_left.mpr fun c h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
                have hsp := card_union_of_disjoint hd; rw [hu, card_erase_of_mem hcH1H, hH4] at hsp; omega
              exact hge2.trans (card_le_card hsub)
            exact ctx.no_two_empty_w6_of_A3 hP4 (c0 := c0) (by omega) (by omega) h2w6
      refine hno cH1 hcH1U (Or.inl fun b => ?_)
      by_cases hb0 : b = 0
      · subst hb0; rw [hAH1_sing]; exact Nat.le_zero.mpr (card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun v hv => by have hEq := mem_singleton.mp (mem_filter.mp hv).1; subst hEq; have := (mem_filter.mp hv).2; omega))
      · exact (card_le_card (filter_subset _ _)).trans (by omega)
    · -- cH1 ∉ U => saved U s >= 1!
      have hsav_s1 : 1 ≤ ctx.saved U ctx.s := card_pos.mpr ⟨cH1, mem_filter.mpr ⟨mem_univ cH1, hcH1U, hsAH1⟩⟩
      by_cases hs0 : ctx.s ∈ ctx.A c0
      · -- score U c0 s >= 5 AND |A c0 ∩ A c2| >= 2 gives v2 != s with score >= 4 => kill c0!
        have hs_n2 : ctx.s ∉ ctx.A c2 := fun h => hsn02 ⟨hs0, h⟩
        obtain ⟨v2, hv2m⟩ := card_pos.mp (by omega : 0 < (ctx.A c0 ∩ ctx.A c2).card)
        have hv2_0 := (mem_inter.mp hv2m).1; have hv2_2 := (mem_inter.mp hv2m).2
        have hne : ctx.s ≠ v2 := fun h => hs_n2 (h ▸ hv2_2)
        have hms_s := ctx.master_score hc0U hs0; rw [if_pos ctx.hsF] at hms_s
        have hms_2 := ctx.master_score hc0U hv2_0
        have hsav_2 : 1 ≤ ctx.saved U v2 := card_pos.mpr ⟨c2, mem_filter.mpr ⟨mem_univ c2, hc2nU, hv2_2⟩⟩
        exact ctx.P6_W8_no_2good hno hc0U hW0_8 hs0 hv2_0 hne (by omega) (by omega)
      · -- s ∉ A c0, so since need s >= 3 and only {c1, c2, cH1} left: s ∈ A c1 ∧ s ∈ A c2!
        have hs_in12 : ctx.s ∈ ctx.A c1 ∧ ctx.s ∈ ctx.A c2 := by
          have hsub : univ.filter (fun c => ctx.s ∈ ctx.A c) ⊆ {c1, c2, cH1} := fun c hc => by
            rcases ctx.hw_split c with h4 | h6
            · have hcL : c ∈ ctx.Light := mem_filter.mpr ⟨mem_univ c, h4⟩; rw [hL_eq] at hcL
              rcases mem_insert.mp hcL with rfl | h'
              · exact absurd (mem_filter.mp hc).2 hs0
              · rcases mem_insert.mp h' with rfl | h''
                · exact mem_insert_self _ _
                · rw [mem_singleton.mp h'']; exact mem_insert_of_mem (mem_insert_self _ _)
            · by_cases hEq : c = cH1
              · rw [hEq]; exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
              · exfalso; have hmA := (mem_filter.mp hc).2; rw [hotherH0 c (mem_filter.mpr ⟨mem_univ c, h6⟩) hEq] at hmA; exact notMem_empty _ hmA
          have hEq : univ.filter (fun c => ctx.s ∈ ctx.A c) = {c1, c2, cH1} := by
            have hne1H : c1 ≠ cH1 := fun h => disjoint_left.mp hdLH hc1L (h ▸ hcH1H)
            have hne2H : c2 ≠ cH1 := fun h => disjoint_left.mp hdLH hc2L (h ▸ hcH1H)
            refine eq_of_subset_of_card_le hsub ?_
            rw [ctx.hAdeg ctx.s (ctx.hFsub ctx.hsF), card_insert_of_notMem (by simp [hne21.symm, hne1H]), card_pair hne2H]; omega
          exact ⟨(mem_filter.mp (show c1 ∈ univ.filter (fun c => ctx.s ∈ ctx.A c) by rw [hEq]; exact mem_insert_self c1 {c2, cH1})).2,
            (mem_filter.mp (show c2 ∈ univ.filter (fun c => ctx.s ∈ ctx.A c) by rw [hEq]; exact mem_insert_of_mem (mem_insert_self c2 {cH1}))).2⟩
        -- Look at c1 ∈ U (W c1 = 8, |A c1| >= 4): s ∈ A c1 ∩ F AND saved U s >= 2 (c2, cH1)!
        -- So score U c1 s >= |A c1| + 1!
        -- Therefore every v ∈ (A c1).erase s has v ∉ F, v ∉ A c2, v ∉ S c2!
        have hA1_ge4 : 4 ≤ (ctx.A c1).card := by have := (mem_filter.mp hc1L).2; dsimp only [W] at hW1_8eq; omega
        have hsc1_s : (ctx.A c1).card ≤ ctx.score U c1 ctx.s := by
          have hms := ctx.master_score hc1U hs_in12.1; rw [if_pos ctx.hsF] at hms; dsimp only [W] at hW1_8eq; omega
        have hA1_clean : ∀ v ∈ (ctx.A c1).erase ctx.s, v ∉ ctx.F ∧ v ∉ ctx.A c2 ∧ v ∉ ctx.S c2 := fun v hv => by
          have hne := (mem_erase.mp hv).1; have hvA1 := mem_of_mem_erase hv
          have hms := ctx.master_score hc1U hvA1
          refine ⟨fun hvF => ?_, fun hvA2 => ?_, fun hvS2 => ?_⟩
          · rw [if_pos hvF] at hms; dsimp only [W] at hW1_8eq
            exact ctx.P6_W8_no_2good hno hc1U hW1_8eq hs_in12.1 hvA1 hne.symm hsc1_s (by omega)
          · have : 1 ≤ ctx.saved U v := card_pos.mpr ⟨c2, mem_filter.mpr ⟨mem_univ c2, hc2nU, hvA2⟩⟩
            dsimp only [W] at hW1_8eq
            exact ctx.P6_W8_no_2good hno hc1U hW1_8eq hs_in12.1 hvA1 hne.symm hsc1_s (by omega)
          · have := ctx.P6_Hbonus_of_SL hne21 hc2L hvS2; dsimp only [W] at hW1_8eq
            exact ctx.P6_W8_no_2good hno hc1U hW1_8eq hs_in12.1 hvA1 hne.symm hsc1_s (by omega)
        -- Now A c2 ⊆ insert s (P \ A c1), so |A c2| <= 1 + (6 - |A c1|) <= 3 => |A c1| = 4, |A c2| = 3, A c2 = insert s (P \ A c1)!
        have hA2_sub : ctx.A c2 ⊆ insert ctx.s (ctx.P \ ctx.A c1) := fun v hv => by
          by_cases hv1 : v ∈ ctx.A c1
          · by_cases hEq : v = ctx.s; exact mem_insert.mpr (Or.inl hEq)
            exact absurd hv (hA1_clean v (mem_erase.mpr ⟨hEq, hv1⟩)).2.1
          · exact mem_insert_of_mem (mem_sdiff.mpr ⟨ctx.hAsub c2 hv, hv1⟩)
        have hcard_ins : (insert ctx.s (ctx.P \ ctx.A c1)).card = 1 + (6 - (ctx.A c1).card) := by
          rw [card_insert_of_notMem (by simp [hs_in12.1]), card_sdiff_of_subset (ctx.hAsub c1), hP6]; omega
        have hA1_4 : (ctx.A c1).card = 4 := by have := card_le_card hA2_sub; omega
        have hA2_3eq : (ctx.A c2).card = 3 := by have := card_le_card hA2_sub; omega
        have hA2_eq : ctx.A c2 = insert ctx.s (ctx.P \ ctx.A c1) := eq_of_subset_of_card_le hA2_sub (by omega)
        -- And F ⊆ insert s (P \ A c1) = A c2 => |A c2 ∩ F| = |F| >= 2 > 1 = |A c1 ∩ F|!
        have hF_sub2 : ctx.F ⊆ ctx.A c2 := fun f hf => by
          rw [hA2_eq]
          by_cases hf1 : f ∈ ctx.A c1
          · by_cases hEq : f = ctx.s; exact mem_insert.mpr (Or.inl hEq)
            exact absurd hf (hA1_clean f (mem_erase.mpr ⟨hEq, hf1⟩)).1
          · exact mem_insert_of_mem (mem_sdiff.mpr ⟨ctx.hFsub hf, hf1⟩)
        have hA1F_1 : (ctx.A c1 ∩ ctx.F).card = 1 := by
          have hEq : ctx.A c1 ∩ ctx.F = {ctx.s} := by
            ext v; simp only [mem_inter, mem_singleton]; constructor
            · rintro ⟨hv1, hvF⟩; by_contra hne; exact (hA1_clean v (mem_erase.mpr ⟨hne, hv1⟩)).1 hvF
            · rintro rfl; exact ⟨hs_in12.1, ctx.hsF⟩
          rw [hEq, card_singleton]
        have hcov_nf := ctx.P6_moveNF_F_le hc1L hc2L hW1_8eq hW2_7eq (by rw [inter_eq_right.mpr hF_sub2]; omega)
        obtain ⟨v, hve⟩ := card_pos.mp (by rw [card_erase_of_mem hs_in12.1, hA1_4]; omega : 0 < ((ctx.A c1).erase ctx.s).card)
        have hcl := hA1_clean v hve
        rcases mem_union.mp (hcov_nf (mem_sdiff.mpr ⟨mem_of_mem_erase hve, hcl.1⟩)) with hS | hA
        · exact hcl.2.2 hS
        · exact hcl.2.1 hA

-- ============================================================================
-- Branch 3c: Heavy.card = 4, UL.card <= 2, w c0 = 4, ∑_H |A| = 0
-- ============================================================================
set_option maxHeartbeats 1200000 in
lemma P6_K0_H4_HA0 (ctx : CtxH2) {U : Finset (Fin 7)} (hUsub : U ⊆ ctx.Active)
    (hP6 : ctx.P.card = 6) (hno : ∀ c ∈ U, ¬ ctx.CanLast U c)
    (hall8L : ∀ c ∈ U ∩ ctx.Light, 8 ≤ ctx.W c)
    {c0 : Fin 7} (hc0U : c0 ∈ U) (hc0L : c0 ∈ ctx.Light) (hW0_8 : ctx.W c0 = 8)
    (hK0 : ∀ c ∈ ctx.Light, c ∉ U → 7 ≤ ctx.W c)
    (hH4 : ctx.Heavy.card = 4) (hL3 : ctx.Light.card = 3)
    (hUL_le2 : (U ∩ ctx.Light).card ≤ 2) (hw0_4 : ctx.w c0 = 4)
    (hHA0 : ∑ cH ∈ ctx.Heavy, (ctx.A cH).card = 0) : False := by
  have hP4 : 4 ≤ ctx.P.card := by omega
  have hF2 : 2 ≤ ctx.F.card := ctx.hF_ge2 hP4
  have hA0_4 : (ctx.A c0).card = 4 := by dsimp only [W] at hW0_8; omega
  have hsw_nd : ∑ c : Fin 7, ctx.W c = 38 + ∑ v ∈ ctx.P, ctx.need v := ctx.sumW_eq_need
  obtain ⟨_, _, _, hH4_f⟩ := ctx.heavy_profile_6
  obtain ⟨hHsum, haH2, hHchar⟩ := hH4_f hH4
  have huLH : ctx.Light ∪ ctx.Heavy = univ := by
    ext c; simp only [Light, Heavy, mem_union, mem_filter, mem_univ, true_and, iff_true]; exact ctx.hw_split c
  have hdLH : Disjoint ctx.Light ctx.Heavy := disjoint_left.mpr fun c h1 h2 => by
    have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hsum_all : ∑ c : Fin 7, ctx.W c = ∑ cL ∈ ctx.Light, ctx.W cL + ∑ cH ∈ ctx.Heavy, ctx.w cH + ∑ cH ∈ ctx.Heavy, (ctx.A cH).card := by
    have h1 : ∑ c : Fin 7, ctx.W c = ∑ cL ∈ ctx.Light, ctx.W cL + ∑ cH ∈ ctx.Heavy, ctx.W cH := by
      conv_lhs => rw [← huLH]; exact sum_union hdLH
    have h2 : ∑ cH ∈ ctx.Heavy, ctx.W cH = ∑ cH ∈ ctx.Heavy, ctx.w cH + ∑ cH ∈ ctx.Heavy, (ctx.A cH).card := by
      dsimp only [W]; exact sum_add_distrib
    omega
  have hallH0 : ∀ cH ∈ ctx.Heavy, ctx.A cH = ∅ := fun cH hcH => by
    rw [← card_eq_zero]; have := single_le_sum (f := fun x => (ctx.A x).card) (fun _ _ => Nat.zero_le _) hcH; omega
  -- aH = 2 is immediately killed by no_two_empty_w6_of_A3!
  have haH_ge3 : 3 ≤ ∑ cH ∈ ctx.Heavy, ctx.a cH := by
    by_contra hlt
    have ha2 : ∑ cH ∈ ctx.Heavy, ctx.a cH = 2 := by omega
    have h2w6 := ctx.heavy4_two_w6_of_a2 hH4 ha2
    have hEq : (ctx.Heavy.filter fun c => ctx.w c = 6 ∧ ctx.A c = ∅) = ctx.Heavy.filter fun c => ctx.w c = 6 := by
      ext c; simp only [mem_filter]; exact and_congr_right fun hcH => and_iff_left_of_imp fun _ => hallH0 c hcH
    exact ctx.no_two_empty_w6_of_A3 hP4 (c0 := c0) (by omega) (by omega) (by rw [hEq]; exact h2w6)
  let UL := U ∩ ctx.Light
  have hUL_sub : UL ⊆ ctx.Light := inter_subset_right
  have hc0UL : c0 ∈ UL := mem_inter.mpr ⟨hc0U, hc0L⟩
  have hLout_ne : (ctx.Light \ UL).Nonempty := card_pos.mp (by rw [card_sdiff_of_subset hUL_sub, hL3]; change UL.card ≤ 2 at hUL_le2; omega)
  obtain ⟨c2, hc2m⟩ := hLout_ne
  have hc2L : c2 ∈ ctx.Light := (mem_sdiff.mp hc2m).1
  have hc2nU : c2 ∉ U := fun hU => (mem_sdiff.mp hc2m).2 (mem_inter.mpr ⟨hU, hc2L⟩)
  have hne20 : c2 ≠ c0 := fun h => hc2nU (h ▸ hc0U)
  have hW2_ge7 := hK0 c2 hc2L hc2nU
  have hA2_ge3 : 3 ≤ (ctx.A c2).card := by have := (mem_filter.mp hc2L).2; dsimp only [W] at hW2_ge7; omega
  -- Case 1: 50 <= ∑ W (so 12 <= ∑_P need => 3 <= need s => s ∈ A c0 ∩ A c2)!
  by_cases h50 : 50 ≤ ∑ c : Fin 7, ctx.W c
  · have hnds3 : 3 ≤ ctx.need ctx.s := ctx.P6_need_s_ge3 hP6 (by omega)
    have hs_allL : ∀ cL ∈ ctx.Light, ctx.s ∈ ctx.A cL := by
      have hsub : univ.filter (fun c => ctx.s ∈ ctx.A c) ⊆ ctx.Light := fun c hc => by
        rcases ctx.hw_split c with h4 | h6
        · exact mem_filter.mpr ⟨mem_univ c, h4⟩
        · exfalso; have hmA := (mem_filter.mp hc).2; rw [hallH0 c (mem_filter.mpr ⟨mem_univ c, h6⟩)] at hmA; exact notMem_empty _ hmA
      have hEq : univ.filter (fun c => ctx.s ∈ ctx.A c) = ctx.Light :=
        eq_of_subset_of_card_le hsub (by rw [ctx.hAdeg ctx.s (ctx.hFsub ctx.hsF), hL3]; omega)
      exact fun cL hcL => (mem_filter.mp (show cL ∈ univ.filter (fun c => ctx.s ∈ ctx.A c) by rw [hEq]; exact hcL)).2
    have hs0 := hs_allL c0 hc0L; have hs2 := hs_allL c2 hc2L
    have hsav_s : 1 ≤ ctx.saved U ctx.s := card_pos.mpr ⟨c2, mem_filter.mpr ⟨mem_univ c2, hc2nU, hs2⟩⟩
    have hsc0_s : (ctx.A c0).card ≤ ctx.score U c0 ctx.s := by
      have hms := ctx.master_score hc0U hs0; rw [if_pos ctx.hsF] at hms; omega
    have hA0_clean : ∀ v ∈ (ctx.A c0).erase ctx.s, v ∉ ctx.F ∧ v ∉ ctx.A c2 ∧ v ∉ ctx.S c2 := fun v hv => by
      have hne := (mem_erase.mp hv).1; have hvA0 := mem_of_mem_erase hv
      have hms := ctx.master_score hc0U hvA0
      refine ⟨fun hvF => ?_, fun hvA2 => ?_, fun hvS2 => ?_⟩
      · rw [if_pos hvF] at hms; exact ctx.P6_W8_no_2good hno hc0U hW0_8 hs0 hvA0 hne.symm hsc0_s (by omega)
      · have : 1 ≤ ctx.saved U v := card_pos.mpr ⟨c2, mem_filter.mpr ⟨mem_univ c2, hc2nU, hvA2⟩⟩
        exact ctx.P6_W8_no_2good hno hc0U hW0_8 hs0 hvA0 hne.symm hsc0_s (by omega)
      · have := ctx.P6_Hbonus_of_SL hne20 hc2L hvS2
        exact ctx.P6_W8_no_2good hno hc0U hW0_8 hs0 hvA0 hne.symm hsc0_s (by omega)
    have hA2_sub : ctx.A c2 ⊆ insert ctx.s (ctx.P \ ctx.A c0) := fun v hv => by
      by_cases hv0 : v ∈ ctx.A c0
      · by_cases hEq : v = ctx.s; exact mem_insert.mpr (Or.inl hEq)
        exact absurd hv (hA0_clean v (mem_erase.mpr ⟨hEq, hv0⟩)).2.1
      · exact mem_insert_of_mem (mem_sdiff.mpr ⟨ctx.hAsub c2 hv, hv0⟩)
    have hc_ins : (insert ctx.s (ctx.P \ ctx.A c0)).card = 3 := by
      rw [card_insert_of_notMem (by simp [hs0]), card_sdiff_of_subset (ctx.hAsub c0), hP6, hA0_4]
    have hA2_3eq : (ctx.A c2).card = 3 := le_antisymm ((card_le_card hA2_sub).trans (by omega)) hA2_ge3
    have hA2_eq : ctx.A c2 = insert ctx.s (ctx.P \ ctx.A c0) := eq_of_subset_of_card_le hA2_sub (by omega)
    have hW2_7eq : ctx.W c2 = 7 := by have := (mem_filter.mp hc2L).2; dsimp only [W] at hW2_ge7 ⊢; omega
    have hF_sub2 : ctx.F ⊆ ctx.A c2 := fun f hf => by
      rw [hA2_eq]
      by_cases hf0 : f ∈ ctx.A c0
      · by_cases hEq : f = ctx.s; exact mem_insert.mpr (Or.inl hEq)
        exact absurd hf (hA0_clean f (mem_erase.mpr ⟨hEq, hf0⟩)).1
      · exact mem_insert_of_mem (mem_sdiff.mpr ⟨ctx.hFsub hf, hf0⟩)
    have hA0F_1 : (ctx.A c0 ∩ ctx.F).card = 1 := by
      have hEq : ctx.A c0 ∩ ctx.F = {ctx.s} := by
        ext v; simp only [mem_inter, mem_singleton]; constructor
        · rintro ⟨hv0, hvF⟩; by_contra hne; exact (hA0_clean v (mem_erase.mpr ⟨hne, hv0⟩)).1 hvF
        · rintro rfl; exact ⟨hs0, ctx.hsF⟩
      rw [hEq, card_singleton]
    have hcov_nf := ctx.P6_moveNF_F_le hc0L hc2L hW0_8 hW2_7eq (by rw [inter_eq_right.mpr hF_sub2]; omega)
    obtain ⟨v, hve⟩ := card_pos.mp (by rw [card_erase_of_mem hs0, hA0_4]; omega : 0 < ((ctx.A c0).erase ctx.s).card)
    have hcl := hA0_clean v hve
    rcases mem_union.mp (hcov_nf (mem_sdiff.mpr ⟨mem_of_mem_erase hve, hcl.1⟩)) with hS | hA
    · exact hcl.2.2 hS
    · exact hcl.2.1 hA
  · -- Case 2: ∑ W <= 49 => aH = 3, sumL = 22, UL = {c0}, U = {c0}, Light \ {c0} = {c1, c2} (W = 7 each)!
    -- Since aH = 3, aL = 2, w c0 = 4 => one of {c1, c2} has w = 3 (|A| = 4) and the other has w = 4 (|A| = 3)!
    have hsumL_lb : 21 + UL.card ≤ ∑ cL ∈ ctx.Light, ctx.W cL := by
      have hsp : ∑ cL ∈ ctx.Light, ctx.W cL = ∑ cL ∈ UL, ctx.W cL + ∑ cL ∈ ctx.Light \ UL, ctx.W cL :=
        (sum_sdiff hUL_sub).symm.trans (add_comm _ _)
      have h1 : 8 * UL.card ≤ ∑ cL ∈ UL, ctx.W cL := by
        calc _ = ∑ _c ∈ UL, 8 := by simp [mul_comm]
          _ ≤ _ := sum_le_sum fun c hc => hall8L c hc
      have h2 : 7 * (ctx.Light \ UL).card ≤ ∑ cL ∈ ctx.Light \ UL, ctx.W cL := by
        calc _ = ∑ _c ∈ ctx.Light \ UL, 7 := by simp [mul_comm]
          _ ≤ _ := sum_le_sum fun c hc => hK0 c (mem_sdiff.mp hc).1 (fun hU => (mem_sdiff.mp hc).2 (mem_inter.mpr ⟨hU, (mem_sdiff.mp hc).1⟩))
      have hcs : UL.card + (ctx.Light \ UL).card = 3 := by rw [card_sdiff_of_subset hUL_sub, hL3]; have := card_le_card hUL_sub; omega
      omega
    have hUL_pos : 1 ≤ UL.card := card_pos.mpr ⟨c0, hc0UL⟩
    have haH3 : ∑ cH ∈ ctx.Heavy, ctx.a cH = 3 := by omega
    have hUL1 : UL.card = 1 := by omega
    have hsumL_22 : ∑ cL ∈ ctx.Light, ctx.W cL = 22 := by omega
    have hUL_eq : UL = {c0} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hc0UL) (by rw [card_singleton, hUL1])).symm
    have hU_sing : U = {c0} := by
      ext c; simp only [mem_singleton]; constructor
      · intro hcU
        rcases ctx.hw_split c with h4 | h6
        · exact mem_singleton.mp (hUL_eq ▸ mem_inter.mpr ⟨hcU, mem_filter.mpr ⟨mem_univ c, h4⟩⟩)
        · exfalso; have := (mem_filter.mp (hUsub hcU)).2; rw [hallH0 c (mem_filter.mpr ⟨mem_univ c, h6⟩)] at this; exact this.ne_empty rfl
      · rintro rfl; exact hc0U
    have hLer2 : (ctx.Light.erase c0).card = 2 := by rw [card_erase_of_mem hc0L, hL3]
    obtain ⟨c1, c2', hne12, hLer_eq⟩ := card_eq_two.mp hLer2
    have hc1m : c1 ∈ ctx.Light.erase c0 := hLer_eq.symm ▸ mem_insert_self c1 {c2'}
    have hc2m' : c2' ∈ ctx.Light.erase c0 := hLer_eq.symm ▸ mem_insert_of_mem (mem_singleton_self c2')
    have hc1L := mem_of_mem_erase hc1m; have hc2L' := mem_of_mem_erase hc2m'
    have hne10 := (mem_erase.mp hc1m).1; have hne20' := (mem_erase.mp hc2m').1
    have hc1nU : c1 ∉ U := by rw [hU_sing, mem_singleton]; exact hne10
    have hc2nU' : c2' ∉ U := by rw [hU_sing, mem_singleton]; exact hne20'
    have hW1_7 : ctx.W c1 = 7 := by
      have hsp := add_sum_erase ctx.Light ctx.W hc0L; rw [hLer_eq, sum_pair hne12] at hsp
      have := hK0 c1 hc1L hc1nU; have := hK0 c2' hc2L' hc2nU'; omega
    have hW2_7' : ctx.W c2' = 7 := by
      have hsp := add_sum_erase ctx.Light ctx.W hc0L; rw [hLer_eq, sum_pair hne12] at hsp
      have := hK0 c1 hc1L hc1nU; have := hK0 c2' hc2L' hc2nU'; omega
    -- Identify cA (w=3, |A|=4) and cB (w=4, |A|=3) among {c1, c2'}!
    have ha_sum12 : ctx.a c1 + ctx.a c2' = 1 := by
      have hsp : ∑ c : Fin 7, ctx.a c = ∑ cL ∈ ctx.Light, ctx.a cL + ∑ cH ∈ ctx.Heavy, ctx.a cH := by
        conv_lhs => rw [← huLH]; exact sum_union hdLH
      have hspL := add_sum_erase ctx.Light ctx.a hc0L; rw [hLer_eq, sum_pair hne12] at hspL
      have ha0 : ctx.a c0 = 1 := by have := ctx.hw_ab c0; omega
      have := ctx.hsum_a; omega
    obtain ⟨cA, cB, hcAL, hcBL, hneAB, hneA0, hneB0, hcAnU, hcBnU, hWA7, hWB7, hwA3, hwB4⟩ :
        ∃ cA cB : Fin 7, cA ∈ ctx.Light ∧ cB ∈ ctx.Light ∧ cA ≠ cB ∧ cA ≠ c0 ∧ cB ≠ c0 ∧
          cA ∉ U ∧ cB ∉ U ∧ ctx.W cA = 7 ∧ ctx.W cB = 7 ∧ ctx.w cA = 3 ∧ ctx.w cB = 4 := by
      by_cases ha1 : ctx.a c1 = 0
      · exact ⟨c1, c2', hc1L, hc2L', hne12, hne10, hne20', hc1nU, hc2nU', hW1_7, hW2_7',
          by have := ctx.hw_ab c1; have := (mem_filter.mp hc1L).2; have := ctx.hw_ge3 c1; omega,
          by have := ctx.hw_ab c2'; have := (mem_filter.mp hc2L').2; omega⟩
      · exact ⟨c2', c1, hc2L', hc1L, hne12.symm, hne20', hne10, hc2nU', hc1nU, hW2_7', hW1_7,
          by have := ctx.hw_ab c2'; have := (mem_filter.mp hc2L').2; have := ctx.hw_ge3 c2'; omega,
          by have := ctx.hw_ab c1; have := (mem_filter.mp hc1L).2; omega⟩
    have hAA4 : (ctx.A cA).card = 4 := by dsimp only [W] at hWA7; omega
    have hAB3 : (ctx.A cB).card = 3 := by dsimp only [W] at hWB7; omega
    have hIA : 2 ≤ (ctx.A c0 ∩ ctx.A cA).card := by
      have hu := card_union_add_card_inter (ctx.A c0) (ctx.A cA)
      have hle := card_le_card (union_subset (ctx.hAsub c0) (ctx.hAsub cA)); omega
    have hIB : 1 ≤ (ctx.A c0 ∩ ctx.A cB).card := by
      have hu := card_union_add_card_inter (ctx.A c0) (ctx.A cB)
      have hle := card_le_card (union_subset (ctx.hAsub c0) (ctx.hAsub cB)); omega
    -- Also cH0 ∈ Heavy has w cH0 = 6, A cH0 = ∅!
    obtain ⟨cH0, hcH0m⟩ := card_pos.mp (ctx.heavy4_one_w6_of_a3 hH4 haH3)
    have hwH0 : ctx.w cH0 = 6 := (mem_filter.mp hcH0m).2
    have hAH0 : ctx.A cH0 = ∅ := hallH0 cH0 (mem_filter.mp hcH0m).1
    let bon : Fin 13 → ℕ := fun v => (if v ∈ ctx.F then 1 else 0) +
      (if v ∈ ctx.A cA then 1 else 0) + (if v ∈ ctx.A cB then 1 else 0) + ctx.Hbonus v c0
    have hbon_sc : ∀ v ∈ ctx.A c0, (ctx.A c0).card - 2 + bon v ≤ ctx.score U c0 v := fun v hv => by
      have hms := ctx.master_score hc0U hv
      have hsav : (if v ∈ ctx.A cA then 1 else 0) + (if v ∈ ctx.A cB then 1 else 0) ≤ ctx.saved U v := by
        dsimp only [saved]
        have hsub : ({cA, cB} : Finset (Fin 7)).filter (fun c => v ∈ ctx.A c) ⊆ univ.filter fun c => c ∉ U ∧ v ∈ ctx.A c := fun c hc => by
          rcases mem_insert.mp (mem_filter.mp hc).1 with rfl | h'
          · exact mem_filter.mpr ⟨mem_univ _, hcAnU, (mem_filter.mp hc).2⟩
          · rcases mem_singleton.mp h' with rfl; exact mem_filter.mpr ⟨mem_univ _, hcBnU, (mem_filter.mp hc).2⟩
        have hc := card_le_card hsub; rw [filter_insert, filter_singleton] at hc
        split_ifs at hc ⊢ <;> simp_all [hneAB] <;> omega
      dsimp only [bon]; omega
    have h2pos : 2 ≤ ((ctx.A c0).filter fun v => 1 ≤ bon v).card := by
      refine hIA.trans (card_le_card fun v hv => mem_filter.mpr ⟨(mem_inter.mp hv).1, ?_⟩)
      dsimp only [bon]; rw [if_pos (mem_inter.mp hv).2]; omega
    have hsum_bon : ∑ v ∈ ctx.A c0, bon v = (ctx.A c0 ∩ ctx.F).card + (ctx.A c0 ∩ ctx.A cA).card +
        (ctx.A c0 ∩ ctx.A cB).card + ∑ v ∈ ctx.A c0, ctx.Hbonus v c0 := by
      dsimp only [bon]; rw [sum_add_distrib, sum_add_distrib, sum_add_distrib,
        sum_boole, sum_boole, sum_boole, Nat.cast_id, Nat.cast_id, Nat.cast_id]
      rfl
    by_cases hge5 : 5 ≤ ∑ v ∈ ctx.A c0, bon v
    · exact ctx.P6_kill_of_sum_bon hno hc0U hW0_8 bon hbon_sc (by omega) h2pos
    -- Split on |A c0 ∩ F| = 0 vs = 1!
    by_cases hAF0 : (ctx.A c0 ∩ ctx.F).card = 0
    · -- F = P \ A c0 (size 2)! Since |A c0 ∩ A cA| <= 3, |A cA ∩ F| >= 1 > 0 => moveNF(c0 -> cA) gives A c0 ⊆ S cA ∪ A cA!
      have hdisjF : Disjoint (ctx.A c0) ctx.F := disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp hAF0)
      have hF_eq : ctx.F = ctx.P \ ctx.A c0 :=
        eq_of_subset_of_card_le (subset_sdiff.mpr ⟨ctx.hFsub, hdisjF.symm⟩)
          (by rw [card_sdiff_of_subset (ctx.hAsub c0), hP6, hA0_4]; omega)
      have hIA_le3 : (ctx.A c0 ∩ ctx.A cA).card ≤ 3 := by omega
      have hAAF_pos : 1 ≤ (ctx.A cA ∩ ctx.F).card := by
        have hsp := card_sdiff_add_card_inter (ctx.A cA) (ctx.A c0); rw [inter_comm] at hsp
        have hEq : ctx.A cA ∩ ctx.F = ctx.A cA \ ctx.A c0 := by
          rw [hF_eq]; ext v; simp only [mem_inter, mem_sdiff]; exact ⟨fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, ctx.hAsub cA h1, h2⟩⟩
        rw [hEq]; omega
      have hcov_A := ctx.P6_moveNF_F_le hc0L hcAL hW0_8 hWA7 (by omega)
      -- Pick v ∈ A c0 ∩ A cB! If v ∈ A cA => bon v >= 2; else v ∈ S cA => Hbonus v c0 >= 1 => bon v >= 2!
      -- Combined with |A c0 ∩ A cA| >= 2, gives v2 != v with bon >= 1 => kill c0!
      obtain ⟨v, hvm⟩ := card_pos.mp hIB
      have hv0 := (mem_inter.mp hvm).1; have hvB := (mem_inter.mp hvm).2
      have hvnF : v ∉ ctx.F := fun hf => disjoint_left.mp hdisjF hv0 hf
      have hbon_v2 : 2 ≤ bon v := by
        rcases mem_union.mp (hcov_A (mem_sdiff.mpr ⟨hv0, hvnF⟩)) with hS | hA
        · have := ctx.P6_Hbonus_of_SL hneA0 hcAL hS; dsimp only [bon]; rw [if_pos hvB]; omega
        · dsimp only [bon]; rw [if_pos hA, if_pos hvB]; omega
      obtain ⟨v2, hv2m⟩ := card_pos.mp (by
        have hle := card_erase_le (s := ctx.A c0 ∩ ctx.A cA) (a := v)
        by_cases hvmA : v ∈ ctx.A c0 ∩ ctx.A cA
        · rw [card_erase_of_mem hvmA]; omega
        · rw [erase_eq_of_notMem hvmA]; omega : 0 < ((ctx.A c0 ∩ ctx.A cA).erase v).card)
      have hv2_0 := (mem_inter.mp (mem_of_mem_erase hv2m)).1
      have hv2_A := (mem_inter.mp (mem_of_mem_erase hv2m)).2
      have hbon_v2 : 1 ≤ bon v2 := by dsimp only [bon]; rw [if_pos hv2_A]; omega
      exact ctx.P6_W8_no_2good hno hc0U hW0_8 hv0 hv2_0 (mem_erase.mp hv2m).1.symm
        (by have := hbon_sc v hv0; omega) (by have := hbon_sc v2 hv2_0; omega)
    · -- |A c0 ∩ F| = 1, |A c0 ∩ A cA| = 2, |A c0 ∩ A cB| = 1, ∑ Hbonus = 0!
      have hAF_1 : (ctx.A c0 ∩ ctx.F).card = 1 := by omega
      have hIA_2 : (ctx.A c0 ∩ ctx.A cA).card = 2 := by omega
      have hIB_1 : (ctx.A c0 ∩ ctx.A cB).card = 1 := by omega
      have hHb0 : ∀ v ∈ ctx.A c0, ctx.Hbonus v c0 = 0 := fun v hv => by
        have hsum0 : ∑ x ∈ ctx.A c0, ctx.Hbonus x c0 = 0 := by omega
        have := single_le_sum (s := ctx.A c0) (f := fun x => ctx.Hbonus x c0) (fun _ _ => Nat.zero_le _) hv; omega
      -- P \ A c0 (size 2) ⊆ A cA ∩ A cB!
      have hPmA_subA : ctx.P \ ctx.A c0 ⊆ ctx.A cA := by
        have hsub : ctx.A cA \ ctx.A c0 ⊆ ctx.P \ ctx.A c0 := sdiff_subset_sdiff (ctx.hAsub cA) Subset.rfl
        have hc : (ctx.A cA \ ctx.A c0).card = 2 := by
          have := card_sdiff_add_card_inter (ctx.A cA) (ctx.A c0); rw [inter_comm] at this; omega
        have hEq := eq_of_subset_of_card_le hsub (by rw [card_sdiff_of_subset (ctx.hAsub c0), hP6, hA0_4, hc])
        rw [← hEq]; exact sdiff_subset
      have hPmA_subB : ctx.P \ ctx.A c0 ⊆ ctx.A cB := by
        have hsub : ctx.A cB \ ctx.A c0 ⊆ ctx.P \ ctx.A c0 := sdiff_subset_sdiff (ctx.hAsub cB) Subset.rfl
        have hc : (ctx.A cB \ ctx.A c0).card = 2 := by
          have := card_sdiff_add_card_inter (ctx.A cB) (ctx.A c0); rw [inter_comm] at this; omega
        have hEq := eq_of_subset_of_card_le hsub (by rw [card_sdiff_of_subset (ctx.hAsub c0), hP6, hA0_4, hc])
        rw [← hEq]; exact sdiff_subset
      -- If |F| >= 3: |F \ A c0| >= 2, so F \ A c0 = P \ A c0 ⊆ A cA => |A cA ∩ F| >= 2 > 1 = |A c0 ∩ F| => moveNF kills c0!
      by_cases hF3 : 3 ≤ ctx.F.card
      · have hAAF_2 : 2 ≤ (ctx.A cA ∩ ctx.F).card := by
          have hsub : ctx.F \ ctx.A c0 ⊆ ctx.A cA ∩ ctx.F := fun f hf =>
            mem_inter.mpr ⟨hPmA_subA (mem_sdiff.mpr ⟨ctx.hFsub (mem_sdiff.mp hf).1, (mem_sdiff.mp hf).2⟩), (mem_sdiff.mp hf).1⟩
          have hc : 2 ≤ (ctx.F \ ctx.A c0).card := by
            have := card_sdiff_add_card_inter ctx.F (ctx.A c0); rw [inter_comm] at this; omega
          exact hc.trans (card_le_card hsub)
        have hcov_A := ctx.P6_moveNF_F_le hc0L hcAL hW0_8 hWA7 (by omega)
        -- Pick v ∈ A c0 ∩ A cB: if v ∈ F => bon v >= 2; else v ∈ S cA ∪ A cA => bon v >= 2!
        obtain ⟨v, hvm⟩ := card_pos.mp hIB
        have hv0 := (mem_inter.mp hvm).1; have hvB := (mem_inter.mp hvm).2
        have hbon_v2 : 2 ≤ bon v := by
          by_cases hvF : v ∈ ctx.F
          · dsimp only [bon]; rw [if_pos hvF, if_pos hvB]; omega
          · rcases mem_union.mp (hcov_A (mem_sdiff.mpr ⟨hv0, hvF⟩)) with hS | hA
            · have := ctx.P6_Hbonus_of_SL hneA0 hcAL hS; dsimp only [bon]; rw [if_pos hvB]; omega
            · dsimp only [bon]; rw [if_pos hA, if_pos hvB]; omega
        obtain ⟨v2, hv2m⟩ := card_pos.mp (by
          by_cases hvmA : v ∈ ctx.A c0 ∩ ctx.A cA
          · rw [card_erase_of_mem hvmA]; omega
          · rw [erase_eq_of_notMem hvmA]; omega : 0 < ((ctx.A c0 ∩ ctx.A cA).erase v).card)
        have hv2_0 := (mem_inter.mp (mem_of_mem_erase hv2m)).1
        have hv2_A := (mem_inter.mp (mem_of_mem_erase hv2m)).2
        exact ctx.P6_W8_no_2good hno hc0U hW0_8 hv0 hv2_0 (mem_erase.mp hv2m).1.symm
          (by have := hbon_sc v hv0; omega) (by have := hbon_sc v2 hv2_0; dsimp only [bon] at this; rw [if_pos hv2_A] at this; omega)
      · -- |F| = 2! By P6_F2_every_4blk_hits_P: (S cB ∩ P).card = 1!
        -- Wait: ∀ v ∈ A c0, Hbonus v c0 = 0 => v ∉ S cB; AND P \ A c0 ⊆ A cB => disjoint from S cB => S cB ∩ P = ∅!
        have hF2eq : ctx.F.card = 2 := by omega
        have hSB_1 := (ctx.P6_F2_every_4blk_hits_P hP6 hF2eq).2 cB hwB4
        obtain ⟨x, hxm⟩ := card_pos.mp (by omega : 0 < (ctx.S cB ∩ ctx.P).card)
        have hxSB := (mem_inter.mp hxm).1; have hxP := (mem_inter.mp hxm).2
        by_cases hx0 : x ∈ ctx.A c0
        · have := ctx.P6_Hbonus_of_SL hneB0 hcBL hxSB; have := hHb0 x hx0; omega
        · exact (ctx.hAval cB x (hPmA_subB (mem_sdiff.mpr ⟨hxP, hx0⟩))).1 hxSB

-- ============================================================================
-- Branch 3d: Heavy.card = 4, UL.card <= 2, w c0 = 4, ∑_H |A| >= 1, 3 <= aH
-- ============================================================================
set_option maxHeartbeats 1200000 in
lemma P6_K0_H4_HA_pos_aH34 (ctx : CtxH2) {U : Finset (Fin 7)} (hUsub : U ⊆ ctx.Active)
    (hP6 : ctx.P.card = 6) (hno : ∀ c ∈ U, ¬ ctx.CanLast U c)
    (hall8L : ∀ c ∈ U ∩ ctx.Light, 8 ≤ ctx.W c)
    {c0 : Fin 7} (hc0U : c0 ∈ U) (hc0L : c0 ∈ ctx.Light) (hW0_8 : ctx.W c0 = 8)
    (hK0 : ∀ c ∈ ctx.Light, c ∉ U → 7 ≤ ctx.W c)
    (hH4 : ctx.Heavy.card = 4) (hL3 : ctx.Light.card = 3)
    (hUL_le2 : (U ∩ ctx.Light).card ≤ 2) (hw0_4 : ctx.w c0 = 4)
    (hHA_pos : 1 ≤ ∑ cH ∈ ctx.Heavy, (ctx.A cH).card)
    (haH3 : 3 ≤ ∑ cH ∈ ctx.Heavy, ctx.a cH) : False := by
  have hP4 : 4 ≤ ctx.P.card := by omega
  have hF2 : 2 ≤ ctx.F.card := ctx.hF_ge2 hP4
  have hsum51 : ∑ c : Fin 7, ctx.W c ≤ 51 := ctx.sumW_P5 (by omega)
  have hA0_4 : (ctx.A c0).card = 4 := by dsimp only [W] at hW0_8; omega
  have hsw_nd : ∑ c : Fin 7, ctx.W c = 38 + ∑ v ∈ ctx.P, ctx.need v := ctx.sumW_eq_need
  obtain ⟨_, _, _, hH4_f⟩ := ctx.heavy_profile_6
  obtain ⟨hHsum, _, hHchar⟩ := hH4_f hH4
  have huLH : ctx.Light ∪ ctx.Heavy = univ := by
    ext c; simp only [Light, Heavy, mem_union, mem_filter, mem_univ, true_and, iff_true]; exact ctx.hw_split c
  have hdLH : Disjoint ctx.Light ctx.Heavy := disjoint_left.mpr fun c h1 h2 => by
    have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hsum_all : ∑ c : Fin 7, ctx.W c = ∑ cL ∈ ctx.Light, ctx.W cL + ∑ cH ∈ ctx.Heavy, ctx.w cH + ∑ cH ∈ ctx.Heavy, (ctx.A cH).card := by
    have h1 : ∑ c : Fin 7, ctx.W c = ∑ cL ∈ ctx.Light, ctx.W cL + ∑ cH ∈ ctx.Heavy, ctx.W cH := by
      conv_lhs => rw [← huLH]; exact sum_union hdLH
    have h2 : ∑ cH ∈ ctx.Heavy, ctx.W cH = ∑ cH ∈ ctx.Heavy, ctx.w cH + ∑ cH ∈ ctx.Heavy, (ctx.A cH).card := by
      dsimp only [W]; exact sum_add_distrib
    omega
  let UL := U ∩ ctx.Light
  have hUL_sub : UL ⊆ ctx.Light := inter_subset_right
  have hc0UL : c0 ∈ UL := mem_inter.mpr ⟨hc0U, hc0L⟩
  have hUL_pos : 1 ≤ UL.card := card_pos.mpr ⟨c0, hc0UL⟩
  have hsumL_lb : 21 + UL.card ≤ ∑ cL ∈ ctx.Light, ctx.W cL := by
    have hsp : ∑ cL ∈ ctx.Light, ctx.W cL = ∑ cL ∈ UL, ctx.W cL + ∑ cL ∈ ctx.Light \ UL, ctx.W cL :=
      (sum_sdiff hUL_sub).symm.trans (add_comm _ _)
    have h1 : 8 * UL.card ≤ ∑ cL ∈ UL, ctx.W cL := by
      calc _ = ∑ _c ∈ UL, 8 := by simp [mul_comm]
        _ ≤ _ := sum_le_sum fun c hc => hall8L c hc
    have h2 : 7 * (ctx.Light \ UL).card ≤ ∑ cL ∈ ctx.Light \ UL, ctx.W cL := by
      calc _ = ∑ _c ∈ ctx.Light \ UL, 7 := by simp [mul_comm]
        _ ≤ _ := sum_le_sum fun c hc => hK0 c (mem_sdiff.mp hc).1 (fun hU => (mem_sdiff.mp hc).2 (mem_inter.mpr ⟨hU, (mem_sdiff.mp hc).1⟩))
    have hcs : UL.card + (ctx.Light \ UL).card = 3 := by rw [card_sdiff_of_subset hUL_sub, hL3]; have := card_le_card hUL_sub; omega
    omega
  -- Split on UL.card = 1 vs UL.card = 2!
  by_cases hUL1 : UL.card = 1
  · have hUL_eq : UL = {c0} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hc0UL) (by rw [card_singleton, hUL1])).symm
    have hLer2 : (ctx.Light.erase c0).card = 2 := by rw [card_erase_of_mem hc0L, hL3]
    obtain ⟨c1, c2, hne12, hLer_eq⟩ := card_eq_two.mp hLer2
    have hc1m : c1 ∈ ctx.Light.erase c0 := hLer_eq.symm ▸ mem_insert_self c1 {c2}
    have hc2m : c2 ∈ ctx.Light.erase c0 := hLer_eq.symm ▸ mem_insert_of_mem (mem_singleton_self c2)
    have hc1L := mem_of_mem_erase hc1m; have hc2L := mem_of_mem_erase hc2m
    have hne10 := (mem_erase.mp hc1m).1; have hne20 := (mem_erase.mp hc2m).1
    have hc1nU : c1 ∉ U := fun hU => hne10 (mem_singleton.mp (hUL_eq ▸ mem_inter.mpr ⟨hU, hc1L⟩))
    have hc2nU : c2 ∉ U := fun hU => hne20 (mem_singleton.mp (hUL_eq ▸ mem_inter.mpr ⟨hU, hc2L⟩))
    have hW1_7 := hK0 c1 hc1L hc1nU; have hW2_7 := hK0 c2 hc2L hc2nU
    have ha0_1 : ctx.a c0 = 1 := by have := ctx.hw_ab c0; omega
    have ha12_le1 : ctx.a c1 + ctx.a c2 ≤ 1 := by
      have hsp : ∑ c : Fin 7, ctx.a c = ∑ cL ∈ ctx.Light, ctx.a cL + ∑ cH ∈ ctx.Heavy, ctx.a cH := by
        conv_lhs => rw [← huLH]; exact sum_union hdLH
      have hspL := add_sum_erase ctx.Light ctx.a hc0L; rw [hLer_eq, sum_pair hne12] at hspL
      have := ctx.hsum_a; omega
    -- At least ONE of {c1, c2} has a = 0 (w = 3, |A| >= 4)! Pick cA (w = 3, |A| >= 4) and cB (other, |A| >= 3)!
    obtain ⟨cA, cB, hcAL, hcBL, hneAB, hneA0, hneB0, hcAnU, hcBnU, hWA_ge7, hWB_ge7, hwA3⟩ :
        ∃ cA cB : Fin 7, cA ∈ ctx.Light ∧ cB ∈ ctx.Light ∧ cA ≠ cB ∧ cA ≠ c0 ∧ cB ≠ c0 ∧
          cA ∉ U ∧ cB ∉ U ∧ 7 ≤ ctx.W cA ∧ 7 ≤ ctx.W cB ∧ ctx.w cA = 3 := by
      by_cases ha1 : ctx.a c1 = 0
      · exact ⟨c1, c2, hc1L, hc2L, hne12, hne10, hne20, hc1nU, hc2nU, hW1_7, hW2_7,
          by have := ctx.hw_ab c1; have := (mem_filter.mp hc1L).2; have := ctx.hw_ge3 c1; omega⟩
      · exact ⟨c2, c1, hc2L, hc1L, hne12.symm, hne20, hne10, hc2nU, hc1nU, hW2_7, hW1_7,
          by have := ctx.hw_ab c2; have := (mem_filter.mp hc2L).2; have := ctx.hw_ge3 c2; omega⟩
    have hAA_ge4 : 4 ≤ (ctx.A cA).card := by dsimp only [W] at hWA_ge7; omega
    have hAB_ge3 : 3 ≤ (ctx.A cB).card := by have := (mem_filter.mp hcBL).2; dsimp only [W] at hWB_ge7; omega
    have hIA : 2 ≤ (ctx.A c0 ∩ ctx.A cA).card := by
      have hu := card_union_add_card_inter (ctx.A c0) (ctx.A cA)
      have hle := card_le_card (union_subset (ctx.hAsub c0) (ctx.hAsub cA)); omega
    have hIB : 1 ≤ (ctx.A c0 ∩ ctx.A cB).card := by
      have hu := card_union_add_card_inter (ctx.A c0) (ctx.A cB)
      have hle := card_le_card (union_subset (ctx.hAsub c0) (ctx.hAsub cB)); omega
    let bon : Fin 13 → ℕ := fun v => (if v ∈ ctx.F then 1 else 0) +
      (if v ∈ ctx.A cA then 1 else 0) + (if v ∈ ctx.A cB then 1 else 0) + ctx.Hbonus v c0
    have hbon_sc : ∀ v ∈ ctx.A c0, (ctx.A c0).card - 2 + bon v ≤ ctx.score U c0 v := fun v hv => by
      have hms := ctx.master_score hc0U hv
      have hsav : (if v ∈ ctx.A cA then 1 else 0) + (if v ∈ ctx.A cB then 1 else 0) ≤ ctx.saved U v := by
        dsimp only [saved]
        have hsub : ({cA, cB} : Finset (Fin 7)).filter (fun c => v ∈ ctx.A c) ⊆ univ.filter fun c => c ∉ U ∧ v ∈ ctx.A c := fun c hc => by
          rcases mem_insert.mp (mem_filter.mp hc).1 with rfl | h'
          · exact mem_filter.mpr ⟨mem_univ _, hcAnU, (mem_filter.mp hc).2⟩
          · rcases mem_singleton.mp h' with rfl; exact mem_filter.mpr ⟨mem_univ _, hcBnU, (mem_filter.mp hc).2⟩
        have hc := card_le_card hsub; rw [filter_insert, filter_singleton] at hc
        split_ifs at hc ⊢ <;> simp_all [hneAB] <;> omega
      dsimp only [bon]; omega
    have h2pos : 2 ≤ ((ctx.A c0).filter fun v => 1 ≤ bon v).card := by
      refine hIA.trans (card_le_card fun v hv => mem_filter.mpr ⟨(mem_inter.mp hv).1, ?_⟩)
      dsimp only [bon]; rw [if_pos (mem_inter.mp hv).2]; omega
    have hsum_bon : ∑ v ∈ ctx.A c0, bon v = (ctx.A c0 ∩ ctx.F).card + (ctx.A c0 ∩ ctx.A cA).card +
        (ctx.A c0 ∩ ctx.A cB).card + ∑ v ∈ ctx.A c0, ctx.Hbonus v c0 := by
      dsimp only [bon]; rw [sum_add_distrib, sum_add_distrib, sum_add_distrib,
        sum_boole, sum_boole, sum_boole, Nat.cast_id, Nat.cast_id, Nat.cast_id]
      rfl
    by_cases hge5 : 5 ≤ ∑ v ∈ ctx.A c0, bon v
    · exact ctx.P6_kill_of_sum_bon hno hc0U hW0_8 bon hbon_sc (by omega) h2pos
    -- Note W cA + W cB <= 15 (since Hsum >= 27, HA >= 1, W c0 = 8, sumW <= 51)!
    have hWAB_le15 : ctx.W cA + ctx.W cB ≤ 15 := by
      have hspL := add_sum_erase ctx.Light ctx.W hc0L; rw [hLer_eq, sum_pair hne12] at hspL
      have hpair : ctx.W cA + ctx.W cB = ctx.W c1 + ctx.W c2 := by
        have h1 : cA ∈ ctx.Light.erase c0 := mem_erase.mpr ⟨hneA0, hcAL⟩
        have h2 : cB ∈ ctx.Light.erase c0 := mem_erase.mpr ⟨hneB0, hcBL⟩
        rw [hLer_eq] at h1 h2
        rcases mem_insert.mp h1 with rfl | h1'; rcases mem_insert.mp h2 with hEq | h2'
        · exact absurd hEq.symm hneAB
        · rw [mem_singleton.mp h2']
        · rcases mem_singleton.mp h1' with rfl; rcases mem_insert.mp h2 with rfl | h2'
          · exact add_comm _ _
          · exact absurd (mem_singleton.mp h2').symm hneAB
      omega
    -- Split on |A c0 ∩ F| = 0 vs = 1!
    by_cases hAF0 : (ctx.A c0 ∩ ctx.F).card = 0
    · have hdisjF : Disjoint (ctx.A c0) ctx.F := disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp hAF0)
      have hF_eq : ctx.F = ctx.P \ ctx.A c0 :=
        eq_of_subset_of_card_le (subset_sdiff.mpr ⟨ctx.hFsub, hdisjF.symm⟩)
          (by rw [card_sdiff_of_subset (ctx.hAsub c0), hP6, hA0_4]; omega)
      -- At least one of cA, cB has W = 7 AND |A ∩ F| >= 1!
      by_cases hWA7 : ctx.W cA = 7
      · have hAA4 : (ctx.A cA).card = 4 := by dsimp only [W] at hWA7; omega
        have hIA_le3 : (ctx.A c0 ∩ ctx.A cA).card ≤ 3 := by omega
        have hAAF_pos : 1 ≤ (ctx.A cA ∩ ctx.F).card := by
          have hsp := card_sdiff_add_card_inter (ctx.A cA) (ctx.A c0); rw [inter_comm] at hsp
          have hEq : ctx.A cA ∩ ctx.F = ctx.A cA \ ctx.A c0 := by
            rw [hF_eq]; ext v; simp only [mem_inter, mem_sdiff]; exact ⟨fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, ctx.hAsub cA h1, h2⟩⟩
          rw [hEq]; omega
        have hcov_A := ctx.P6_moveNF_F_le hc0L hcAL hW0_8 hWA7 (by omega)
        obtain ⟨v, hvm⟩ := card_pos.mp hIB
        have hv0 := (mem_inter.mp hvm).1; have hvB := (mem_inter.mp hvm).2
        have hvnF : v ∉ ctx.F := fun hf => disjoint_left.mp hdisjF hv0 hf
        have hbon_v2 : 2 ≤ bon v := by
          rcases mem_union.mp (hcov_A (mem_sdiff.mpr ⟨hv0, hvnF⟩)) with hS | hA
          · have := ctx.P6_Hbonus_of_SL hneA0 hcAL hS; dsimp only [bon]; rw [if_pos hvB]; omega
          · dsimp only [bon]; rw [if_pos hA, if_pos hvB]; omega
        obtain ⟨v2, hv2m⟩ := card_pos.mp (by
          by_cases hvmA : v ∈ ctx.A c0 ∩ ctx.A cA
          · rw [card_erase_of_mem hvmA]; omega
          · rw [erase_eq_of_notMem hvmA]; omega : 0 < ((ctx.A c0 ∩ ctx.A cA).erase v).card)
        have hv2_0 := (mem_inter.mp (mem_of_mem_erase hv2m)).1; have hv2_A := (mem_inter.mp (mem_of_mem_erase hv2m)).2
        exact ctx.P6_W8_no_2good hno hc0U hW0_8 hv0 hv2_0 (mem_erase.mp hv2m).1.symm
          (by have := hbon_sc v hv0; omega) (by have := hbon_sc v2 hv2_0; dsimp only [bon] at this; rw [if_pos hv2_A] at this; omega)
      · -- W cA = 8 (|A cA| = 5 => |A c0 ∩ A cA| >= 3), W cB = 7 (|A c0 ∩ A cB| = 1 => |A cB ∩ F| >= 2 > 0 => moveNF(c0 -> cB)!)
        have hWA8 : ctx.W cA = 8 := by omega
        have hWB7 : ctx.W cB = 7 := by omega
        have hAA5 : (ctx.A cA).card = 5 := by dsimp only [W] at hWA8; omega
        have hIA3 : 3 ≤ (ctx.A c0 ∩ ctx.A cA).card := by
          have hu := card_union_add_card_inter (ctx.A c0) (ctx.A cA)
          have hle := card_le_card (union_subset (ctx.hAsub c0) (ctx.hAsub cA)); omega
        have hIB1 : (ctx.A c0 ∩ ctx.A cB).card = 1 := by omega
        have hABF_pos : 1 ≤ (ctx.A cB ∩ ctx.F).card := by
          have hsp := card_sdiff_add_card_inter (ctx.A cB) (ctx.A c0); rw [inter_comm] at hsp
          have hEq : ctx.A cB ∩ ctx.F = ctx.A cB \ ctx.A c0 := by
            rw [hF_eq]; ext v; simp only [mem_inter, mem_sdiff]; exact ⟨fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, ctx.hAsub cB h1, h2⟩⟩
          rw [hEq]; omega
        have hcov_B := ctx.P6_moveNF_F_le hc0L hcBL hW0_8 hWB7 (by omega)
        obtain ⟨v, hvm⟩ := card_pos.mp (by omega : 0 < (ctx.A c0 ∩ ctx.A cA).card)
        have hv0 := (mem_inter.mp hvm).1; have hvA := (mem_inter.mp hvm).2
        have hvnF : v ∉ ctx.F := fun hf => disjoint_left.mp hdisjF hv0 hf
        have hbon_v2 : 2 ≤ bon v := by
          rcases mem_union.mp (hcov_B (mem_sdiff.mpr ⟨hv0, hvnF⟩)) with hS | hA
          · have := ctx.P6_Hbonus_of_SL hneB0 hcBL hS; dsimp only [bon]; rw [if_pos hvA]; omega
          · dsimp only [bon]; rw [if_pos hvA, if_pos hA]; omega
        obtain ⟨v2, hv2m⟩ := card_pos.mp (by rw [card_erase_of_mem hvm]; omega : 0 < ((ctx.A c0 ∩ ctx.A cA).erase v).card)
        have hv2_0 := (mem_inter.mp (mem_of_mem_erase hv2m)).1; have hv2_A := (mem_inter.mp (mem_of_mem_erase hv2m)).2
        exact ctx.P6_W8_no_2good hno hc0U hW0_8 hv0 hv2_0 (mem_erase.mp hv2m).1.symm
          (by have := hbon_sc v hv0; omega) (by have := hbon_sc v2 hv2_0; dsimp only [bon] at this; rw [if_pos hv2_A] at this; omega)
    · -- |A c0 ∩ F| = 1, |A c0 ∩ A cA| = 2 (so |A cA| = 4, W cA = 7), |A c0 ∩ A cB| = 1 (so |A cB| = 3, W cB = 7, w cB = 4), ∑ Hbonus = 0!
      have hAF_1 : (ctx.A c0 ∩ ctx.F).card = 1 := by omega
      have hIA_2 : (ctx.A c0 ∩ ctx.A cA).card = 2 := by omega
      have hIB_1 : (ctx.A c0 ∩ ctx.A cB).card = 1 := by omega
      have hHb0 : ∀ v ∈ ctx.A c0, ctx.Hbonus v c0 = 0 := fun v hv => by
        have hsum0 : ∑ x ∈ ctx.A c0, ctx.Hbonus x c0 = 0 := by omega
        have := single_le_sum (s := ctx.A c0) (f := fun x => ctx.Hbonus x c0) (fun _ _ => Nat.zero_le _) hv; omega
      have hAA4 : (ctx.A cA).card = 4 := by
        have hu := card_union_add_card_inter (ctx.A c0) (ctx.A cA)
        have hle := card_le_card (union_subset (ctx.hAsub c0) (ctx.hAsub cA)); omega
      have hAB3 : (ctx.A cB).card = 3 := by
        have hu := card_union_add_card_inter (ctx.A c0) (ctx.A cB)
        have hle := card_le_card (union_subset (ctx.hAsub c0) (ctx.hAsub cB)); omega
      have hWA7 : ctx.W cA = 7 := by dsimp only [W]; omega
      have hwB4 : ctx.w cB = 4 := by have := (mem_filter.mp hcBL).2; dsimp only [W] at hWB_ge7; omega
      have hPmA_subA : ctx.P \ ctx.A c0 ⊆ ctx.A cA := by
        have hsub : ctx.A cA \ ctx.A c0 ⊆ ctx.P \ ctx.A c0 := sdiff_subset_sdiff (ctx.hAsub cA) Subset.rfl
        have hc : (ctx.A cA \ ctx.A c0).card = 2 := by
          have := card_sdiff_add_card_inter (ctx.A cA) (ctx.A c0); rw [inter_comm] at this; omega
        rw [← eq_of_subset_of_card_le hsub (by rw [card_sdiff_of_subset (ctx.hAsub c0), hP6, hA0_4, hc])]; exact sdiff_subset
      have hPmA_subB : ctx.P \ ctx.A c0 ⊆ ctx.A cB := by
        have hsub : ctx.A cB \ ctx.A c0 ⊆ ctx.P \ ctx.A c0 := sdiff_subset_sdiff (ctx.hAsub cB) Subset.rfl
        have hc : (ctx.A cB \ ctx.A c0).card = 2 := by
          have := card_sdiff_add_card_inter (ctx.A cB) (ctx.A c0); rw [inter_comm] at this; omega
        rw [← eq_of_subset_of_card_le hsub (by rw [card_sdiff_of_subset (ctx.hAsub c0), hP6, hA0_4, hc])]; exact sdiff_subset
      by_cases hF3 : 3 ≤ ctx.F.card
      · have hAAF_2 : 2 ≤ (ctx.A cA ∩ ctx.F).card := by
          have hsub : ctx.F \ ctx.A c0 ⊆ ctx.A cA ∩ ctx.F := fun f hf =>
            mem_inter.mpr ⟨hPmA_subA (mem_sdiff.mpr ⟨ctx.hFsub (mem_sdiff.mp hf).1, (mem_sdiff.mp hf).2⟩), (mem_sdiff.mp hf).1⟩
          have hc : 2 ≤ (ctx.F \ ctx.A c0).card := by
            have := card_sdiff_add_card_inter ctx.F (ctx.A c0); rw [inter_comm] at this; omega
          exact hc.trans (card_le_card hsub)
        have hcov_A := ctx.P6_moveNF_F_le hc0L hcAL hW0_8 hWA7 (by omega)
        obtain ⟨v, hvm⟩ := card_pos.mp hIB
        have hv0 := (mem_inter.mp hvm).1; have hvB := (mem_inter.mp hvm).2
        have hbon_v2 : 2 ≤ bon v := by
          by_cases hvF : v ∈ ctx.F
          · dsimp only [bon]; rw [if_pos hvF, if_pos hvB]; omega
          · rcases mem_union.mp (hcov_A (mem_sdiff.mpr ⟨hv0, hvF⟩)) with hS | hA
            · have := ctx.P6_Hbonus_of_SL hneA0 hcAL hS; dsimp only [bon]; rw [if_pos hvB]; omega
            · dsimp only [bon]; rw [if_pos hA, if_pos hvB]; omega
        obtain ⟨v2, hv2m⟩ := card_pos.mp (by
          by_cases hvmA : v ∈ ctx.A c0 ∩ ctx.A cA
          · rw [card_erase_of_mem hvmA]; omega
          · rw [erase_eq_of_notMem hvmA]; omega : 0 < ((ctx.A c0 ∩ ctx.A cA).erase v).card)
        have hv2_0 := (mem_inter.mp (mem_of_mem_erase hv2m)).1; have hv2_A := (mem_inter.mp (mem_of_mem_erase hv2m)).2
        exact ctx.P6_W8_no_2good hno hc0U hW0_8 hv0 hv2_0 (mem_erase.mp hv2m).1.symm
          (by have := hbon_sc v hv0; omega) (by have := hbon_sc v2 hv2_0; dsimp only [bon] at this; rw [if_pos hv2_A] at this; omega)
      · have hF2eq : ctx.F.card = 2 := by omega
        have hSB_1 := (ctx.P6_F2_every_4blk_hits_P hP6 hF2eq).2 cB hwB4
        obtain ⟨x, hxm⟩ := card_pos.mp (by omega : 0 < (ctx.S cB ∩ ctx.P).card)
        have hxSB := (mem_inter.mp hxm).1; have hxP := (mem_inter.mp hxm).2
        by_cases hx0 : x ∈ ctx.A c0
        · have := ctx.P6_Hbonus_of_SL hneB0 hcBL hxSB; have := hHb0 x hx0; omega
        · exact (ctx.hAval cB x (hPmA_subB (mem_sdiff.mpr ⟨hxP, hx0⟩))).1 hxSB
  · -- UL.card = 2! Then aH = 3, HA = 1, sumL = 23, W_L = (8, 8, 7), sumW = 51 => 3 <= need s!
    have hUL2 : UL.card = 2 := by change UL.card ≤ 2 at hUL_le2; omega
    have haH3eq : ∑ cH ∈ ctx.Heavy, ctx.a cH = 3 := by omega
    have hHA1 : ∑ cH ∈ ctx.Heavy, (ctx.A cH).card = 1 := by omega
    have hsumL23 : ∑ cL ∈ ctx.Light, ctx.W cL = 23 := by omega
    have hnds3 : 3 ≤ ctx.need ctx.s := ctx.P6_need_s_ge3 hP6 (by omega)
    have hL_diff1 : (ctx.Light \ UL).card = 1 := by rw [card_sdiff_of_subset hUL_sub, hL3, hUL2]
    obtain ⟨c2, hc2_eq⟩ := card_eq_one.mp hL_diff1
    have hc2m : c2 ∈ ctx.Light \ UL := hc2_eq.symm ▸ mem_singleton_self c2
    have hc2L : c2 ∈ ctx.Light := (mem_sdiff.mp hc2m).1
    have hc2nU : c2 ∉ U := fun hU => (mem_sdiff.mp hc2m).2 (mem_inter.mpr ⟨hU, hc2L⟩)
    have hne20 : c2 ≠ c0 := fun h => hc2nU (h ▸ hc0U)
    have hUL_er1 : (UL.erase c0).card = 1 := by rw [card_erase_of_mem hc0UL, hUL2]
    obtain ⟨c1, hc1_eq⟩ := card_eq_one.mp hUL_er1
    have hc1m : c1 ∈ UL.erase c0 := hc1_eq.symm ▸ mem_singleton_self c1
    have hne10 : c1 ≠ c0 := (mem_erase.mp hc1m).1
    have hc1U : c1 ∈ U := (mem_inter.mp (mem_of_mem_erase hc1m)).1
    have hc1L : c1 ∈ ctx.Light := (mem_inter.mp (mem_of_mem_erase hc1m)).2
    have hne21 : c2 ≠ c1 := fun h => hc2nU (h ▸ hc1U)
    have hL_eq : ctx.Light = {c0, c1, c2} := by
      have hsub : ({c0, c1, c2} : Finset (Fin 7)) ⊆ ctx.Light := by
        intro c hc; rcases mem_insert.mp hc with rfl | h'; exact hc0L
        rcases mem_insert.mp h' with rfl | h''; exact hc1L; rw [mem_singleton.mp h'']; exact hc2L
      refine (eq_of_subset_of_card_le hsub ?_).symm
      rw [card_insert_of_notMem (by simp [hne10.symm, hne20.symm]), card_pair hne21.symm, hL3]
    have hW1_8 : ctx.W c1 = 8 := by
      have h1 := hall8L c1 (mem_of_mem_erase hc1m); have h2 := hK0 c2 hc2L hc2nU
      rw [hL_eq, sum_insert (by simp [hne10.symm, hne20.symm]), sum_pair hne21.symm] at hsumL23; omega
    have hW2_7 : ctx.W c2 = 7 := by
      have h1 := hall8L c1 (mem_of_mem_erase hc1m); have h2 := hK0 c2 hc2L hc2nU
      rw [hL_eq, sum_insert (by simp [hne10.symm, hne20.symm]), sum_pair hne21.symm] at hsumL23; omega
    -- If w c1 = 3, apply P6_K0_H4_wc0_eq3 to c1!
    have hw1_4 : ctx.w c1 = 4 := by
      by_contra hne4
      have hw1_3 : ctx.w c1 = 3 := by have := (mem_filter.mp hc1L).2; have := ctx.hw_ge3 c1; omega
      exact ctx.P6_K0_H4_wc0_eq3 hUsub hP6 hno hall8L hc1U hc1L hW1_8 hK0 hH4 hL3 hUL_le2 hw1_3
    -- Since aH = 3 and a c0 = 1, a c1 = 1 => a c2 = 0 => w c2 = 3, |A c2| = 4!
    have hw2_3 : ctx.w c2 = 3 := by
      have hsp : ∑ c : Fin 7, ctx.a c = ∑ cL ∈ ctx.Light, ctx.a cL + ∑ cH ∈ ctx.Heavy, ctx.a cH := by
        conv_lhs => rw [← huLH]; exact sum_union hdLH
      rw [hL_eq, sum_insert (by simp [hne10.symm, hne20.symm]), sum_pair hne21.symm] at hsp
      have ha0 : ctx.a c0 = 1 := by have := ctx.hw_ab c0; omega
      have ha1 : ctx.a c1 = 1 := by have := ctx.hw_ab c1; omega
      have := ctx.hsum_a; have := ctx.hw_ab c2; have := (mem_filter.mp hc2L).2; have := ctx.hw_ge3 c2; omega
    have hA1_4 : (ctx.A c1).card = 4 := by dsimp only [W] at hW1_8; omega
    have hA2_4 : (ctx.A c2).card = 4 := by dsimp only [W] at hW2_7; omega
    have hI02 : 2 ≤ (ctx.A c0 ∩ ctx.A c2).card := by
      have hu := card_union_add_card_inter (ctx.A c0) (ctx.A c2)
      have hle := card_le_card (union_subset (ctx.hAsub c0) (ctx.hAsub c2)); omega
    have hI12 : 2 ≤ (ctx.A c1 ∩ ctx.A c2).card := by
      have hu := card_union_add_card_inter (ctx.A c1) (ctx.A c2)
      have hle := card_le_card (union_subset (ctx.hAsub c1) (ctx.hAsub c2)); omega
    have hsn02 : ¬ (ctx.s ∈ ctx.A c0 ∧ ctx.s ∈ ctx.A c2) := fun ⟨hs0, hs2⟩ => by
      obtain ⟨v2, hv2m⟩ := card_pos.mp (by rw [card_erase_of_mem (mem_inter.mpr ⟨hs0, hs2⟩)]; omega :
        0 < ((ctx.A c0 ∩ ctx.A c2).erase ctx.s).card)
      have hv2_0 := (mem_inter.mp (mem_of_mem_erase hv2m)).1; have hv2_2 := (mem_inter.mp (mem_of_mem_erase hv2m)).2
      have hsav_s : 1 ≤ ctx.saved U ctx.s := card_pos.mpr ⟨c2, mem_filter.mpr ⟨mem_univ c2, hc2nU, hs2⟩⟩
      have hsav_2 : 1 ≤ ctx.saved U v2 := card_pos.mpr ⟨c2, mem_filter.mpr ⟨mem_univ c2, hc2nU, hv2_2⟩⟩
      have hms_s := ctx.master_score hc0U hs0; rw [if_pos ctx.hsF] at hms_s
      have hms_2 := ctx.master_score hc0U hv2_0
      exact ctx.P6_W8_no_2good hno hc0U hW0_8 hs0 hv2_0 (mem_erase.mp hv2m).1.symm (by omega) (by omega)
    have hsn12 : ¬ (ctx.s ∈ ctx.A c1 ∧ ctx.s ∈ ctx.A c2) := fun ⟨hs1, hs2⟩ => by
      obtain ⟨v2, hv2m⟩ := card_pos.mp (by rw [card_erase_of_mem (mem_inter.mpr ⟨hs1, hs2⟩)]; omega :
        0 < ((ctx.A c1 ∩ ctx.A c2).erase ctx.s).card)
      have hv2_1 := (mem_inter.mp (mem_of_mem_erase hv2m)).1; have hv2_2 := (mem_inter.mp (mem_of_mem_erase hv2m)).2
      have hsav_s : 1 ≤ ctx.saved U ctx.s := card_pos.mpr ⟨c2, mem_filter.mpr ⟨mem_univ c2, hc2nU, hs2⟩⟩
      have hsav_2 : 1 ≤ ctx.saved U v2 := card_pos.mpr ⟨c2, mem_filter.mpr ⟨mem_univ c2, hc2nU, hv2_2⟩⟩
      have hms_s := ctx.master_score hc1U hs1; rw [if_pos ctx.hsF] at hms_s
      have hms_2 := ctx.master_score hc1U hv2_1
      exact ctx.P6_W8_no_2good hno hc1U hW1_8 hs1 hv2_1 (mem_erase.mp hv2m).1.symm (by omega) (by omega)
    -- Find unique cH1 ∈ Heavy with |A cH1| = 1!
    obtain ⟨cH1, hcH1H, hAH1_pos⟩ : ∃ cH1 ∈ ctx.Heavy, 1 ≤ (ctx.A cH1).card := by
      by_contra h0; push Not at h0
      have : ∑ cH ∈ ctx.Heavy, (ctx.A cH).card = 0 := sum_eq_zero fun c hc => by have := h0 c hc; omega
      omega
    have hAH1_1 : (ctx.A cH1).card = 1 := by
      have := single_le_sum (s := ctx.Heavy) (f := fun x => (ctx.A x).card) (fun _ _ => Nat.zero_le _) hcH1H; omega
    have hotherH0 : ∀ cH ∈ ctx.Heavy, cH ≠ cH1 → ctx.A cH = ∅ := fun cH hcH hne => by
      rw [← card_eq_zero]
      have hsp := add_sum_erase ctx.Heavy (fun x => (ctx.A x).card) hcH1H
      have := single_le_sum (s := ctx.Heavy.erase cH1) (f := fun x => (ctx.A x).card) (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨hne, hcH⟩)
      omega
    -- Since need s >= 3 and s cannot be in both c0 & c2 nor both c1 & c2: s ∉ A c2 AND s ∈ A c0 ∩ A c1 ∩ A cH1!
    have hs_n2 : ctx.s ∉ ctx.A c2 := fun hs2 => by
      have hsn0 : ctx.s ∉ ctx.A c0 := fun h => hsn02 ⟨h, hs2⟩
      have hsn1 : ctx.s ∉ ctx.A c1 := fun h => hsn12 ⟨h, hs2⟩
      have hsub : univ.filter (fun c => ctx.s ∈ ctx.A c) ⊆ {c2, cH1} := fun c hc => by
        rcases ctx.hw_split c with h4 | h6
        · have hcL : c ∈ ctx.Light := mem_filter.mpr ⟨mem_univ c, h4⟩; rw [hL_eq] at hcL
          rcases mem_insert.mp hcL with rfl | h'; exact absurd (mem_filter.mp hc).2 hsn0
          rcases mem_insert.mp h' with rfl | h''; exact absurd (mem_filter.mp hc).2 hsn1
          rw [mem_singleton.mp h'']; exact mem_insert_self _ _
        · by_cases hEq : c = cH1
          · rw [hEq]; exact mem_insert_of_mem (mem_singleton_self _)
          · exfalso; have hmA := (mem_filter.mp hc).2; rw [hotherH0 c (mem_filter.mpr ⟨mem_univ c, h6⟩) hEq] at hmA; exact notMem_empty _ hmA
      have hc := (card_le_card hsub).trans (card_le_two); rw [ctx.hAdeg ctx.s (ctx.hFsub ctx.hsF)] at hc; omega
    have hs_in : ctx.s ∈ ctx.A c0 ∧ ctx.s ∈ ctx.A c1 ∧ ctx.s ∈ ctx.A cH1 := by
      have hsub : univ.filter (fun c => ctx.s ∈ ctx.A c) ⊆ {c0, c1, cH1} := fun c hc => by
        rcases ctx.hw_split c with h4 | h6
        · have hcL : c ∈ ctx.Light := mem_filter.mpr ⟨mem_univ c, h4⟩; rw [hL_eq] at hcL
          rcases mem_insert.mp hcL with rfl | h'; exact mem_insert_self _ _
          rcases mem_insert.mp h' with rfl | h''; exact mem_insert_of_mem (mem_insert_self _ _)
          rw [mem_singleton.mp h''] at hc; exact absurd (mem_filter.mp hc).2 hs_n2
        · by_cases hEq : c = cH1
          · rw [hEq]; exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
          · exfalso; have hmA := (mem_filter.mp hc).2; rw [hotherH0 c (mem_filter.mpr ⟨mem_univ c, h6⟩) hEq] at hmA; exact notMem_empty _ hmA
      have hne0H : c0 ≠ cH1 := fun h => disjoint_left.mp hdLH hc0L (h ▸ hcH1H)
      have hne1H : c1 ≠ cH1 := fun h => disjoint_left.mp hdLH hc1L (h ▸ hcH1H)
      have hEq : univ.filter (fun c => ctx.s ∈ ctx.A c) = {c0, c1, cH1} :=
        eq_of_subset_of_card_le hsub (by
          rw [ctx.hAdeg ctx.s (ctx.hFsub ctx.hsF), card_insert_of_notMem (by simp [hne10.symm, hne0H]), card_pair hne1H]; omega)
      exact ⟨(mem_filter.mp (show c0 ∈ univ.filter (fun c => ctx.s ∈ ctx.A c) by rw [hEq]; exact mem_insert_self c0 {c1, cH1})).2,
        (mem_filter.mp (show c1 ∈ univ.filter (fun c => ctx.s ∈ ctx.A c) by rw [hEq]; exact mem_insert_of_mem (mem_insert_self c1 {cH1}))).2,
        (mem_filter.mp (show cH1 ∈ univ.filter (fun c => ctx.s ∈ ctx.A c) by rw [hEq]; exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self cH1)))).2⟩
    by_cases hcH1U : cH1 ∈ U
    · have hAH1_sing : ctx.A cH1 = {ctx.s} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hs_in.2.2) (by rw [card_singleton, hAH1_1])).symm
      have hwH1_ge6 : 6 ≤ ctx.w cH1 := (mem_filter.mp hcH1H).2
      have hwH1_le8 := (hHchar cH1 hcH1H).2.2
      have hsc_ge1 : 1 ≤ ctx.score U cH1 ctx.s := by
        have hms := ctx.master_score hcH1U hs_in.2.2; rw [if_pos ctx.hsF] at hms
        by_cases hw6 : ctx.w cH1 = 6; omega
        by_cases hw7 : ctx.w cH1 = 7
        · have hbon1 : 1 ≤ ctx.Hbonus ctx.s cH1 + ctx.saved U ctx.s := by
            by_cases hsS2 : ctx.s ∈ ctx.S c2
            · have := ctx.P6_Hbonus_of_SL (c0 := cH1) (fun h => disjoint_left.mp hdLH (h ▸ hc2L) hcH1H) hc2L hsS2; omega
            · exfalso
              have hav := ctx.avail_light_ge2 (ctx.hFsub ctx.hsF) (mem_filter.mp hc2L).2 hsS2
              have hm := ctx.moveH hs_in.2.2 hsS2 hs_n2 (by omega) hwH1_ge6 (mem_filter.mp hc2L).2
              dsimp only [W] at hm hW2_7; omega
          omega
        · exfalso
          have haH1_2 : ctx.a cH1 = 2 := by have := (hHchar cH1 hcH1H).2.1; omega
          have hsum_er : ∑ c ∈ ctx.Heavy.erase cH1, ctx.a c = 1 := by have := add_sum_erase ctx.Heavy ctx.a hcH1H; omega
          have h2w6 : 2 ≤ (ctx.Heavy.filter fun c => ctx.w c = 6 ∧ ctx.A c = ∅).card := by
            have hsub : (ctx.Heavy.erase cH1).filter (fun c => ctx.a c = 0) ⊆
                ctx.Heavy.filter fun c => ctx.w c = 6 ∧ ctx.A c = ∅ := fun c hc => by
              have hcH := mem_of_mem_erase (mem_filter.mp hc).1; have hne := (mem_erase.mp (mem_filter.mp hc).1).1
              exact mem_filter.mpr ⟨hcH, by have := (hHchar c hcH).2.1; have := (mem_filter.mp hc).2; omega, hotherH0 c hcH hne⟩
            have hge2 : 2 ≤ ((ctx.Heavy.erase cH1).filter fun c => ctx.a c = 0).card := by
              have h1 : ((ctx.Heavy.erase cH1).filter fun c => 1 ≤ ctx.a c).card ≤ 1 := by
                calc _ = ∑ _c ∈ (ctx.Heavy.erase cH1).filter (fun c => 1 ≤ ctx.a c), 1 := by simp
                  _ ≤ ∑ c ∈ (ctx.Heavy.erase cH1).filter (fun c => 1 ≤ ctx.a c), ctx.a c := sum_le_sum fun c hc => (mem_filter.mp hc).2
                  _ ≤ ∑ c ∈ ctx.Heavy.erase cH1, ctx.a c := sum_le_sum_of_subset (filter_subset _ _)
                  _ = 1 := hsum_er
              have hu : ((ctx.Heavy.erase cH1).filter fun c => ctx.a c = 0) ∪
                  ((ctx.Heavy.erase cH1).filter fun c => 1 ≤ ctx.a c) = ctx.Heavy.erase cH1 := by
                ext c; simp only [mem_union, mem_filter]; constructor
                · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
                · intro h; by_cases h0 : ctx.a c = 0; exact Or.inl ⟨h, h0⟩; exact Or.inr ⟨h, by omega⟩
              have hd : Disjoint ((ctx.Heavy.erase cH1).filter fun c => ctx.a c = 0)
                  ((ctx.Heavy.erase cH1).filter fun c => 1 ≤ ctx.a c) :=
                disjoint_left.mpr fun c h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
              have hsp := card_union_of_disjoint hd; rw [hu, card_erase_of_mem hcH1H, hH4] at hsp; omega
            exact hge2.trans (card_le_card hsub)
          exact ctx.no_two_empty_w6_of_A3 hP4 (c0 := c0) (by omega) (by omega) h2w6
      refine hno cH1 hcH1U (Or.inl fun b => ?_)
      by_cases hb0 : b = 0
      · subst hb0; rw [hAH1_sing]; exact Nat.le_zero.mpr (card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun v hv => by have hEq := mem_singleton.mp (mem_filter.mp hv).1; subst hEq; have := (mem_filter.mp hv).2; omega))
      · exact (card_le_card (filter_subset _ _)).trans (by omega)
    · -- cH1 ∉ U => saved U s >= 1 => score U c0 s >= 4 AND |A c0 ∩ A c2| >= 2 gives v2 != s with score >= 3!
      have hsav_s : 1 ≤ ctx.saved U ctx.s := card_pos.mpr ⟨cH1, mem_filter.mpr ⟨mem_univ cH1, hcH1U, hs_in.2.2⟩⟩
      obtain ⟨v2, hv2m⟩ := card_pos.mp (by omega : 0 < (ctx.A c0 ∩ ctx.A c2).card)
      have hv2_0 := (mem_inter.mp hv2m).1; have hv2_2 := (mem_inter.mp hv2m).2
      have hne : ctx.s ≠ v2 := fun h => hs_n2 (h ▸ hv2_2)
      have hsav_2 : 1 ≤ ctx.saved U v2 := card_pos.mpr ⟨c2, mem_filter.mpr ⟨mem_univ c2, hc2nU, hv2_2⟩⟩
      have hms_s := ctx.master_score hc0U hs_in.1; rw [if_pos ctx.hsF] at hms_s
      have hms_2 := ctx.master_score hc0U hv2_0
      exact ctx.P6_W8_no_2good hno hc0U hW0_8 hs_in.1 hv2_0 hne (by omega) (by omega)

-- ============================================================================
-- Branch 3e: Heavy.card = 4, UL.card = 1, w c0 = 4, ∑_H |A| >= 1, aH = 2
-- ============================================================================
set_option maxHeartbeats 1200000 in
lemma P6_K0_H4_HA_pos_aH2_UL1 (ctx : CtxH2) {U : Finset (Fin 7)} (hUsub : U ⊆ ctx.Active)
    (hP6 : ctx.P.card = 6) (hno : ∀ c ∈ U, ¬ ctx.CanLast U c)
    {c0 : Fin 7} (hc0U : c0 ∈ U) (hc0L : c0 ∈ ctx.Light) (hW0_8 : ctx.W c0 = 8)
    (hK0 : ∀ c ∈ ctx.Light, c ∉ U → 7 ≤ ctx.W c)
    (hH4 : ctx.Heavy.card = 4) (hL3 : ctx.Light.card = 3)
    (hUL1 : (U ∩ ctx.Light).card = 1) (hw0_4 : ctx.w c0 = 4)
    (hHA_pos : 1 ≤ ∑ cH ∈ ctx.Heavy, (ctx.A cH).card)
    (haH2 : ∑ cH ∈ ctx.Heavy, ctx.a cH = 2) : False := by
  have hP4 : 4 ≤ ctx.P.card := by omega
  have hF2 : 2 ≤ ctx.F.card := ctx.hF_ge2 hP4
  have hsum51 : ∑ c : Fin 7, ctx.W c ≤ 51 := ctx.sumW_P5 (by omega)
  have hA0_4 : (ctx.A c0).card = 4 := by dsimp only [W] at hW0_8; omega
  obtain ⟨_, _, _, hH4_f⟩ := ctx.heavy_profile_6
  obtain ⟨hHsum, _, hHchar⟩ := hH4_f hH4
  have huLH : ctx.Light ∪ ctx.Heavy = univ := by
    ext c; simp only [Light, Heavy, mem_union, mem_filter, mem_univ, true_and, iff_true]; exact ctx.hw_split c
  have hdLH : Disjoint ctx.Light ctx.Heavy := disjoint_left.mpr fun c h1 h2 => by
    have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hsum_all : ∑ c : Fin 7, ctx.W c = ∑ cL ∈ ctx.Light, ctx.W cL + ∑ cH ∈ ctx.Heavy, ctx.w cH + ∑ cH ∈ ctx.Heavy, (ctx.A cH).card := by
    have h1 : ∑ c : Fin 7, ctx.W c = ∑ cL ∈ ctx.Light, ctx.W cL + ∑ cH ∈ ctx.Heavy, ctx.W cH := by
      conv_lhs => rw [← huLH]; exact sum_union hdLH
    have h2 : ∑ cH ∈ ctx.Heavy, ctx.W cH = ∑ cH ∈ ctx.Heavy, ctx.w cH + ∑ cH ∈ ctx.Heavy, (ctx.A cH).card := by
      dsimp only [W]; exact sum_add_distrib
    omega
  -- All 3 Light colors have a = 1, w = 4!
  have hall_L_w4 : ∀ cL ∈ ctx.Light, ctx.a cL = 1 ∧ ctx.w cL = 4 := by
    have hsum_aL : ∑ cL ∈ ctx.Light, ctx.a cL = 3 := by
      have hsp : ∑ c : Fin 7, ctx.a c = ∑ cL ∈ ctx.Light, ctx.a cL + ∑ cH ∈ ctx.Heavy, ctx.a cH := by
        conv_lhs => rw [← huLH]; exact sum_union hdLH
      have := ctx.hsum_a; omega
    have ha_le1 : ∀ cL ∈ ctx.Light, ctx.a cL ≤ 1 := fun cL hcL => by
      have := (mem_filter.mp hcL).2; have := ctx.hw_ab cL; omega
    intro cL hcL
    have ha1 : ctx.a cL = 1 := by
      by_contra hne; have ha0 : ctx.a cL = 0 := by have := ha_le1 cL hcL; omega
      have hsp := add_sum_erase ctx.Light ctx.a hcL
      have hrest : ∑ x ∈ ctx.Light.erase cL, ctx.a x ≤ 2 := by
        calc _ ≤ ∑ _x ∈ ctx.Light.erase cL, 1 := sum_le_sum fun x hx => ha_le1 x (mem_of_mem_erase hx)
          _ = 2 := by rw [sum_const, smul_eq_mul, mul_one, card_erase_of_mem hcL, hL3]
      omega
    exact ⟨ha1, by have := ctx.hw_ab cL; have := (mem_filter.mp hcL).2; omega⟩
  let UL := U ∩ ctx.Light
  have hc0UL : c0 ∈ UL := mem_inter.mpr ⟨hc0U, hc0L⟩
  have hUL_eq : UL = {c0} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hc0UL) (by rw [card_singleton, hUL1])).symm
  have hLer2 : (ctx.Light.erase c0).card = 2 := by rw [card_erase_of_mem hc0L, hL3]
  obtain ⟨c1, c2, hne12, hLer_eq⟩ := card_eq_two.mp hLer2
  have hc1m : c1 ∈ ctx.Light.erase c0 := hLer_eq.symm ▸ mem_insert_self c1 {c2}
  have hc2m : c2 ∈ ctx.Light.erase c0 := hLer_eq.symm ▸ mem_insert_of_mem (mem_singleton_self c2)
  have hc1L := mem_of_mem_erase hc1m; have hc2L := mem_of_mem_erase hc2m
  have hne10 := (mem_erase.mp hc1m).1; have hne20 := (mem_erase.mp hc2m).1
  have hc1nU : c1 ∉ U := fun hU => hne10 (mem_singleton.mp (hUL_eq ▸ mem_inter.mpr ⟨hU, hc1L⟩))
  have hc2nU : c2 ∉ U := fun hU => hne20 (mem_singleton.mp (hUL_eq ▸ mem_inter.mpr ⟨hU, hc2L⟩))
  have hw1_4 := (hall_L_w4 c1 hc1L).2; have hw2_4 := (hall_L_w4 c2 hc2L).2
  have hW1_ge7 := hK0 c1 hc1L hc1nU; have hW2_ge7 := hK0 c2 hc2L hc2nU
  have hA1_ge3 : 3 ≤ (ctx.A c1).card := by dsimp only [W] at hW1_ge7; omega
  have hA2_ge3 : 3 ≤ (ctx.A c2).card := by dsimp only [W] at hW2_ge7; omega
  have hI1 : 1 ≤ (ctx.A c0 ∩ ctx.A c1).card := by
    have hu := card_union_add_card_inter (ctx.A c0) (ctx.A c1)
    have hle := card_le_card (union_subset (ctx.hAsub c0) (ctx.hAsub c1)); omega
  have hI2 : 1 ≤ (ctx.A c0 ∩ ctx.A c2).card := by
    have hu := card_union_add_card_inter (ctx.A c0) (ctx.A c2)
    have hle := card_le_card (union_subset (ctx.hAsub c0) (ctx.hAsub c2)); omega
  have hsumL_eq : ∑ cL ∈ ctx.Light, ctx.W cL = 8 + ctx.W c1 + ctx.W c2 := by
    have hsp := add_sum_erase ctx.Light ctx.W hc0L; rw [hLer_eq, sum_pair hne12, hW0_8] at hsp; omega
  have hW12_le16 : ctx.W c1 + ctx.W c2 ≤ 16 := by omega
  -- Helper: Subcase 1 — if cL ∈ {c1, c2} has W cL = 7 AND |A c0 ∩ F| < |A cL ∩ F| => instant kill!
  have hno_Flt : ∀ cA cB : Fin 7, cA ∈ ctx.Light → cB ∈ ctx.Light → cA ≠ cB → cA ≠ c0 → cB ≠ c0 →
      cA ∉ U → cB ∉ U → ctx.W cA = 7 → 3 ≤ (ctx.A cB).card →
      (ctx.A c0 ∩ ctx.F).card < (ctx.A cA ∩ ctx.F).card → False := fun cA cB hcAL hcBL hneAB hneA0 _ hcAnU hcBnU hWA7 hAB3 hFlt => by
    have hcov := ctx.P6_moveNF_F_le hc0L hcAL hW0_8 hWA7 hFlt
    have hall1 : ∀ v ∈ ctx.A c0, 1 ≤ (if v ∈ ctx.F then 1 else 0) +
        (if v ∈ ctx.A cA then 1 else 0) + (if v ∈ ctx.S cA then 1 else 0) := fun v hv => by
      by_cases hvF : v ∈ ctx.F
      · rw [if_pos hvF]; omega
      · rcases mem_union.mp (hcov (mem_sdiff.mpr ⟨hv, hvF⟩)) with hS | hA
        · rw [if_pos hS]; omega
        · rw [if_pos hA]; omega
    -- Pick v ∈ A c0 ∩ A cB (nonempty since |A c0| = 4, |A cB| >= 3, |P| = 6)!
    have hIB_pos : 1 ≤ (ctx.A c0 ∩ ctx.A cB).card := by
      have hu := card_union_add_card_inter (ctx.A c0) (ctx.A cB)
      have hle := card_le_card (union_subset (ctx.hAsub c0) (ctx.hAsub cB)); omega
    obtain ⟨v1, hv1m⟩ := card_pos.mp hIB_pos
    have hv1_0 := (mem_inter.mp hv1m).1; have hv1_B := (mem_inter.mp hv1m).2
    obtain ⟨v2, hv2e⟩ := card_pos.mp (by rw [card_erase_of_mem hv1_0, hA0_4]; omega : 0 < ((ctx.A c0).erase v1).card)
    have hv2_0 := mem_of_mem_erase hv2e
    have hsc_ge : ∀ v ∈ ctx.A c0, (ctx.A c0).card - 2 +
        ((if v ∈ ctx.F then 1 else 0) + (if v ∈ ctx.A cA then 1 else 0) + (if v ∈ ctx.A cB then 1 else 0) +
        (if v ∈ ctx.S cA then 1 else 0)) ≤ ctx.score U c0 v := fun v hv => by
      have hms := ctx.master_score hc0U hv
      have hsav : (if v ∈ ctx.A cA then 1 else 0) + (if v ∈ ctx.A cB then 1 else 0) ≤ ctx.saved U v := by
        dsimp only [saved]
        have hsub : ({cA, cB} : Finset (Fin 7)).filter (fun c => v ∈ ctx.A c) ⊆ univ.filter fun c => c ∉ U ∧ v ∈ ctx.A c := fun c hc => by
          rcases mem_insert.mp (mem_filter.mp hc).1 with rfl | h'
          · exact mem_filter.mpr ⟨mem_univ _, hcAnU, (mem_filter.mp hc).2⟩
          · rcases mem_singleton.mp h' with rfl; exact mem_filter.mpr ⟨mem_univ _, hcBnU, (mem_filter.mp hc).2⟩
        have hc := card_le_card hsub; rw [filter_insert, filter_singleton] at hc
        split_ifs at hc ⊢ <;> simp_all [hneAB] <;> omega
      have hHb : (if v ∈ ctx.S cA then 1 else 0) ≤ ctx.Hbonus v c0 := by
        split_ifs with hS; exact ctx.P6_Hbonus_of_SL hneA0 hcAL hS; omega
      omega
    have h1 := hall1 v1 hv1_0; have h2 := hall1 v2 hv2_0
    have hs1 := hsc_ge v1 hv1_0; rw [if_pos hv1_B] at hs1
    have hs2 := hsc_ge v2 hv2_0
    exact ctx.P6_W8_no_2good hno hc0U hW0_8 hv1_0 hv2_0 (mem_erase.mp hv2e).1.symm (by omega) (by omega)
  have hm1_le : ctx.W c1 = 7 → (ctx.A c1 ∩ ctx.F).card ≤ (ctx.A c0 ∩ ctx.F).card := fun h7 => by
    by_contra hgt; exact hno_Flt c1 c2 hc1L hc2L hne12 hne10 hne20 hc1nU hc2nU h7 hA2_ge3 (by omega)
  have hm2_le : ctx.W c2 = 7 → (ctx.A c2 ∩ ctx.F).card ≤ (ctx.A c0 ∩ ctx.F).card := fun h7 => by
    by_contra hgt; exact hno_Flt c2 c1 hc2L hc1L hne12.symm hne20 hne10 hc2nU hc1nU h7 hA1_ge3 (by omega)
  let bon : Fin 13 → ℕ := fun v => (if v ∈ ctx.F then 1 else 0) +
    (if v ∈ ctx.A c1 then 1 else 0) + (if v ∈ ctx.A c2 then 1 else 0) + ctx.Hbonus v c0
  have hbon_sc : ∀ v ∈ ctx.A c0, (ctx.A c0).card - 2 + bon v ≤ ctx.score U c0 v := fun v hv => by
    have hms := ctx.master_score hc0U hv
    have hsav : (if v ∈ ctx.A c1 then 1 else 0) + (if v ∈ ctx.A c2 then 1 else 0) ≤ ctx.saved U v := by
      dsimp only [saved]
      have hsub : ({c1, c2} : Finset (Fin 7)).filter (fun c => v ∈ ctx.A c) ⊆ univ.filter fun c => c ∉ U ∧ v ∈ ctx.A c := fun c hc => by
        rcases mem_insert.mp (mem_filter.mp hc).1 with rfl | h'
        · exact mem_filter.mpr ⟨mem_univ _, hc1nU, (mem_filter.mp hc).2⟩
        · rcases mem_singleton.mp h' with rfl; exact mem_filter.mpr ⟨mem_univ _, hc2nU, (mem_filter.mp hc).2⟩
      have hc := card_le_card hsub; rw [filter_insert, filter_singleton] at hc
      split_ifs at hc ⊢ <;> simp_all [hne12] <;> omega
    dsimp only [bon]; omega
  have hsum_bon : ∑ v ∈ ctx.A c0, bon v = (ctx.A c0 ∩ ctx.F).card + (ctx.A c0 ∩ ctx.A c1).card +
      (ctx.A c0 ∩ ctx.A c2).card + ∑ v ∈ ctx.A c0, ctx.Hbonus v c0 := by
    dsimp only [bon]; rw [sum_add_distrib, sum_add_distrib, sum_add_distrib,
      sum_boole, sum_boole, sum_boole, Nat.cast_id, Nat.cast_id, Nat.cast_id]
    rfl
  -- Split on m0 := |A c0 ∩ F| = 0, = 1, or >= 2!
  by_cases hm0_0 : (ctx.A c0 ∩ ctx.F).card = 0
  · have hdisjF : Disjoint (ctx.A c0) ctx.F := disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp hm0_0)
    have hF_eq : ctx.F = ctx.P \ ctx.A c0 :=
      eq_of_subset_of_card_le (subset_sdiff.mpr ⟨ctx.hFsub, hdisjF.symm⟩)
        (by rw [card_sdiff_of_subset (ctx.hAsub c0), hP6, hA0_4]; omega)
    have hsub_of_W7 : ∀ cL : Fin 7, cL ∈ ctx.Light → ctx.W cL = 7 → (ctx.A cL ∩ ctx.F).card ≤ 0 →
        3 ≤ (ctx.A c0 ∩ ctx.A cL).card := fun cL hcLL hW7 h0 => by
      have hsub : ctx.A cL ⊆ ctx.A c0 := fun v hv => by
        by_contra hn0; have hvF : v ∈ ctx.F := hF_eq.symm ▸ mem_sdiff.mpr ⟨ctx.hAsub cL hv, hn0⟩
        have : 1 ≤ (ctx.A cL ∩ ctx.F).card := card_pos.mpr ⟨v, mem_inter.mpr ⟨hv, hvF⟩⟩; omega
      rw [inter_eq_right.mpr hsub]; have := (hall_L_w4 cL hcLL).2; dsimp only [W] at hW7; omega
    have hge2_of_W8 : ∀ cL : Fin 7, cL ∈ ctx.Light → 8 ≤ ctx.W cL → 2 ≤ (ctx.A c0 ∩ ctx.A cL).card := fun cL hcLL hW8 => by
      have h4 : 4 ≤ (ctx.A cL).card := by have := (hall_L_w4 cL hcLL).2; dsimp only [W] at hW8; omega
      have hu := card_union_add_card_inter (ctx.A c0) (ctx.A cL)
      have hle := card_le_card (union_subset (ctx.hAsub c0) (ctx.hAsub cL)); omega
    have h5 : 5 ≤ (ctx.A c0 ∩ ctx.A c1).card + (ctx.A c0 ∩ ctx.A c2).card ∧
        2 ≤ ((ctx.A c0).filter fun v => 1 ≤ bon v).card := by
      by_cases h1 : ctx.W c1 = 7
      · have hI1_3 := hsub_of_W7 c1 hc1L h1 (by have := hm1_le h1; omega)
        have h2p : 2 ≤ ((ctx.A c0).filter fun v => 1 ≤ bon v).card :=
          (by omega : 2 ≤ (ctx.A c0 ∩ ctx.A c1).card).trans (card_le_card fun v hv =>
            mem_filter.mpr ⟨(mem_inter.mp hv).1, by dsimp only [bon]; rw [if_pos (mem_inter.mp hv).2]; omega⟩)
        by_cases h2 : ctx.W c2 = 7
        · have hI2_3 := hsub_of_W7 c2 hc2L h2 (by have := hm2_le h2; omega); exact ⟨by omega, h2p⟩
        · have hI2_2 := hge2_of_W8 c2 hc2L (by omega); exact ⟨by omega, h2p⟩
      · by_cases h2 : ctx.W c2 = 7
        · have hI1_2 := hge2_of_W8 c1 hc1L (by omega)
          have hI2_3 := hsub_of_W7 c2 hc2L h2 (by have := hm2_le h2; omega)
          have h2p : 2 ≤ ((ctx.A c0).filter fun v => 1 ≤ bon v).card :=
            (by omega : 2 ≤ (ctx.A c0 ∩ ctx.A c2).card).trans (card_le_card fun v hv =>
              mem_filter.mpr ⟨(mem_inter.mp hv).1, by dsimp only [bon]; rw [if_pos (mem_inter.mp hv).2]; omega⟩)
          exact ⟨by omega, h2p⟩
        · exfalso
          have hA1_4 : 4 ≤ (ctx.A c1).card := by dsimp only [W] at hW1_ge7 h1; omega
          have hA2_4 : 4 ≤ (ctx.A c2).card := by dsimp only [W] at hW2_ge7 h2; omega
          have hF2eq : ctx.F.card = 2 := by rw [hF_eq, card_sdiff_of_subset (ctx.hAsub c0), hP6, hA0_4]
          have hS1_1 := (ctx.P6_F2_every_4blk_hits_P hP6 hF2eq).2 c1 hw1_4
          have hS2_1 := (ctx.P6_F2_every_4blk_hits_P hP6 hF2eq).2 c2 hw2_4
          have hAS1_3 : 3 ≤ (ctx.A c0 ∩ ctx.A c1).card + (ctx.A c0 ∩ ctx.S c1).card := by
            have hd : Disjoint (ctx.A c1) (ctx.S c1 ∩ ctx.P) :=
              disjoint_left.mpr fun v hv1 hvS => (ctx.hAval c1 v hv1).1 (mem_inter.mp hvS).1
            have hu1 := card_union_add_card_inter (ctx.A c0) (ctx.A c1 ∪ (ctx.S c1 ∩ ctx.P))
            have hle := card_le_card (union_subset (ctx.hAsub c0) (union_subset (ctx.hAsub c1) (inter_subset_right (s₁ := ctx.S c1))))
            rw [card_union_of_disjoint hd, hS1_1, hA0_4] at hu1; rw [hP6] at hle
            have hsub : ctx.A c0 ∩ (ctx.A c1 ∪ (ctx.S c1 ∩ ctx.P)) ⊆ (ctx.A c0 ∩ ctx.A c1) ∪ (ctx.A c0 ∩ ctx.S c1) := fun v hv => by
              rcases mem_union.mp (mem_inter.mp hv).2 with hA | hS
              · exact mem_union_left _ (mem_inter.mpr ⟨(mem_inter.mp hv).1, hA⟩)
              · exact mem_union_right _ (mem_inter.mpr ⟨(mem_inter.mp hv).1, (mem_inter.mp hS).1⟩)
            have hc := (card_le_card hsub).trans (card_union_le _ _); omega
          have hAS2_3 : 3 ≤ (ctx.A c0 ∩ ctx.A c2).card + (ctx.A c0 ∩ ctx.S c2).card := by
            have hd : Disjoint (ctx.A c2) (ctx.S c2 ∩ ctx.P) :=
              disjoint_left.mpr fun v hv2 hvS => (ctx.hAval c2 v hv2).1 (mem_inter.mp hvS).1
            have hu2 := card_union_add_card_inter (ctx.A c0) (ctx.A c2 ∪ (ctx.S c2 ∩ ctx.P))
            have hle := card_le_card (union_subset (ctx.hAsub c0) (union_subset (ctx.hAsub c2) (inter_subset_right (s₁ := ctx.S c2))))
            rw [card_union_of_disjoint hd, hS2_1, hA0_4] at hu2; rw [hP6] at hle
            have hsub : ctx.A c0 ∩ (ctx.A c2 ∪ (ctx.S c2 ∩ ctx.P)) ⊆ (ctx.A c0 ∩ ctx.A c2) ∪ (ctx.A c0 ∩ ctx.S c2) := fun v hv => by
              rcases mem_union.mp (mem_inter.mp hv).2 with hA | hS
              · exact mem_union_left _ (mem_inter.mpr ⟨(mem_inter.mp hv).1, hA⟩)
              · exact mem_union_right _ (mem_inter.mpr ⟨(mem_inter.mp hv).1, (mem_inter.mp hS).1⟩)
            have hc := (card_le_card hsub).trans (card_union_le _ _); omega
          have hHb_lb : (ctx.A c0 ∩ ctx.S c1).card + (ctx.A c0 ∩ ctx.S c2).card ≤ ∑ v ∈ ctx.A c0, ctx.Hbonus v c0 := by
            have h1b : ∀ v ∈ ctx.A c0, (if v ∈ ctx.S c1 then 1 else 0) + (if v ∈ ctx.S c2 then 1 else 0) ≤ ctx.Hbonus v c0 := fun v _ => by
              have hsub : ({c1, c2} : Finset (Fin 7)).filter (fun c => v ∈ ctx.S c) ⊆
                  univ.filter fun c' : Fin 7 => c' ≠ c0 ∧ v ∈ ctx.S c' ∧
                    (ctx.w c' ≤ 4 ∨ ∃ A : ↑ctx.L3, ctx.c3 A = c' ∧ v ∈ A.1 ∧ ctx.w c0 + A.1.card < ctx.w c') := fun c hc => by
                rcases mem_insert.mp (mem_filter.mp hc).1 with rfl | h'
                · exact mem_filter.mpr ⟨mem_univ _, hne10, (mem_filter.mp hc).2, Or.inl (by omega)⟩
                · rcases mem_singleton.mp h' with rfl; exact mem_filter.mpr ⟨mem_univ _, hne20, (mem_filter.mp hc).2, Or.inl (by omega)⟩
              have hc := (card_le_card hsub).trans (ctx.Hbonus_ge_light_and_heavy v c0)
              rw [filter_insert, filter_singleton] at hc; split_ifs at hc ⊢ <;> simp_all [hne12] <;> omega
            calc (ctx.A c0 ∩ ctx.S c1).card + (ctx.A c0 ∩ ctx.S c2).card
                = ∑ v ∈ ctx.A c0, ((if v ∈ ctx.S c1 then 1 else 0) + (if v ∈ ctx.S c2 then 1 else 0)) := by
                    rw [sum_add_distrib, sum_boole, sum_boole, Nat.cast_id, Nat.cast_id]; rfl
              _ ≤ _ := sum_le_sum h1b
          have hI1_2 := hge2_of_W8 c1 hc1L (by omega)
          have h2p : 2 ≤ ((ctx.A c0).filter fun v => 1 ≤ bon v).card :=
            hI1_2.trans (card_le_card fun v hv =>
              mem_filter.mpr ⟨(mem_inter.mp hv).1, by dsimp only [bon]; rw [if_pos (mem_inter.mp hv).2]; omega⟩)
          exact ctx.P6_kill_of_sum_bon hno hc0U hW0_8 bon hbon_sc (by omega) h2p
    exact ctx.P6_kill_of_sum_bon hno hc0U hW0_8 bon hbon_sc (by omega) h5.2
  · by_cases hm0_1 : (ctx.A c0 ∩ ctx.F).card = 1
    · -- First handle W c1 >= 8 or W c2 >= 8 (WLOG via symmetric helper)!
      by_cases hboth7 : ctx.W c1 = 7 ∧ ctx.W c2 = 7
      · obtain ⟨hW1_7, hW2_7⟩ := hboth7
        have hA1_3 : (ctx.A c1).card = 3 := by dsimp only [W] at hW1_7; omega
        have hA2_3 : (ctx.A c2).card = 3 := by dsimp only [W] at hW2_7; omega
        have hm1_1 : (ctx.A c1 ∩ ctx.F).card ≤ 1 := by have := hm1_le hW1_7; omega
        have hm2_1 : (ctx.A c2 ∩ ctx.F).card ≤ 1 := by have := hm2_le hW2_7; omega
        -- Check |F| >= 3 vs |F| = 2!
        by_cases hF3 : 3 ≤ ctx.F.card
        · -- F \ A c0 = P \ A c0 (size 2)! So |A c1 \ A c0| = |A c1 ∩ (F \ A c0)| <= m1 <= 1 => |A c0 ∩ A c1| >= 2! Same for c2!
          have hFmA_eq : ctx.F \ ctx.A c0 = ctx.P \ ctx.A c0 := by
            have hsub := sdiff_subset_sdiff ctx.hFsub (Subset.refl (ctx.A c0))
            have h1 : 2 ≤ (ctx.F \ ctx.A c0).card := by
              have := card_sdiff_add_card_inter ctx.F (ctx.A c0); rw [inter_comm] at this; omega
            exact eq_of_subset_of_card_le hsub (by rw [card_sdiff_of_subset (ctx.hAsub c0), hP6, hA0_4]; omega)
          have hI1_2 : 2 ≤ (ctx.A c0 ∩ ctx.A c1).card := by
            have hsub : ctx.A c1 \ ctx.A c0 ⊆ ctx.A c1 ∩ ctx.F := fun v hv => by
              have hv1 := (mem_sdiff.mp hv).1; have hn0 := (mem_sdiff.mp hv).2
              have hvF : v ∈ ctx.F := (mem_sdiff.mp (hFmA_eq.symm ▸ mem_sdiff.mpr ⟨ctx.hAsub c1 hv1, hn0⟩)).1
              exact mem_inter.mpr ⟨hv1, hvF⟩
            have hc := (card_le_card hsub).trans hm1_1
            have := card_sdiff_add_card_inter (ctx.A c1) (ctx.A c0); rw [inter_comm] at this; omega
          have hI2_2 : 2 ≤ (ctx.A c0 ∩ ctx.A c2).card := by
            have hsub : ctx.A c2 \ ctx.A c0 ⊆ ctx.A c2 ∩ ctx.F := fun v hv => by
              have hv2 := (mem_sdiff.mp hv).1; have hn0 := (mem_sdiff.mp hv).2
              have hvF : v ∈ ctx.F := (mem_sdiff.mp (hFmA_eq.symm ▸ mem_sdiff.mpr ⟨ctx.hAsub c2 hv2, hn0⟩)).1
              exact mem_inter.mpr ⟨hv2, hvF⟩
            have hc := (card_le_card hsub).trans hm2_1
            have := card_sdiff_add_card_inter (ctx.A c2) (ctx.A c0); rw [inter_comm] at this; omega
          have h2pos : 2 ≤ ((ctx.A c0).filter fun v => 1 ≤ bon v).card :=
            hI1_2.trans (card_le_card fun v hv => mem_filter.mpr ⟨(mem_inter.mp hv).1, by dsimp only [bon]; rw [if_pos (mem_inter.mp hv).2]; omega⟩)
          exact ctx.P6_kill_of_sum_bon hno hc0U hW0_8 bon hbon_sc (by omega) h2pos
        · -- |F| = 2! By P6_F2_every_4blk_hits_P, |S c1 ∩ P| = 1 and |S c2 ∩ P| = 1!
          -- So |(A c1 ∪ (S c1 ∩ P)) ∩ A c0| >= 4 + 4 - 6 = 2, same for c2 => ∑ bon >= 1 + 2 + 2 = 5!
          have hF2eq : ctx.F.card = 2 := by omega
          have hS1_1 := (ctx.P6_F2_every_4blk_hits_P hP6 hF2eq).2 c1 hw1_4
          have hS2_1 := (ctx.P6_F2_every_4blk_hits_P hP6 hF2eq).2 c2 hw2_4
          have hAS1_2 : 2 ≤ (ctx.A c0 ∩ ctx.A c1).card + (ctx.A c0 ∩ ctx.S c1).card := by
            have hd : Disjoint (ctx.A c1) (ctx.S c1 ∩ ctx.P) :=
              disjoint_left.mpr fun v hv1 hvS => (ctx.hAval c1 v hv1).1 (mem_inter.mp hvS).1
            have hu1 := card_union_add_card_inter (ctx.A c0) (ctx.A c1 ∪ (ctx.S c1 ∩ ctx.P))
            have hle := card_le_card (union_subset (ctx.hAsub c0) (union_subset (ctx.hAsub c1) (inter_subset_right (s₁ := ctx.S c1))))
            rw [card_union_of_disjoint hd, hA1_3, hS1_1, hA0_4] at hu1; rw [hP6] at hle
            have hsub : ctx.A c0 ∩ (ctx.A c1 ∪ (ctx.S c1 ∩ ctx.P)) ⊆ (ctx.A c0 ∩ ctx.A c1) ∪ (ctx.A c0 ∩ ctx.S c1) := fun v hv => by
              rcases mem_union.mp (mem_inter.mp hv).2 with hA | hS
              · exact mem_union_left _ (mem_inter.mpr ⟨(mem_inter.mp hv).1, hA⟩)
              · exact mem_union_right _ (mem_inter.mpr ⟨(mem_inter.mp hv).1, (mem_inter.mp hS).1⟩)
            have hc := (card_le_card hsub).trans (card_union_le _ _); omega
          have hAS2_2 : 2 ≤ (ctx.A c0 ∩ ctx.A c2).card + (ctx.A c0 ∩ ctx.S c2).card := by
            have hd : Disjoint (ctx.A c2) (ctx.S c2 ∩ ctx.P) :=
              disjoint_left.mpr fun v hv2 hvS => (ctx.hAval c2 v hv2).1 (mem_inter.mp hvS).1
            have hu2 := card_union_add_card_inter (ctx.A c0) (ctx.A c2 ∪ (ctx.S c2 ∩ ctx.P))
            have hle := card_le_card (union_subset (ctx.hAsub c0) (union_subset (ctx.hAsub c2) (inter_subset_right (s₁ := ctx.S c2))))
            rw [card_union_of_disjoint hd, hA2_3, hS2_1, hA0_4] at hu2; rw [hP6] at hle
            have hsub : ctx.A c0 ∩ (ctx.A c2 ∪ (ctx.S c2 ∩ ctx.P)) ⊆ (ctx.A c0 ∩ ctx.A c2) ∪ (ctx.A c0 ∩ ctx.S c2) := fun v hv => by
              rcases mem_union.mp (mem_inter.mp hv).2 with hA | hS
              · exact mem_union_left _ (mem_inter.mpr ⟨(mem_inter.mp hv).1, hA⟩)
              · exact mem_union_right _ (mem_inter.mpr ⟨(mem_inter.mp hv).1, (mem_inter.mp hS).1⟩)
            have hc := (card_le_card hsub).trans (card_union_le _ _); omega
          have hHb_lb : (ctx.A c0 ∩ ctx.S c1).card + (ctx.A c0 ∩ ctx.S c2).card ≤ ∑ v ∈ ctx.A c0, ctx.Hbonus v c0 := by
            have h1 : ∀ v ∈ ctx.A c0, (if v ∈ ctx.S c1 then 1 else 0) + (if v ∈ ctx.S c2 then 1 else 0) ≤ ctx.Hbonus v c0 := fun v _ => by
              have hsub : ({c1, c2} : Finset (Fin 7)).filter (fun c => v ∈ ctx.S c) ⊆
                  univ.filter fun c' : Fin 7 => c' ≠ c0 ∧ v ∈ ctx.S c' ∧
                    (ctx.w c' ≤ 4 ∨ ∃ A : ↑ctx.L3, ctx.c3 A = c' ∧ v ∈ A.1 ∧ ctx.w c0 + A.1.card < ctx.w c') := fun c hc => by
                rcases mem_insert.mp (mem_filter.mp hc).1 with rfl | h'
                · exact mem_filter.mpr ⟨mem_univ _, hne10, (mem_filter.mp hc).2, Or.inl (by omega)⟩
                · rcases mem_singleton.mp h' with rfl; exact mem_filter.mpr ⟨mem_univ _, hne20, (mem_filter.mp hc).2, Or.inl (by omega)⟩
              have hc := (card_le_card hsub).trans (ctx.Hbonus_ge_light_and_heavy v c0)
              rw [filter_insert, filter_singleton] at hc; split_ifs at hc ⊢ <;> simp_all [hne12] <;> omega
            calc (ctx.A c0 ∩ ctx.S c1).card + (ctx.A c0 ∩ ctx.S c2).card
                = ∑ v ∈ ctx.A c0, ((if v ∈ ctx.S c1 then 1 else 0) + (if v ∈ ctx.S c2 then 1 else 0)) := by
                    rw [sum_add_distrib, sum_boole, sum_boole, Nat.cast_id, Nat.cast_id]
                    rfl
              _ ≤ _ := sum_le_sum h1
          have h2pos : 2 ≤ ((ctx.A c0).filter fun v => 1 ≤ bon v).card := by
            -- Cannot have only 1 vertex with bon >= 1: since bon >= 1 on A c0 ∩ (A c1 ∪ S c1) of size >= 2!
            have hd : Disjoint (ctx.A c1) (ctx.S c1 ∩ ctx.P) :=
              disjoint_left.mpr fun v hv1 hvS => (ctx.hAval c1 v hv1).1 (mem_inter.mp hvS).1
            have hu1 := card_union_add_card_inter (ctx.A c0) (ctx.A c1 ∪ (ctx.S c1 ∩ ctx.P))
            have hle := card_le_card (union_subset (ctx.hAsub c0) (union_subset (ctx.hAsub c1) (inter_subset_right (s₁ := ctx.S c1))))
            rw [card_union_of_disjoint hd, hA1_3, hS1_1, hA0_4] at hu1; rw [hP6] at hle
            refine (by omega : 2 ≤ (ctx.A c0 ∩ (ctx.A c1 ∪ (ctx.S c1 ∩ ctx.P))).card).trans (card_le_card fun v hv => ?_)
            refine mem_filter.mpr ⟨(mem_inter.mp hv).1, ?_⟩
            rcases mem_union.mp (mem_inter.mp hv).2 with hA | hS
            · dsimp only [bon]; rw [if_pos hA]; omega
            · have := ctx.P6_Hbonus_of_SL hne10 hc1L (mem_inter.mp hS).1; dsimp only [bon]; omega
          exact ctx.P6_kill_of_sum_bon hno hc0U hW0_8 bon hbon_sc (by omega) h2pos
      · by_cases hboth8 : 8 ≤ ctx.W c1 ∧ 8 ≤ ctx.W c2
        · have hA1_4 : 4 ≤ (ctx.A c1).card := by dsimp only [W] at hboth8; omega
          have hA2_4 : 4 ≤ (ctx.A c2).card := by dsimp only [W] at hboth8; omega
          have hI1_2 : 2 ≤ (ctx.A c0 ∩ ctx.A c1).card := by
            have hu := card_union_add_card_inter (ctx.A c0) (ctx.A c1)
            have hle := card_le_card (union_subset (ctx.hAsub c0) (ctx.hAsub c1)); omega
          have hI2_2 : 2 ≤ (ctx.A c0 ∩ ctx.A c2).card := by
            have hu := card_union_add_card_inter (ctx.A c0) (ctx.A c2)
            have hle := card_le_card (union_subset (ctx.hAsub c0) (ctx.hAsub c2)); omega
          have h2p : 2 ≤ ((ctx.A c0).filter fun v => 1 ≤ bon v).card :=
            hI1_2.trans (card_le_card fun v hv =>
              mem_filter.mpr ⟨(mem_inter.mp hv).1, by dsimp only [bon]; rw [if_pos (mem_inter.mp hv).2]; omega⟩)
          exact ctx.P6_kill_of_sum_bon hno hc0U hW0_8 bon hbon_sc (by omega) h2p
        -- One of c1, c2 has W = 8 (|A| = 4) and the other has W = 7 (|A| = 3)!
        obtain ⟨cA, cB, hcAL, hcBL, hneAB, hneA0, hneB0, hcAnU, hcBnU, hWA8, hWB7, hmB_1⟩ :
            ∃ cA cB : Fin 7, cA ∈ ctx.Light ∧ cB ∈ ctx.Light ∧ cA ≠ cB ∧ cA ≠ c0 ∧ cB ≠ c0 ∧
              cA ∉ U ∧ cB ∉ U ∧ 8 ≤ ctx.W cA ∧ ctx.W cB = 7 ∧ (ctx.A cB ∩ ctx.F).card ≤ 1 := by
          by_cases h1 : ctx.W c1 = 7
          · exact ⟨c2, c1, hc2L, hc1L, hne12.symm, hne20, hne10, hc2nU, hc1nU, by omega, h1, by have := hm1_le h1; omega⟩
          · exact ⟨c1, c2, hc1L, hc2L, hne12, hne10, hne20, hc1nU, hc2nU, by omega, by omega, by have := hm2_le (by omega); omega⟩
        have hwA4 := (hall_L_w4 cA hcAL).2; have hwB4 := (hall_L_w4 cB hcBL).2
        have hAA4 : 4 ≤ (ctx.A cA).card := by dsimp only [W] at hWA8; omega
        have hAB3 : (ctx.A cB).card = 3 := by dsimp only [W] at hWB7; omega
        have hIA2 : 2 ≤ (ctx.A c0 ∩ ctx.A cA).card := by
          have hu := card_union_add_card_inter (ctx.A c0) (ctx.A cA)
          have hle := card_le_card (union_subset (ctx.hAsub c0) (ctx.hAsub cA)); omega
        have hIB1 : 1 ≤ (ctx.A c0 ∩ ctx.A cB).card := by
          have hu := card_union_add_card_inter (ctx.A c0) (ctx.A cB)
          have hle := card_le_card (union_subset (ctx.hAsub c0) (ctx.hAsub cB)); omega
        let bonAB : Fin 13 → ℕ := fun v => (if v ∈ ctx.F then 1 else 0) +
          (if v ∈ ctx.A cA then 1 else 0) + (if v ∈ ctx.A cB then 1 else 0) + ctx.Hbonus v c0
        have hbonAB_sc : ∀ v ∈ ctx.A c0, (ctx.A c0).card - 2 + bonAB v ≤ ctx.score U c0 v := fun v hv => by
          have hms := ctx.master_score hc0U hv
          have hsav : (if v ∈ ctx.A cA then 1 else 0) + (if v ∈ ctx.A cB then 1 else 0) ≤ ctx.saved U v := by
            dsimp only [saved]
            have hsub : ({cA, cB} : Finset (Fin 7)).filter (fun c => v ∈ ctx.A c) ⊆ univ.filter fun c => c ∉ U ∧ v ∈ ctx.A c := fun c hc => by
              rcases mem_insert.mp (mem_filter.mp hc).1 with rfl | h'
              · exact mem_filter.mpr ⟨mem_univ _, hcAnU, (mem_filter.mp hc).2⟩
              · rcases mem_singleton.mp h' with rfl; exact mem_filter.mpr ⟨mem_univ _, hcBnU, (mem_filter.mp hc).2⟩
            have hc := card_le_card hsub; rw [filter_insert, filter_singleton] at hc
            split_ifs at hc ⊢ <;> simp_all [hneAB] <;> omega
          dsimp only [bonAB]; omega
        have h2posAB : 2 ≤ ((ctx.A c0).filter fun v => 1 ≤ bonAB v).card :=
          hIA2.trans (card_le_card fun v hv => mem_filter.mpr ⟨(mem_inter.mp hv).1, by dsimp only [bonAB]; rw [if_pos (mem_inter.mp hv).2]; omega⟩)
        have hsumAB : ∑ v ∈ ctx.A c0, bonAB v = (ctx.A c0 ∩ ctx.F).card + (ctx.A c0 ∩ ctx.A cA).card +
            (ctx.A c0 ∩ ctx.A cB).card + ∑ v ∈ ctx.A c0, ctx.Hbonus v c0 := by
          dsimp only [bonAB]; rw [sum_add_distrib, sum_add_distrib, sum_add_distrib,
            sum_boole, sum_boole, sum_boole, Nat.cast_id, Nat.cast_id, Nat.cast_id]
          rfl
        by_cases hge5 : 5 ≤ ∑ v ∈ ctx.A c0, bonAB v
        · exact ctx.P6_kill_of_sum_bon hno hc0U hW0_8 bonAB hbonAB_sc (by omega) h2posAB
        -- Else ∑ bonAB = 4 => |A c0 ∩ A cB| = 1 (so P \ A c0 ⊆ A cB), ∑ Hbonus = 0, AND |F| = 2 (since hmB_1 <= 1)!
        have hIB_1 : (ctx.A c0 ∩ ctx.A cB).card = 1 := by omega
        have hHb0 : ∀ v ∈ ctx.A c0, ctx.Hbonus v c0 = 0 := fun v hv => by
          have hsum0 : ∑ x ∈ ctx.A c0, ctx.Hbonus x c0 = 0 := by omega
          have := single_le_sum (s := ctx.A c0) (f := fun x => ctx.Hbonus x c0) (fun _ _ => Nat.zero_le _) hv; omega
        have hPmA_subB : ctx.P \ ctx.A c0 ⊆ ctx.A cB := by
          have hsub : ctx.A cB \ ctx.A c0 ⊆ ctx.P \ ctx.A c0 := sdiff_subset_sdiff (ctx.hAsub cB) Subset.rfl
          have hc : (ctx.A cB \ ctx.A c0).card = 2 := by
            have := card_sdiff_add_card_inter (ctx.A cB) (ctx.A c0); rw [inter_comm] at this; omega
          rw [← eq_of_subset_of_card_le hsub (by rw [card_sdiff_of_subset (ctx.hAsub c0), hP6, hA0_4, hc])]; exact sdiff_subset
        have hF2eq : ctx.F.card = 2 := by
          by_contra hne
          have hFmA_2 : 2 ≤ (ctx.F \ ctx.A c0).card := by
            have := card_sdiff_add_card_inter ctx.F (ctx.A c0); rw [inter_comm] at this; omega
          have hsub : ctx.F \ ctx.A c0 ⊆ ctx.A cB ∩ ctx.F := fun f hf =>
            mem_inter.mpr ⟨hPmA_subB (mem_sdiff.mpr ⟨ctx.hFsub (mem_sdiff.mp hf).1, (mem_sdiff.mp hf).2⟩), (mem_sdiff.mp hf).1⟩
          have := hFmA_2.trans (card_le_card hsub); omega
        have hSB_1 := (ctx.P6_F2_every_4blk_hits_P hP6 hF2eq).2 cB hwB4
        obtain ⟨x, hxm⟩ := card_pos.mp (by omega : 0 < (ctx.S cB ∩ ctx.P).card)
        have hxSB := (mem_inter.mp hxm).1; have hxP := (mem_inter.mp hxm).2
        by_cases hx0 : x ∈ ctx.A c0
        · have := ctx.P6_Hbonus_of_SL hneB0 hcBL hxSB; have := hHb0 x hx0; omega
        · exact (ctx.hAval cB x (hPmA_subB (mem_sdiff.mpr ⟨hxP, hx0⟩))).1 hxSB
    · -- m0 >= 2! Since |A c0 ∩ F| >= 2, h2pos holds immediately!
      have hm0_ge2 : 2 ≤ (ctx.A c0 ∩ ctx.F).card := by omega
      have h2pos : 2 ≤ ((ctx.A c0).filter fun v => 1 ≤ bon v).card :=
        hm0_ge2.trans (card_le_card fun v hv => mem_filter.mpr ⟨(mem_inter.mp hv).1, by dsimp only [bon]; rw [if_pos (mem_inter.mp hv).2]; omega⟩)
      by_cases hge5 : 5 ≤ ∑ v ∈ ctx.A c0, bon v
      · exact ctx.P6_kill_of_sum_bon hno hc0U hW0_8 bon hbon_sc (by omega) h2pos
      -- Now m0 = 2, |A c0 ∩ A c1| = 1, |A c0 ∩ A c2| = 1, ∑ Hbonus = 0!
      have hm0_2 : (ctx.A c0 ∩ ctx.F).card = 2 := by omega
      have hI1_1 : (ctx.A c0 ∩ ctx.A c1).card = 1 := by omega
      have hI2_1 : (ctx.A c0 ∩ ctx.A c2).card = 1 := by omega
      have hHb0 : ∀ v ∈ ctx.A c0, ctx.Hbonus v c0 = 0 := fun v hv => by
        have hsum0 : ∑ x ∈ ctx.A c0, ctx.Hbonus x c0 = 0 := by omega
        have := single_le_sum (s := ctx.A c0) (f := fun x => ctx.Hbonus x c0) (fun _ _ => Nat.zero_le _) hv; omega
      have hA1_3 : (ctx.A c1).card = 3 := by
        have hu := card_union_add_card_inter (ctx.A c0) (ctx.A c1)
        have hle := card_le_card (union_subset (ctx.hAsub c0) (ctx.hAsub c1)); omega
      have hA2_3 : (ctx.A c2).card = 3 := by
        have hu := card_union_add_card_inter (ctx.A c0) (ctx.A c2)
        have hle := card_le_card (union_subset (ctx.hAsub c0) (ctx.hAsub c2)); omega
      have hW1_7 : ctx.W c1 = 7 := by dsimp only [W]; omega
      have hW2_7 : ctx.W c2 = 7 := by dsimp only [W]; omega
      have hPmA_sub1 : ctx.P \ ctx.A c0 ⊆ ctx.A c1 := by
        have hsub : ctx.A c1 \ ctx.A c0 ⊆ ctx.P \ ctx.A c0 := sdiff_subset_sdiff (ctx.hAsub c1) Subset.rfl
        have hc : (ctx.A c1 \ ctx.A c0).card = 2 := by
          have := card_sdiff_add_card_inter (ctx.A c1) (ctx.A c0); rw [inter_comm] at this; omega
        rw [← eq_of_subset_of_card_le hsub (by rw [card_sdiff_of_subset (ctx.hAsub c0), hP6, hA0_4, hc])]; exact sdiff_subset
      have hPmA_sub2 : ctx.P \ ctx.A c0 ⊆ ctx.A c2 := by
        have hsub : ctx.A c2 \ ctx.A c0 ⊆ ctx.P \ ctx.A c0 := sdiff_subset_sdiff (ctx.hAsub c2) Subset.rfl
        have hc : (ctx.A c2 \ ctx.A c0).card = 2 := by
          have := card_sdiff_add_card_inter (ctx.A c2) (ctx.A c0); rw [inter_comm] at this; omega
        rw [← eq_of_subset_of_card_le hsub (by rw [card_sdiff_of_subset (ctx.hAsub c0), hP6, hA0_4, hc])]; exact sdiff_subset
      -- Every v ∈ A c0 has bon v = 1! (Else some v has bon >= 2 and h2pos gives v2 != v with bon >= 1!)
      have hall_bon1 : ∀ v ∈ ctx.A c0, bon v = 1 := fun v hv => by
        by_contra hne1
        by_cases h0 : bon v = 0
        · have hsp := add_sum_erase (ctx.A c0) bon hv
          have hex2 : ∃ v1 ∈ (ctx.A c0).erase v, 2 ≤ bon v1 := by
            by_contra hle1; push Not at hle1
            have hle : ∑ x ∈ (ctx.A c0).erase v, bon x ≤ 3 := by
              calc _ ≤ ∑ _x ∈ (ctx.A c0).erase v, 1 := sum_le_sum fun x hx => by have := hle1 x hx; omega
                _ = 3 := by rw [sum_const, smul_eq_mul, mul_one, card_erase_of_mem hv, hA0_4]
            omega
          obtain ⟨v1, hv1e, hbon1⟩ := hex2
          have hv1A := mem_of_mem_erase hv1e
          obtain ⟨v2, hv2m⟩ := card_pos.mp (by
            have h1 : v1 ∈ (ctx.A c0).filter fun x => 1 ≤ bon x := mem_filter.mpr ⟨hv1A, by omega⟩
            rw [card_erase_of_mem h1]; omega : 0 < (((ctx.A c0).filter fun x => 1 ≤ bon x).erase v1).card)
          have hv2A := (mem_filter.mp (mem_of_mem_erase hv2m)).1
          have hbon2 := (mem_filter.mp (mem_of_mem_erase hv2m)).2
          exact ctx.P6_W8_no_2good hno hc0U hW0_8 hv1A hv2A (mem_erase.mp hv2m).1.symm
            (by have := hbon_sc v1 hv1A; omega) (by have := hbon_sc v2 hv2A; omega)
        · obtain ⟨v2, hv2m⟩ := card_pos.mp (by
            have h1 : v ∈ (ctx.A c0).filter fun x => 1 ≤ bon x := mem_filter.mpr ⟨hv, by omega⟩
            rw [card_erase_of_mem h1]; omega : 0 < (((ctx.A c0).filter fun x => 1 ≤ bon x).erase v).card)
          have hv2A := (mem_filter.mp (mem_of_mem_erase hv2m)).1
          have hbon2 := (mem_filter.mp (mem_of_mem_erase hv2m)).2
          exact ctx.P6_W8_no_2good hno hc0U hW0_8 hv hv2A (mem_erase.mp hv2m).1.symm
            (by have := hbon_sc v hv; omega) (by have := hbon_sc v2 hv2A; omega)
      -- Therefore: S c1 ∩ P = ∅ AND S c2 ∩ P = ∅, AND every v ∈ P has [v ∈ F] + saved U v >= 1!
      have hS1_empty : ∀ v ∈ ctx.P, v ∉ ctx.S c1 := fun v hvP hvS => by
        by_cases hv0 : v ∈ ctx.A c0
        · have := ctx.P6_Hbonus_of_SL hne10 hc1L hvS; have := hHb0 v hv0; omega
        · exact (ctx.hAval c1 v (hPmA_sub1 (mem_sdiff.mpr ⟨hvP, hv0⟩))).1 hvS
      have hS2_empty : ∀ v ∈ ctx.P, v ∉ ctx.S c2 := fun v hvP hvS => by
        by_cases hv0 : v ∈ ctx.A c0
        · have := ctx.P6_Hbonus_of_SL hne20 hc2L hvS; have := hHb0 v hv0; omega
        · exact (ctx.hAval c2 v (hPmA_sub2 (mem_sdiff.mpr ⟨hvP, hv0⟩))).1 hvS
      have hall_P_cov : ∀ v ∈ ctx.P, 1 ≤ (if v ∈ ctx.F then 1 else 0) + ctx.saved U v := fun v hvP => by
        by_cases hv0 : v ∈ ctx.A c0
        · have hb1 := hall_bon1 v hv0; have h0 := hHb0 v hv0; dsimp only [bon] at hb1
          by_cases hvF : v ∈ ctx.F; rw [if_pos hvF]; omega
          by_cases hv1 : v ∈ ctx.A c1
          · have : 1 ≤ ctx.saved U v := card_pos.mpr ⟨c1, mem_filter.mpr ⟨mem_univ c1, hc1nU, hv1⟩⟩; omega
          · have hv2 : v ∈ ctx.A c2 := by by_contra hn2; rw [if_neg hvF, if_neg hv1, if_neg hn2] at hb1; omega
            have : 1 ≤ ctx.saved U v := card_pos.mpr ⟨c2, mem_filter.mpr ⟨mem_univ c2, hc2nU, hv2⟩⟩; omega
        · have : 1 ≤ ctx.saved U v := card_pos.mpr ⟨c1, mem_filter.mpr ⟨mem_univ c1, hc1nU, hPmA_sub1 (mem_sdiff.mpr ⟨hvP, hv0⟩)⟩⟩
          omega
      -- Also for ANY cH ∉ U, A cH ∩ A c0 = ∅ (else bon_all >= 2 on A c0)!
      have hHout_disj0 : ∀ cH ∈ ctx.Heavy, cH ∉ U → ∀ v ∈ ctx.A cH, v ∉ ctx.A c0 := fun cH hcHH hcHnU v hvAH hv0 => by
        have hb1 := hall_bon1 v hv0; have h0 := hHb0 v hv0; dsimp only [bon] at hb1
        have hms := ctx.master_score hc0U hv0
        have hsav_extra : (if v ∈ ctx.A c1 then 1 else 0) + (if v ∈ ctx.A c2 then 1 else 0) + 1 ≤ ctx.saved U v := by
          dsimp only [saved]
          have hsub : ({c1, c2, cH} : Finset (Fin 7)).filter (fun c => v ∈ ctx.A c) ⊆ univ.filter fun c => c ∉ U ∧ v ∈ ctx.A c := fun c hc => by
            rcases mem_insert.mp (mem_filter.mp hc).1 with rfl | h'; exact mem_filter.mpr ⟨mem_univ _, hc1nU, (mem_filter.mp hc).2⟩
            rcases mem_insert.mp h' with rfl | h''; exact mem_filter.mpr ⟨mem_univ _, hc2nU, (mem_filter.mp hc).2⟩
            rcases mem_singleton.mp h'' with rfl; exact mem_filter.mpr ⟨mem_univ _, hcHnU, (mem_filter.mp hc).2⟩
          have hne1H : c1 ≠ cH := fun h => disjoint_left.mp hdLH hc1L (h ▸ hcHH)
          have hne2H : c2 ≠ cH := fun h => disjoint_left.mp hdLH hc2L (h ▸ hcHH)
          have hc := card_le_card hsub; rw [filter_insert, filter_insert, filter_singleton] at hc
          split_ifs at hc ⊢ <;> simp_all [hne12, hne1H, hne2H] <;> omega
        obtain ⟨v2, hv2e⟩ := card_pos.mp (by rw [card_erase_of_mem hv0, hA0_4]; omega : 0 < ((ctx.A c0).erase v).card)
        have hv2A := mem_of_mem_erase hv2e
        exact ctx.P6_W8_no_2good hno hc0U hW0_8 hv0 hv2A (mem_erase.mp hv2e).1.symm
          (by omega) (by have := hbon_sc v2 hv2A; have := hall_bon1 v2 hv2A; omega)
      -- Now check U ∩ Heavy = ∅ vs nonempty!
      by_cases hUH_empty : (U ∩ ctx.Heavy).Nonempty
      swap
      · -- U = {c0}! Every v ∈ A c0 has bon v = 1 (hence score >= 3 AND d4 v + d3 v <= 2) => Tutte r=4 kills c0!
        have hU_sing : U = {c0} := by
          ext c; simp only [mem_singleton]; constructor
          · intro hcU
            rcases ctx.hw_split c with h4 | h6
            · exact mem_singleton.mp (hUL_eq ▸ mem_inter.mpr ⟨hcU, mem_filter.mpr ⟨mem_univ c, h4⟩⟩)
            · exact absurd ⟨c, mem_inter.mpr ⟨hcU, mem_filter.mpr ⟨mem_univ c, h6⟩⟩⟩ hUH_empty
          · rintro rfl; exact hc0U
        refine ctx.P6_W8_tutte4_U_sing hno hU_sing hw0_4 hW0_8 ?_ ?_
        · have hEq : (ctx.A c0).filter (fun v => 3 ≤ ctx.score U c0 v) = ctx.A c0 :=
            filter_true_of_mem fun v hv => by have := hbon_sc v hv; have := hall_bon1 v hv; omega
          rw [hEq, hA0_4]; omega
        · intro v hv
          have hb1 := hall_bon1 v hv; have h0 := hHb0 v hv; dsimp only [bon] at hb1
          have hq3 := ctx.P_q_le3 (ctx.hAsub c0 hv); have hd12 := ctx.deg12 v
          have hnd := ctx.hneed_def v; rw [if_pos (ctx.hAsub c0 hv)] at hnd
          change ctx.need v = if v ∈ ctx.F then ctx.d2 v - 6 else ctx.d2 v - 5 at hnd
          have hps := ctx.pastA_add_saved hc0U hv
          by_cases hvF : v ∈ ctx.F
          · rw [if_pos hvF] at hnd; omega
          · rw [if_neg hvF] at hnd
            have hsav1 : 1 ≤ ctx.saved U v := by
              by_cases hv1 : v ∈ ctx.A c1; exact card_pos.mpr ⟨c1, mem_filter.mpr ⟨mem_univ c1, hc1nU, hv1⟩⟩
              have hv2 : v ∈ ctx.A c2 := by by_contra hn2; rw [if_neg hvF, if_neg hv1, if_neg hn2] at hb1; omega
              exact card_pos.mpr ⟨c2, mem_filter.mpr ⟨mem_univ c2, hc2nU, hv2⟩⟩
            omega
      · -- U ∩ Heavy is nonempty! Note: ANY cH ∈ U ∩ Heavy with W cH >= 8 has A cH ⊆ A c1 ∩ A c2 = P \ A c0 (size 2)!
        have hW8_subPmA : ∀ cH ∈ ctx.Heavy, 8 ≤ ctx.W cH → ctx.A cH ⊆ ctx.P \ ctx.A c0 := fun cH hcHH hWH8 v hvAH => by
          have hvP := ctx.hAsub cH hvAH
          have hv1 : v ∈ ctx.A c1 := by
            by_contra hn1
            have hav := ctx.avail_light_ge2 hvP (by omega) (hS1_empty v hvP)
            have hm := ctx.moveH hvAH (hS1_empty v hvP) hn1 (by omega) (mem_filter.mp hcHH).2 (by omega); omega
          have hv2 : v ∈ ctx.A c2 := by
            by_contra hn2
            have hav := ctx.avail_light_ge2 hvP (by omega) (hS2_empty v hvP)
            have hm := ctx.moveH hvAH (hS2_empty v hvP) hn2 (by omega) (mem_filter.mp hcHH).2 (by omega); omega
          refine mem_sdiff.mpr ⟨hvP, fun hv0 => ?_⟩
          have hb1 := hall_bon1 v hv0; dsimp only [bon] at hb1; rw [if_pos hv1, if_pos hv2] at hb1; omega
        have hno_w6_a1 : ∀ cH ∈ U ∩ ctx.Heavy, ctx.w cH = 6 → (ctx.A cH).card = 1 → False := fun cH hcHUH hw6 h1 => by
          have hcHU := (mem_inter.mp hcHUH).1
          obtain ⟨x, hx_eq⟩ := card_eq_one.mp h1
          have hxA : x ∈ ctx.A cH := hx_eq.symm ▸ mem_singleton_self x
          have hcov := hall_P_cov x (ctx.hAsub cH hxA)
          have hms := ctx.master_score hcHU hxA
          refine hno cH hcHU (Or.inl fun b => ?_)
          by_cases hb0 : b = 0
          · subst hb0; rw [hx_eq]; exact Nat.le_zero.mpr (card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun v hv => by have hEq := mem_singleton.mp (mem_filter.mp hv).1; subst hEq; have := (mem_filter.mp hv).2; omega))
          · exact (card_le_card (filter_subset _ _)).trans (by omega)
        obtain ⟨cH, hcHUH⟩ := hUH_empty
        have hcHU := (mem_inter.mp hcHUH).1; have hcHH := (mem_inter.mp hcHUH).2
        have hAH_pos : 1 ≤ (ctx.A cH).card := card_pos.mpr (mem_filter.mp (hUsub hcHU)).2
        have hwH_ge6 : 6 ≤ ctx.w cH := (mem_filter.mp hcHH).2
        have hwH_le8 := (hHchar cH hcHH).2.2
        have hWH8 : 8 ≤ ctx.W cH := by
          by_contra hlt
          have hw6 : ctx.w cH = 6 := by dsimp only [W] at hlt; omega
          have h1 : (ctx.A cH).card = 1 := by dsimp only [W] at hlt; omega
          exact hno_w6_a1 cH hcHUH hw6 h1
        have hsubPmA := hW8_subPmA cH hcHH hWH8
        have hAH_le2 : (ctx.A cH).card ≤ 2 := (card_le_card hsubPmA).trans (by rw [card_sdiff_of_subset (ctx.hAsub c0), hP6, hA0_4])
        -- Every v ∈ A cH is in P \ A c0 ⊆ A c1 ∩ A c2 => saved U v >= 2!
        have hsav2_all : ∀ v ∈ ctx.A cH, 2 ≤ ctx.saved U v := fun v hv => by
          have hv1 := hPmA_sub1 (hsubPmA hv); have hv2 := hPmA_sub2 (hsubPmA hv)
          have hsub : ({c1, c2} : Finset (Fin 7)) ⊆ univ.filter fun c => c ∉ U ∧ v ∈ ctx.A c := fun c hc => by
            rcases mem_insert.mp hc with rfl | h'; exact mem_filter.mpr ⟨mem_univ _, hc1nU, hv1⟩
            rw [mem_singleton.mp h']; exact mem_filter.mpr ⟨mem_univ _, hc2nU, hv2⟩
          exact (by rw [card_pair hne12] : 2 ≤ ({c1, c2} : Finset (Fin 7)).card).trans (card_le_card hsub)
        by_cases hAH1 : (ctx.A cH).card = 1
        · obtain ⟨x, hx_eq⟩ := card_eq_one.mp hAH1
          have hxA : x ∈ ctx.A cH := hx_eq.symm ▸ mem_singleton_self x
          have hsav2 := hsav2_all x hxA
          have hms := ctx.master_score hcHU hxA
          by_cases hw7 : ctx.w cH = 7
          · refine hno cH hcHU (Or.inl fun b => ?_)
            by_cases hb0 : b = 0
            · subst hb0; rw [hx_eq]; exact Nat.le_zero.mpr (card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun v hv => by have hEq := mem_singleton.mp (mem_filter.mp hv).1; subst hEq; have := (mem_filter.mp hv).2; omega))
            · exact (card_le_card (filter_subset _ _)).trans (by omega)
          · -- w cH = 8 => a cH = 2, so ALL THREE other heavy colors have w = 6!
            -- Since HA <= 3 and |A cH| = 1, TWO w=6 colors must be non-empty (by no_two_empty_w6_of_A3) => each has |A| = 1!
            -- Neither can be in U (hno_w6_a1), so BOTH are ∉ U => disjoint from A c0 (hHout_disj0) => subsets of P \ A c0 (size 2)!
            -- If either contains x => saved U x >= 3 => score U cH x >= 1 => cH peels!
            -- Else BOTH contain the other vertex y ∈ (P \ A c0).erase x; wait: |F \ A c0|?
            -- Even simpler: if x ∈ F => score U cH x >= 6 + 1 + 2 - 8 = 1 => cH peels!
            -- Wait: if neither w=6 contains x AND x ∉ F: let h1, h2 be the two w=6 colors with |A h1| = |A h2| = 1, h1, h2 ∉ U!
            -- Then A h1 = A h2 = {y} where P \ A c0 = {x, y}, AND y ∈ A c1 ∩ A c2 ∩ A h1 ∩ A h2 => need y >= 4!
            -- Since y ∉ A c0 and cH has A cH = {x} (y ∉ A cH), need y = 4!
            -- AND x ∈ A c1 ∩ A c2 ∩ A cH (x ∉ F, x ∉ A c0, x ∉ A h1, x ∉ A h2) => need x = 3 => d4 x = 0 (P6_need_parity)!
            -- Wait: y has d4 y = 1 (since W0_P <= 1 and d4 x = 0) AND need y = 4 (so y ∉ F, d2 y = 9 => d3 y = 0)!
            -- Meanwhile the 3rd w=6 color h3 has A h3 = ∅, AND S h3 has a=0, b=2!
            -- By P6_empty_w6_hit on c0, EVERY v ∈ A c0 with d4=1 has d3=1; that's fine!
            -- Wait: check |A c0 ∩ F| = 2 and x ∉ F, y ∉ F => F ⊆ A c0, so |F| = 2!
            -- AND by P6_F2_every_4blk_hits_P: (S c1 ∩ P).card = 1, CONTRADICTING hS1_empty!!
            have hw8 : ctx.w cH = 8 := by dsimp only [W] at hWH8; omega
            have hxnF : x ∉ ctx.F := fun hxF => by
              rw [if_pos hxF] at hms
              refine hno cH hcHU (Or.inl fun b => ?_)
              by_cases hb0 : b = 0
              · subst hb0; rw [hx_eq]; exact Nat.le_zero.mpr (card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun v hv => by have hEq := mem_singleton.mp (mem_filter.mp hv).1; subst hEq; have := (mem_filter.mp hv).2; omega))
              · exact (card_le_card (filter_subset _ _)).trans (by omega)
            have hHA_le3 : ∑ c ∈ ctx.Heavy, (ctx.A c).card ≤ 3 := by omega
            have hall_oth_w6 : ∀ c ∈ ctx.Heavy.erase cH, ctx.w c = 6 := fun c hc => by
              have hcH' := mem_of_mem_erase hc
              have haH_2 : ctx.a cH = 2 := by have := (hHchar cH hcHH).2.1; omega
              have hsp := add_sum_erase ctx.Heavy ctx.a hcHH
              have ha0 : ctx.a c = 0 := by
                have := single_le_sum (s := ctx.Heavy.erase cH) (f := ctx.a) (fun _ _ => Nat.zero_le _) hc; omega
              have := (hHchar c hcH').2.1; omega
            -- At least 2 of Heavy.erase cH have nonempty A (else >= 2 empty w=6 => no_two_empty_w6_of_A3)!
            have hne_ge2 : 2 ≤ ((ctx.Heavy.erase cH).filter fun c => (ctx.A c).Nonempty).card := by
              by_contra hlt
              have hsub : (ctx.Heavy.erase cH) \ ((ctx.Heavy.erase cH).filter fun c => (ctx.A c).Nonempty) ⊆
                  ctx.Heavy.filter fun c => ctx.w c = 6 ∧ ctx.A c = ∅ := fun c hc => by
                have hce := (mem_sdiff.mp hc).1; have hn := (mem_sdiff.mp hc).2
                refine mem_filter.mpr ⟨mem_of_mem_erase hce, hall_oth_w6 c hce, ?_⟩
                by_contra hne; exact hn (mem_filter.mpr ⟨hce, nonempty_iff_ne_empty.mpr hne⟩)
              have hc : 2 ≤ ((ctx.Heavy.erase cH) \ ((ctx.Heavy.erase cH).filter fun c => (ctx.A c).Nonempty)).card := by
                rw [card_sdiff_of_subset (filter_subset _ _), card_erase_of_mem hcHH, hH4]; omega
              exact ctx.no_two_empty_w6_of_A3 hP4 (c0 := c0) (by omega) (by omega) (hc.trans (card_le_card hsub))
            have hsp_HA := add_sum_erase ctx.Heavy (fun c => (ctx.A c).card) hcHH
            have hne_eq2 : ((ctx.Heavy.erase cH).filter fun c => (ctx.A c).Nonempty).card = 2 := by
              have hle : ((ctx.Heavy.erase cH).filter fun c => (ctx.A c).Nonempty).card ≤ ∑ c ∈ ctx.Heavy.erase cH, (ctx.A c).card := by
                calc _ = ∑ _c ∈ (ctx.Heavy.erase cH).filter (fun c => (ctx.A c).Nonempty), 1 := by simp
                  _ ≤ ∑ c ∈ (ctx.Heavy.erase cH).filter (fun c => (ctx.A c).Nonempty), (ctx.A c).card :=
                      sum_le_sum fun c hc => card_pos.mpr (mem_filter.mp hc).2
                  _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)
              omega
            obtain ⟨h1, h2, hne12H, hne_pair⟩ := card_eq_two.mp hne_eq2
            have hh1m : h1 ∈ (ctx.Heavy.erase cH).filter fun c => (ctx.A c).Nonempty := hne_pair.symm ▸ mem_insert_self h1 {h2}
            have hh2m : h2 ∈ (ctx.Heavy.erase cH).filter fun c => (ctx.A c).Nonempty := hne_pair.symm ▸ mem_insert_of_mem (mem_singleton_self h2)
            have hh1e := (mem_filter.mp hh1m).1; have hh2e := (mem_filter.mp hh2m).1
            have hh1H := mem_of_mem_erase hh1e; have hh2H := mem_of_mem_erase hh2e
            have hAh1_1 : (ctx.A h1).card = 1 := by
              have h1p : 1 ≤ (ctx.A h1).card := card_pos.mpr (mem_filter.mp hh1m).2
              have h2p : 1 ≤ (ctx.A h2).card := card_pos.mpr (mem_filter.mp hh2m).2
              have hle : (ctx.A h1).card + (ctx.A h2).card ≤ ∑ c ∈ ctx.Heavy.erase cH, (ctx.A c).card := by
                rw [← sum_pair (f := fun c => (ctx.A c).card) hne12H, ← hne_pair]; exact sum_le_sum_of_subset (filter_subset _ _)
              omega
            have hAh2_1 : (ctx.A h2).card = 1 := by
              have h1p : 1 ≤ (ctx.A h1).card := card_pos.mpr (mem_filter.mp hh1m).2
              have h2p : 1 ≤ (ctx.A h2).card := card_pos.mpr (mem_filter.mp hh2m).2
              have hle : (ctx.A h1).card + (ctx.A h2).card ≤ ∑ c ∈ ctx.Heavy.erase cH, (ctx.A c).card := by
                rw [← sum_pair (f := fun c => (ctx.A c).card) hne12H, ← hne_pair]; exact sum_le_sum_of_subset (filter_subset _ _)
              omega
            have hh1nU : h1 ∉ U := fun hU => hno_w6_a1 h1 (mem_inter.mpr ⟨hU, hh1H⟩) (hall_oth_w6 h1 hh1e) hAh1_1
            have hh2nU : h2 ∉ U := fun hU => hno_w6_a1 h2 (mem_inter.mpr ⟨hU, hh2H⟩) (hall_oth_w6 h2 hh2e) hAh2_1
            have hxn_h1 : x ∉ ctx.A h1 := fun hxh1 => by
              have hsav3 : 3 ≤ ctx.saved U x := by
                have hsub : ({c1, c2, h1} : Finset (Fin 7)) ⊆ univ.filter fun c => c ∉ U ∧ x ∈ ctx.A c := fun c hc => by
                  rcases mem_insert.mp hc with rfl | h'; exact mem_filter.mpr ⟨mem_univ _, hc1nU, hPmA_sub1 (hsubPmA hxA)⟩
                  rcases mem_insert.mp h' with rfl | h''; exact mem_filter.mpr ⟨mem_univ _, hc2nU, hPmA_sub2 (hsubPmA hxA)⟩
                  rw [mem_singleton.mp h'']; exact mem_filter.mpr ⟨mem_univ _, hh1nU, hxh1⟩
                have hne1h : c1 ≠ h1 := fun h => disjoint_left.mp hdLH hc1L (h ▸ hh1H)
                have hne2h : c2 ≠ h1 := fun h => disjoint_left.mp hdLH hc2L (h ▸ hh1H)
                have hc := card_le_card hsub
                rw [card_insert_of_notMem (by simp [hne12, hne1h]), card_pair hne2h] at hc; exact hc
              refine hno cH hcHU (Or.inl fun b => ?_)
              by_cases hb0 : b = 0
              · subst hb0; rw [hx_eq]; exact Nat.le_zero.mpr (card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun v hv => by have hEq := mem_singleton.mp (mem_filter.mp hv).1; subst hEq; have := (mem_filter.mp hv).2; omega))
              · exact (card_le_card (filter_subset _ _)).trans (by omega)
            have hxn_h2 : x ∉ ctx.A h2 := fun hxh2 => by
              have hsav3 : 3 ≤ ctx.saved U x := by
                have hsub : ({c1, c2, h2} : Finset (Fin 7)) ⊆ univ.filter fun c => c ∉ U ∧ x ∈ ctx.A c := fun c hc => by
                  rcases mem_insert.mp hc with rfl | h'; exact mem_filter.mpr ⟨mem_univ _, hc1nU, hPmA_sub1 (hsubPmA hxA)⟩
                  rcases mem_insert.mp h' with rfl | h''; exact mem_filter.mpr ⟨mem_univ _, hc2nU, hPmA_sub2 (hsubPmA hxA)⟩
                  rw [mem_singleton.mp h'']; exact mem_filter.mpr ⟨mem_univ _, hh2nU, hxh2⟩
                have hne1h : c1 ≠ h2 := fun h => disjoint_left.mp hdLH hc1L (h ▸ hh2H)
                have hne2h : c2 ≠ h2 := fun h => disjoint_left.mp hdLH hc2L (h ▸ hh2H)
                have hc := card_le_card hsub
                rw [card_insert_of_notMem (by simp [hne12, hne1h]), card_pair hne2h] at hc; exact hc
              refine hno cH hcHU (Or.inl fun b => ?_)
              by_cases hb0 : b = 0
              · subst hb0; rw [hx_eq]; exact Nat.le_zero.mpr (card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun v hv => by have hEq := mem_singleton.mp (mem_filter.mp hv).1; subst hEq; have := (mem_filter.mp hv).2; omega))
              · exact (card_le_card (filter_subset _ _)).trans (by omega)
            -- Let y be the unique element of (P \ A c0).erase x; then A h1 = {y} and A h2 = {y}!
            obtain ⟨y, hy_eq⟩ := card_eq_one.mp (by
              rw [card_erase_of_mem (hsubPmA hxA), card_sdiff_of_subset (ctx.hAsub c0), hP6, hA0_4] :
              ((ctx.P \ ctx.A c0).erase x).card = 1)
            have hym : y ∈ (ctx.P \ ctx.A c0).erase x := hy_eq.symm ▸ mem_singleton_self y
            have hyPmA : y ∈ ctx.P \ ctx.A c0 := mem_of_mem_erase hym
            have hAh1_y : y ∈ ctx.A h1 := by
              obtain ⟨z, hz_eq⟩ := card_eq_one.mp hAh1_1
              have hzA : z ∈ ctx.A h1 := hz_eq.symm ▸ mem_singleton_self z
              have hzPmA : z ∈ ctx.P \ ctx.A c0 := mem_sdiff.mpr ⟨ctx.hAsub h1 hzA, hHout_disj0 h1 hh1H hh1nU z hzA⟩
              have hzne : z ≠ x := fun h => hxn_h1 (h ▸ hzA)
              have hEq : z = y := mem_singleton.mp (hy_eq ▸ mem_erase.mpr ⟨hzne, hzPmA⟩)
              exact hEq ▸ hzA
            have hAh2_y : y ∈ ctx.A h2 := by
              obtain ⟨z, hz_eq⟩ := card_eq_one.mp hAh2_1
              have hzA : z ∈ ctx.A h2 := hz_eq.symm ▸ mem_singleton_self z
              have hzPmA : z ∈ ctx.P \ ctx.A c0 := mem_sdiff.mpr ⟨ctx.hAsub h2 hzA, hHout_disj0 h2 hh2H hh2nU z hzA⟩
              have hzne : z ≠ x := fun h => hxn_h2 (h ▸ hzA)
              have hEq : z = y := mem_singleton.mp (hy_eq ▸ mem_erase.mpr ⟨hzne, hzPmA⟩)
              exact hEq ▸ hzA
            -- Now need x = 3 (c1, c2, cH only) with x ∉ F => d4 x = 0!
            -- And need y >= 4 (c1, c2, h1, h2) => if y ∈ F then d2 y >= 10 => d4 y = 0, contradicting W0_P <= 1!
            -- So y ∉ F! Then F ⊆ A c0 => |F| = 2 => P6_F2_every_4blk_hits_P gives (S c1 ∩ P).card = 1, contradicting hS1_empty!!
            have hx_nd3 : ctx.need x = 3 := by
              rw [← ctx.hAdeg x (ctx.hAsub cH hxA)]
              have hEq : univ.filter (fun c => x ∈ ctx.A c) = {c1, c2, cH} := by
                ext c; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]; constructor
                · intro hxc
                  rcases ctx.hw_split c with h4 | h6
                  · have hcL : c ∈ ctx.Light := mem_filter.mpr ⟨mem_univ c, h4⟩
                    by_cases h0 : c = c0; exact absurd hxc (by rw [h0]; exact (mem_sdiff.mp (hsubPmA hxA)).2)
                    have hce : c ∈ ctx.Light.erase c0 := mem_erase.mpr ⟨h0, hcL⟩
                    rw [hLer_eq] at hce; rcases mem_insert.mp hce with rfl | h'; exact Or.inl rfl
                    exact Or.inr (Or.inl (mem_singleton.mp h'))
                  · by_cases hEq : c = cH; exact Or.inr (Or.inr hEq)
                    exfalso
                    have hce : c ∈ (ctx.Heavy.erase cH).filter fun z => (ctx.A z).Nonempty :=
                      mem_filter.mpr ⟨mem_erase.mpr ⟨hEq, mem_filter.mpr ⟨mem_univ c, h6⟩⟩, ⟨x, hxc⟩⟩
                    rw [hne_pair] at hce
                    rcases mem_insert.mp hce with rfl | h'; exact hxn_h1 hxc
                    rw [mem_singleton.mp h'] at hxc; exact hxn_h2 hxc
                · rintro (rfl | rfl | rfl)
                  · exact hPmA_sub1 (hsubPmA hxA)
                  · exact hPmA_sub2 (hsubPmA hxA)
                  · exact hxA
              have hne1H : c1 ≠ cH := fun h => disjoint_left.mp hdLH hc1L (h ▸ hcHH)
              have hne2H : c2 ≠ cH := fun h => disjoint_left.mp hdLH hc2L (h ▸ hcHH)
              rw [hEq, card_insert_of_notMem (by simp [hne12, hne1H]), card_pair hne2H]
            have hx_d40 : ctx.d4 x = 0 := by
              have hq3 := ctx.P_q_le3 (ctx.hAsub cH hxA); by_contra hne0
              have := (ctx.P6_need_parity (ctx.hAsub cH hxA) (by omega)).1 hxnF; omega
            have hy_nd4 : 4 ≤ ctx.need y := by
              rw [← ctx.hAdeg y (mem_sdiff.mp hyPmA).1]
              have hsub : ({c1, c2, h1, h2} : Finset (Fin 7)) ⊆ univ.filter fun c => y ∈ ctx.A c := fun c hc => by
                rcases mem_insert.mp hc with rfl | h'; exact mem_filter.mpr ⟨mem_univ _, hPmA_sub1 hyPmA⟩
                rcases mem_insert.mp h' with rfl | h''; exact mem_filter.mpr ⟨mem_univ _, hPmA_sub2 hyPmA⟩
                rcases mem_insert.mp h'' with rfl | h'''; exact mem_filter.mpr ⟨mem_univ _, hAh1_y⟩
                rw [mem_singleton.mp h''']; exact mem_filter.mpr ⟨mem_univ _, hAh2_y⟩
              have hne1h1 : c1 ≠ h1 := fun h => disjoint_left.mp hdLH hc1L (h ▸ hh1H)
              have hne1h2 : c1 ≠ h2 := fun h => disjoint_left.mp hdLH hc1L (h ▸ hh2H)
              have hne2h1 : c2 ≠ h1 := fun h => disjoint_left.mp hdLH hc2L (h ▸ hh1H)
              have hne2h2 : c2 ≠ h2 := fun h => disjoint_left.mp hdLH hc2L (h ▸ hh2H)
              have hc := card_le_card hsub
              rw [card_insert_of_notMem (by simp [hne12, hne1h1, hne1h2]),
                  card_insert_of_notMem (by simp [hne2h1, hne2h2]), card_pair hne12H] at hc; exact hc
            have hynF : y ∉ ctx.F := fun hyF => by
              have hnd := ctx.hneed_def y; rw [if_pos (mem_sdiff.mp hyPmA).1, if_pos hyF] at hnd
              change ctx.need y = ctx.d2 y - 6 at hnd
              have hq3 := ctx.P_q_le3 (mem_sdiff.mp hyPmA).1; have hd12 := ctx.deg12 y
              have hy_d40 : ctx.d4 y = 0 := by omega
              have hW0_1 : (ctx.P.filter fun v => ctx.d4 v = 0).card ≤ 1 := by have := ctx.two_W0P_add_P_le9; omega
              have hsub : ({x, y} : Finset (Fin 13)) ⊆ ctx.P.filter fun v => ctx.d4 v = 0 := fun v hv => by
                rcases mem_insert.mp hv with rfl | hv'; exact mem_filter.mpr ⟨ctx.hAsub cH hxA, hx_d40⟩
                rw [mem_singleton.mp hv']; exact mem_filter.mpr ⟨(mem_sdiff.mp hyPmA).1, hy_d40⟩
              have hc := card_le_card hsub; rw [card_pair (mem_erase.mp hym).1.symm] at hc; omega
            have hF2eq : ctx.F.card = 2 := by
              have hsub : ctx.F ⊆ ctx.A c0 ∩ ctx.F := fun f hf => by
                refine mem_inter.mpr ⟨?_, hf⟩
                by_contra hn0
                have hfPmA : f ∈ ctx.P \ ctx.A c0 := mem_sdiff.mpr ⟨ctx.hFsub hf, hn0⟩
                have hfne : f ≠ x := fun h => hxnF (h ▸ hf)
                have hEq : f = y := mem_singleton.mp (hy_eq ▸ mem_erase.mpr ⟨hfne, hfPmA⟩)
                exact hynF (hEq ▸ hf)
              have := (card_le_card hsub).trans (by omega : (ctx.A c0 ∩ ctx.F).card ≤ 2); omega
            have hS1_1 := (ctx.P6_F2_every_4blk_hits_P hP6 hF2eq).2 c1 hw1_4
            obtain ⟨z, hzm⟩ := card_pos.mp (by omega : 0 < (ctx.S c1 ∩ ctx.P).card)
            exact hS1_empty z (mem_inter.mp hzm).2 (mem_inter.mp hzm).1
        · -- |A cH| = 2 => A cH = P \ A c0!
          have hAH2 : (ctx.A cH).card = 2 := by omega
          by_cases hw6 : ctx.w cH = 6
          · -- Every v ∈ A cH has saved >= 2 => score >= 2 = |A cH| => cH peels!
            refine hno cH hcHU (Or.inl fun b => ?_)
            by_cases hb2 : 2 ≤ b; exact (card_le_card (filter_subset _ _)).trans (by omega)
            have h0 : ((ctx.A cH).filter fun v => ctx.score U cH v ≤ b).card = 0 := by
              rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro v hv
              have hms := ctx.master_score hcHU (mem_filter.mp hv).1
              have hs2 := hsav2_all v (mem_filter.mp hv).1; have := (mem_filter.mp hv).2; omega
            omega
          · -- w cH >= 7! Since HA <= 3 and |A cH| = 2, at most ONE other heavy color has nonempty A (size 1)!
            -- Since aH = 2, Heavy has >= 2 w=6 colors (3 if w cH = 8!).
            -- If w cH = 8: >= 2 w=6 colors are empty => no_two_empty_w6_of_A3!
            -- If w cH = 7: ONE w=6 color h1 has |A h1| = 1 (else 2 empty w=6 => no_two_empty_w6_of_A3)!
            -- h1 ∉ U (hno_w6_a1), so A h1 = {v1} ⊆ P \ A c0 = A cH!
            -- Then saved U v1 >= 3 (score U cH v1 >= 2) AND v2 ∈ (A cH).erase v1 has saved >= 2 (score >= 1) => cH peels!
            have hHA_le3 : ∑ c ∈ ctx.Heavy, (ctx.A c).card ≤ 3 := by omega
            have hsp_HA := add_sum_erase ctx.Heavy (fun c => (ctx.A c).card) hcHH
            have hex_h1 : ∃ h1 ∈ ctx.Heavy.erase cH, ctx.w h1 = 6 ∧ (ctx.A h1).card = 1 := by
              by_contra hnone; push Not at hnone
              have h2w6 := ctx.heavy4_two_w6_of_a2 hH4 haH2
              have hsub : ctx.Heavy.filter (fun c => ctx.w c = 6) ⊆ ctx.Heavy.filter fun c => ctx.w c = 6 ∧ ctx.A c = ∅ := fun c hc => by
                have hcH' := (mem_filter.mp hc).1; have hw6' := (mem_filter.mp hc).2
                have hne : c ≠ cH := fun h => hw6 (h ▸ hw6')
                refine mem_filter.mpr ⟨hcH', hw6', ?_⟩
                rw [← card_eq_zero]
                have hle1 : (ctx.A c).card ≤ 1 := by
                  have := single_le_sum (s := ctx.Heavy.erase cH) (f := fun x => (ctx.A x).card) (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨hne, hcH'⟩)
                  omega
                by_contra hne0; exact hnone c (mem_erase.mpr ⟨hne, hcH'⟩) hw6' (by omega)
              exact ctx.no_two_empty_w6_of_A3 hP4 (c0 := c0) (by omega) (by omega) (h2w6.trans (card_le_card hsub))
            obtain ⟨h1, hh1e, hwh1_6, hAh1_1⟩ := hex_h1
            have hh1H := mem_of_mem_erase hh1e
            have hw7 : ctx.w cH = 7 := by
              by_contra hne7
              have hw8 : ctx.w cH = 8 := by dsimp only [W] at hWH8; omega
              have haH_2 : ctx.a cH = 2 := by have := (hHchar cH hcHH).2.1; omega
              have hsp_a := add_sum_erase ctx.Heavy ctx.a hcHH
              have hall6 : ∀ c ∈ ctx.Heavy.erase cH, ctx.w c = 6 := fun c hc => by
                have ha0 : ctx.a c = 0 := by have := single_le_sum (s := ctx.Heavy.erase cH) (f := ctx.a) (fun _ _ => Nat.zero_le _) hc; omega
                have := (hHchar c (mem_of_mem_erase hc)).2.1; omega
              have hsub : (ctx.Heavy.erase cH).erase h1 ⊆ ctx.Heavy.filter fun c => ctx.w c = 6 ∧ ctx.A c = ∅ := fun c hc => by
                have hce := mem_of_mem_erase hc; have hcH' := mem_of_mem_erase hce
                refine mem_filter.mpr ⟨hcH', hall6 c hce, ?_⟩
                rw [← card_eq_zero]
                have hsp2 := add_sum_erase (ctx.Heavy.erase cH) (fun x => (ctx.A x).card) hh1e
                have := single_le_sum (s := (ctx.Heavy.erase cH).erase h1) (f := fun x => (ctx.A x).card) (fun _ _ => Nat.zero_le _) hc
                omega
              have hc2 : 2 ≤ ((ctx.Heavy.erase cH).erase h1).card := by
                rw [card_erase_of_mem hh1e, card_erase_of_mem hcHH, hH4]
              exact ctx.no_two_empty_w6_of_A3 hP4 (c0 := c0) (by omega) (by omega) (hc2.trans (card_le_card hsub))
            have hh1nU : h1 ∉ U := fun hU => hno_w6_a1 h1 (mem_inter.mpr ⟨hU, hh1H⟩) hwh1_6 hAh1_1
            obtain ⟨v1, hv1_eq⟩ := card_eq_one.mp hAh1_1
            have hv1_h1 : v1 ∈ ctx.A h1 := hv1_eq.symm ▸ mem_singleton_self v1
            have hAH_eq : ctx.A cH = ctx.P \ ctx.A c0 :=
              eq_of_subset_of_card_le hsubPmA (by rw [card_sdiff_of_subset (ctx.hAsub c0), hP6, hA0_4, hAH2])
            have hv1_H : v1 ∈ ctx.A cH := hAH_eq.symm ▸ mem_sdiff.mpr ⟨ctx.hAsub h1 hv1_h1, hHout_disj0 h1 hh1H hh1nU v1 hv1_h1⟩
            have hsav3 : 3 ≤ ctx.saved U v1 := by
              have hsub : ({c1, c2, h1} : Finset (Fin 7)) ⊆ univ.filter fun c => c ∉ U ∧ v1 ∈ ctx.A c := fun c hc => by
                rcases mem_insert.mp hc with rfl | h'; exact mem_filter.mpr ⟨mem_univ _, hc1nU, hPmA_sub1 (hsubPmA hv1_H)⟩
                rcases mem_insert.mp h' with rfl | h''; exact mem_filter.mpr ⟨mem_univ _, hc2nU, hPmA_sub2 (hsubPmA hv1_H)⟩
                rw [mem_singleton.mp h'']; exact mem_filter.mpr ⟨mem_univ _, hh1nU, hv1_h1⟩
              have hne1h : c1 ≠ h1 := fun h => disjoint_left.mp hdLH hc1L (h ▸ hh1H)
              have hne2h : c2 ≠ h1 := fun h => disjoint_left.mp hdLH hc2L (h ▸ hh1H)
              have hc := card_le_card hsub
              rw [card_insert_of_notMem (by simp [hne12, hne1h]), card_pair hne2h] at hc; exact hc
            have hsc_v1 : 2 ≤ ctx.score U cH v1 := by have := ctx.master_score hcHU hv1_H; omega
            have hsc_all1 : ∀ v ∈ ctx.A cH, 1 ≤ ctx.score U cH v := fun v hv => by
              have := ctx.master_score hcHU hv; have := hsav2_all v hv; omega
            refine hno cH hcHU (Or.inl fun b => ?_)
            by_cases hb2 : 2 ≤ b; exact (card_le_card (filter_subset _ _)).trans (by omega)
            by_cases hb1 : b = 1
            · subst hb1
              have hsub : (ctx.A cH).filter (fun v => ctx.score U cH v ≤ 1) ⊆ (ctx.A cH).erase v1 := fun v hv =>
                mem_erase.mpr ⟨fun h => by subst h; have := (mem_filter.mp hv).2; omega, (mem_filter.mp hv).1⟩
              have hc := card_le_card hsub; rw [card_erase_of_mem hv1_H, hAH2] at hc; omega
            · have hb0 : b = 0 := by omega
              subst hb0
              have h0 : ((ctx.A cH).filter fun v => ctx.score U cH v ≤ 0).card = 0 := by
                rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro v hv
                have := hsc_all1 v (mem_filter.mp hv).1; have := (mem_filter.mp hv).2; omega
              omega

-- ============================================================================
-- Branch 3f: Heavy.card = 4, UL.card = 2, w c0 = 4, ∑_H |A| >= 1, aH = 2
-- ============================================================================
set_option maxHeartbeats 1200000 in
lemma P6_K0_H4_HA_pos_aH2_UL2 (ctx : CtxH2) {U : Finset (Fin 7)} (hUsub : U ⊆ ctx.Active)
    (hP6 : ctx.P.card = 6) (hno : ∀ c ∈ U, ¬ ctx.CanLast U c)
    (hall8L : ∀ c ∈ U ∩ ctx.Light, 8 ≤ ctx.W c)
    {c0 : Fin 7} (hc0U : c0 ∈ U) (hc0L : c0 ∈ ctx.Light) (hW0_8 : ctx.W c0 = 8)
    (hK0 : ∀ c ∈ ctx.Light, c ∉ U → 7 ≤ ctx.W c)
    (hH4 : ctx.Heavy.card = 4) (hL3 : ctx.Light.card = 3)
    (hUL2 : (U ∩ ctx.Light).card = 2) (hw0_4 : ctx.w c0 = 4)
    (hHA_pos : 1 ≤ ∑ cH ∈ ctx.Heavy, (ctx.A cH).card)
    (haH2 : ∑ cH ∈ ctx.Heavy, ctx.a cH = 2) : False := by
  have hP4 : 4 ≤ ctx.P.card := by omega
  have hF2 : 2 ≤ ctx.F.card := ctx.hF_ge2 hP4
  have hsum51 : ∑ c : Fin 7, ctx.W c ≤ 51 := ctx.sumW_P5 (by omega)
  have hW0_1 : (ctx.P.filter fun v => ctx.d4 v = 0).card ≤ 1 := by have := ctx.two_W0P_add_P_le9; omega
  have hA0_4 : (ctx.A c0).card = 4 := by dsimp only [W] at hW0_8; omega
  have hsw_nd : ∑ c : Fin 7, ctx.W c = 38 + ∑ v ∈ ctx.P, ctx.need v := ctx.sumW_eq_need
  obtain ⟨_, _, _, hH4_f⟩ := ctx.heavy_profile_6
  obtain ⟨hHsum, _, hHchar⟩ := hH4_f hH4
  have huLH : ctx.Light ∪ ctx.Heavy = univ := by
    ext c; simp only [Light, Heavy, mem_union, mem_filter, mem_univ, true_and, iff_true]; exact ctx.hw_split c
  have hdLH : Disjoint ctx.Light ctx.Heavy := disjoint_left.mpr fun c h1 h2 => by
    have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hsum_all : ∑ c : Fin 7, ctx.W c = ∑ cL ∈ ctx.Light, ctx.W cL + ∑ cH ∈ ctx.Heavy, ctx.w cH + ∑ cH ∈ ctx.Heavy, (ctx.A cH).card := by
    have h1 : ∑ c : Fin 7, ctx.W c = ∑ cL ∈ ctx.Light, ctx.W cL + ∑ cH ∈ ctx.Heavy, ctx.W cH := by
      conv_lhs => rw [← huLH]; exact sum_union hdLH
    have h2 : ∑ cH ∈ ctx.Heavy, ctx.W cH = ∑ cH ∈ ctx.Heavy, ctx.w cH + ∑ cH ∈ ctx.Heavy, (ctx.A cH).card := by
      dsimp only [W]; exact sum_add_distrib
    omega
  -- All 3 Light colors have a = 1, w = 4!
  have hall_L_w4 : ∀ cL ∈ ctx.Light, ctx.a cL = 1 ∧ ctx.w cL = 4 := by
    have hsum_aL : ∑ cL ∈ ctx.Light, ctx.a cL = 3 := by
      have hsp : ∑ c : Fin 7, ctx.a c = ∑ cL ∈ ctx.Light, ctx.a cL + ∑ cH ∈ ctx.Heavy, ctx.a cH := by
        conv_lhs => rw [← huLH]; exact sum_union hdLH
      have := ctx.hsum_a; omega
    have ha_le1 : ∀ cL ∈ ctx.Light, ctx.a cL ≤ 1 := fun cL hcL => by
      have := (mem_filter.mp hcL).2; have := ctx.hw_ab cL; omega
    intro cL hcL
    have ha1 : ctx.a cL = 1 := by
      by_contra hne; have ha0 : ctx.a cL = 0 := by have := ha_le1 cL hcL; omega
      have hsp := add_sum_erase ctx.Light ctx.a hcL
      have hrest : ∑ x ∈ ctx.Light.erase cL, ctx.a x ≤ 2 := by
        calc _ ≤ ∑ _x ∈ ctx.Light.erase cL, 1 := sum_le_sum fun x hx => ha_le1 x (mem_of_mem_erase hx)
          _ = 2 := by rw [sum_const, smul_eq_mul, mul_one, card_erase_of_mem hcL, hL3]
      omega
    exact ⟨ha1, by have := ctx.hw_ab cL; have := (mem_filter.mp hcL).2; omega⟩
  let UL := U ∩ ctx.Light
  have hUL_sub : UL ⊆ ctx.Light := inter_subset_right
  have hc0UL : c0 ∈ UL := mem_inter.mpr ⟨hc0U, hc0L⟩
  have hL_diff1 : (ctx.Light \ UL).card = 1 := by rw [card_sdiff_of_subset hUL_sub, hL3, hUL2]
  obtain ⟨c2, hc2_eq⟩ := card_eq_one.mp hL_diff1
  have hc2m : c2 ∈ ctx.Light \ UL := hc2_eq.symm ▸ mem_singleton_self c2
  have hc2L : c2 ∈ ctx.Light := (mem_sdiff.mp hc2m).1
  have hc2nU : c2 ∉ U := fun hU => (mem_sdiff.mp hc2m).2 (mem_inter.mpr ⟨hU, hc2L⟩)
  have hne20 : c2 ≠ c0 := fun h => hc2nU (h ▸ hc0U)
  have hUL_er1 : (UL.erase c0).card = 1 := by rw [card_erase_of_mem hc0UL, hUL2]
  obtain ⟨c1, hc1_eq⟩ := card_eq_one.mp hUL_er1
  have hc1m : c1 ∈ UL.erase c0 := hc1_eq.symm ▸ mem_singleton_self c1
  have hne10 : c1 ≠ c0 := (mem_erase.mp hc1m).1
  have hc1U : c1 ∈ U := (mem_inter.mp (mem_of_mem_erase hc1m)).1
  have hc1L : c1 ∈ ctx.Light := (mem_inter.mp (mem_of_mem_erase hc1m)).2
  have hne21 : c2 ≠ c1 := fun h => hc2nU (h ▸ hc1U)
  have hL_eq : ctx.Light = {c0, c1, c2} := by
    have hsub : ({c0, c1, c2} : Finset (Fin 7)) ⊆ ctx.Light := by
      intro c hc; rcases mem_insert.mp hc with rfl | h'; exact hc0L
      rcases mem_insert.mp h' with rfl | h''; exact hc1L; rw [mem_singleton.mp h'']; exact hc2L
    refine (eq_of_subset_of_card_le hsub ?_).symm
    rw [card_insert_of_notMem (by simp [hne10.symm, hne20.symm]), card_pair hne21.symm, hL3]
  have hw1_4 := (hall_L_w4 c1 hc1L).2; have hw2_4 := (hall_L_w4 c2 hc2L).2
  have hW1_ge8 : 8 ≤ ctx.W c1 := hall8L c1 (mem_of_mem_erase hc1m)
  have hW2_ge7 : 7 ≤ ctx.W c2 := hK0 c2 hc2L hc2nU
  have hsumL_sp : ∑ cL ∈ ctx.Light, ctx.W cL = 8 + ctx.W c1 + ctx.W c2 := by
    rw [hL_eq, sum_insert (by simp [hne10.symm, hne20.symm]), sum_pair hne21.symm, hW0_8]; omega
  -- Case 1: sumL = 24 (HA = 1, sumW = 51 => sum_need = 13, ∃ empty w=6 color cH0!)
  by_cases hsumL24 : ∑ cL ∈ ctx.Light, ctx.W cL = 24
  · have hHA1 : ∑ cH ∈ ctx.Heavy, (ctx.A cH).card = 1 := by omega
    have hsum_need13 : ∑ v ∈ ctx.P, ctx.need v = 13 := by omega
    obtain ⟨cH1, hcH1H, hAH1_pos⟩ : ∃ cH1 ∈ ctx.Heavy, 1 ≤ (ctx.A cH1).card := by
      by_contra h0; push Not at h0
      have : ∑ cH ∈ ctx.Heavy, (ctx.A cH).card = 0 := sum_eq_zero fun c hc => by have := h0 c hc; omega
      omega
    have hAH1_1 : (ctx.A cH1).card = 1 := by
      have := single_le_sum (s := ctx.Heavy) (f := fun x => (ctx.A x).card) (fun _ _ => Nat.zero_le _) hcH1H; omega
    have hotherH0 : ∀ cH ∈ ctx.Heavy, cH ≠ cH1 → ctx.A cH = ∅ := fun cH hcH hne => by
      rw [← card_eq_zero]
      have hsp := add_sum_erase ctx.Heavy (fun x => (ctx.A x).card) hcH1H
      have := single_le_sum (s := ctx.Heavy.erase cH1) (f := fun x => (ctx.A x).card) (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨hne, hcH⟩)
      omega
    have h2w6 := ctx.heavy4_two_w6_of_a2 hH4 haH2
    obtain ⟨cH0, hcH0H, hwH0_6, hAH0⟩ : ∃ cH0 ∈ ctx.Heavy, ctx.w cH0 = 6 ∧ ctx.A cH0 = ∅ := by
      obtain ⟨cH0, hcH0m⟩ := card_pos.mp (by
        have hle := card_erase_le (s := ctx.Heavy.filter fun c => ctx.w c = 6) (a := cH1)
        by_cases hm : cH1 ∈ ctx.Heavy.filter fun c => ctx.w c = 6
        · rw [card_erase_of_mem hm]; omega
        · rw [erase_eq_of_notMem hm]; omega : 0 < ((ctx.Heavy.filter fun c => ctx.w c = 6).erase cH1).card)
      have hne := (mem_erase.mp hcH0m).1; have hf := mem_of_mem_erase hcH0m
      exact ⟨cH0, (mem_filter.mp hf).1, (mem_filter.mp hf).2, hotherH0 cH0 (mem_filter.mp hf).1 hne⟩
    -- Subcase 1a: W c2 = 8 (W c1 = 8, |A c2| = 4 => all 3 Light have W = 8)!
    by_cases hW2_8 : ctx.W c2 = 8
    · have hA2_4 : (ctx.A c2).card = 4 := by dsimp only [W] at hW2_8; omega
      have hI02 : 2 ≤ (ctx.A c0 ∩ ctx.A c2).card := by
        have hu := card_union_add_card_inter (ctx.A c0) (ctx.A c2)
        have hle := card_le_card (union_subset (ctx.hAsub c0) (ctx.hAsub c2)); omega
      have hallL8 : ∀ cL ∈ ctx.Light, 8 ≤ ctx.W cL := fun cL hcL => by
        rw [hL_eq] at hcL; rcases mem_insert.mp hcL with rfl | h'; omega
        rcases mem_insert.mp h' with rfl | h''; omega; rw [mem_singleton.mp h'']; omega
      have hd41_ub : ∀ v ∈ ctx.P, ctx.d4 v = 1 → ctx.need v + (if v ∈ ctx.F then 1 else 0) ≤ 2 := fun v hvP hd41 => by
        by_cases hexL : ∃ cL ∈ ctx.Light, v ∈ ctx.A cL
        · obtain ⟨cL, hcLL, hvAL⟩ := hexL
          have hhit := ctx.P6_empty_w6_hit hwH0_6 hAH0 (hallL8 cL hcLL) hvAL hd41
          split_ifs at hhit ⊢ <;> omega
        · push Not at hexL
          have hnd_le1 : ctx.need v ≤ 1 := by
            rw [← ctx.hAdeg v hvP]
            have hsub : univ.filter (fun c => v ∈ ctx.A c) ⊆ {cH1} := fun c hc => by
              rcases ctx.hw_split c with h4 | h6
              · exact absurd (mem_filter.mp hc).2 (hexL c (mem_filter.mpr ⟨mem_univ c, h4⟩))
              · by_cases hEq : c = cH1; exact mem_singleton.mpr hEq
                exfalso; have hmA := (mem_filter.mp hc).2; rw [hotherH0 c (mem_filter.mpr ⟨mem_univ c, h6⟩) hEq] at hmA; exact notMem_empty _ hmA
            exact (card_le_card hsub).trans (by simp)
          split_ifs <;> omega
      -- Must have W0_P = 1 (v0) with need v0 = 4, v0 ∈ F, v0 ∈ A c0 ∩ A c2 => score U c0 v0 >= 4, and |A c0 ∩ A c2| >= 2 kills c0!
      have hW0_ne : (ctx.P.filter fun v => ctx.d4 v = 0).Nonempty := by
        by_contra h0
        have h1 := sum_le_sum fun v hv => hd41_ub v hv (by
          have hq3 := ctx.P_q_le3 hv; by_contra hne1; exact h0 ⟨v, mem_filter.mpr ⟨hv, by omega⟩⟩)
        rw [sum_add_distrib] at h1
        have hFsum : ∑ v ∈ ctx.P, (if v ∈ ctx.F then (1 : ℕ) else 0) = ctx.F.card := by
          rw [sum_boole, Nat.cast_id]; congr 1; ext v; simp only [mem_filter]; exact and_iff_right_iff_imp.mpr fun h => ctx.hFsub h
        rw [hFsum] at h1; simp [hP6] at h1; omega
      obtain ⟨v0, hv0m⟩ := hW0_ne
      have hv0P := (mem_filter.mp hv0m).1; have hv0_d40 := (mem_filter.mp hv0m).2
      have hother_d41 : ∀ v ∈ ctx.P.erase v0, ctx.d4 v = 1 := fun v hv => by
        have hvP := mem_of_mem_erase hv; have hne := (mem_erase.mp hv).1; have hq3 := ctx.P_q_le3 hvP
        by_contra hne1
        have hsub : ({v0, v} : Finset (Fin 13)) ⊆ ctx.P.filter fun x => ctx.d4 x = 0 := fun x hx => by
          rcases mem_insert.mp hx with rfl | hx'; exact hv0m
          rw [mem_singleton.mp hx']; exact mem_filter.mpr ⟨hvP, by omega⟩
        have hc := card_le_card hsub; rw [card_pair hne.symm] at hc; omega
      have hrest_ub : ∑ v ∈ ctx.P.erase v0, ctx.need v + (ctx.F.erase v0).card ≤ 10 := by
        have h1 := sum_le_sum fun v hv => hd41_ub v (mem_of_mem_erase hv) (hother_d41 v hv)
        rw [sum_add_distrib] at h1
        have hFsum : ∑ v ∈ ctx.P.erase v0, (if v ∈ ctx.F then (1 : ℕ) else 0) = (ctx.F.erase v0).card := by
          rw [sum_boole, Nat.cast_id]; congr 1; ext v; simp only [mem_filter, mem_erase]
          exact ⟨fun ⟨⟨hne, _⟩, hf⟩ => ⟨hne, hf⟩, fun ⟨hne, hf⟩ => ⟨⟨hne, ctx.hFsub hf⟩, hf⟩⟩
        have hcer : (ctx.P.erase v0).card = 5 := by rw [card_erase_of_mem hv0P, hP6]
        rw [hFsum] at h1; simp [hcer] at h1; omega
      have hv0_nd_ub : ctx.need v0 ≤ 4 := by
        rw [← ctx.hAdeg v0 hv0P]
        have hsub : univ.filter (fun c => v0 ∈ ctx.A c) ⊆ insert cH1 ctx.Light := fun c hc => by
          rcases ctx.hw_split c with h4 | h6
          · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ c, h4⟩)
          · by_cases hEq : c = cH1; exact mem_insert.mpr (Or.inl hEq)
            exfalso; have hmA := (mem_filter.mp hc).2; rw [hotherH0 c (mem_filter.mpr ⟨mem_univ c, h6⟩) hEq] at hmA; exact notMem_empty _ hmA
        exact (card_le_card hsub).trans (by rw [card_insert_of_notMem (fun h => disjoint_left.mp hdLH h hcH1H), hL3])
      have hsp_nd := add_sum_erase ctx.P ctx.need hv0P
      have hFer_ge1 : 1 ≤ (ctx.F.erase v0).card := by
        by_cases hv0F : v0 ∈ ctx.F; rw [card_erase_of_mem hv0F]; omega; rw [erase_eq_of_notMem hv0F]; omega
      have hv0_nd4 : ctx.need v0 = 4 := by omega
      have hv0F : v0 ∈ ctx.F := by by_contra hnF; rw [erase_eq_of_notMem hnF] at hrest_ub; omega
      have hv0_in02 : v0 ∈ ctx.A c0 ∧ v0 ∈ ctx.A c2 := by
        have hsub : univ.filter (fun c => v0 ∈ ctx.A c) ⊆ insert cH1 ctx.Light := fun c hc => by
          rcases ctx.hw_split c with h4 | h6
          · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ c, h4⟩)
          · by_cases hEq : c = cH1; exact mem_insert.mpr (Or.inl hEq)
            exfalso; have hmA := (mem_filter.mp hc).2; rw [hotherH0 c (mem_filter.mpr ⟨mem_univ c, h6⟩) hEq] at hmA; exact notMem_empty _ hmA
        have hEq : univ.filter (fun c => v0 ∈ ctx.A c) = insert cH1 ctx.Light :=
          eq_of_subset_of_card_le hsub (by rw [ctx.hAdeg v0 hv0P, hv0_nd4, card_insert_of_notMem (fun h => disjoint_left.mp hdLH h hcH1H), hL3])
        exact ⟨(mem_filter.mp (show c0 ∈ univ.filter (fun c => v0 ∈ ctx.A c) by rw [hEq]; exact mem_insert_of_mem hc0L)).2, (mem_filter.mp (show c2 ∈ univ.filter (fun c => v0 ∈ ctx.A c) by rw [hEq]; exact mem_insert_of_mem hc2L)).2⟩
      obtain ⟨v2, hv2m⟩ := card_pos.mp (by rw [card_erase_of_mem (mem_inter.mpr hv0_in02)]; omega :
        0 < ((ctx.A c0 ∩ ctx.A c2).erase v0).card)
      have hv2_0 := (mem_inter.mp (mem_of_mem_erase hv2m)).1; have hv2_2 := (mem_inter.mp (mem_of_mem_erase hv2m)).2
      have hsav0 : 1 ≤ ctx.saved U v0 := card_pos.mpr ⟨c2, mem_filter.mpr ⟨mem_univ c2, hc2nU, hv0_in02.2⟩⟩
      have hsav2 : 1 ≤ ctx.saved U v2 := card_pos.mpr ⟨c2, mem_filter.mpr ⟨mem_univ c2, hc2nU, hv2_2⟩⟩
      have hms0 := ctx.master_score hc0U hv0_in02.1; rw [if_pos hv0F] at hms0
      have hms2 := ctx.master_score hc0U hv2_0
      exact ctx.P6_W8_no_2good hno hc0U hW0_8 hv0_in02.1 hv2_0 (mem_erase.mp hv2m).1.symm (by omega) (by omega)
    · -- Subcase 1b: W c1 = 9 (|A c1| = 5), W c2 = 7 (|A c2| = 3)!
      -- Move1(c1 -> c2) forces A c1 ⊆ S c2 ∪ A c2 => |S c2 ∩ P| >= 2 => |F| >= 3!
      -- Then ∑_P (need + [F]) = 13 + |F| >= 16, whereas empty w=6 bounds it <= 15!
      have hW1_9 : ctx.W c1 = 9 := by omega
      have hW2_7 : ctx.W c2 = 7 := by omega
      have hA1_5 : (ctx.A c1).card = 5 := by dsimp only [W] at hW1_9; omega
      have hA2_3 : (ctx.A c2).card = 3 := by dsimp only [W] at hW2_7; omega
      have hA1_sub : ctx.A c1 ⊆ ctx.S c2 ∪ ctx.A c2 := fun v hv => by
        by_cases hvS : v ∈ ctx.S c2; exact mem_union_left _ hvS
        by_cases hvA : v ∈ ctx.A c2; exact mem_union_right _ hvA
        exfalso
        have hav := ctx.avail_light_ge2 (ctx.hAsub c1 hv) (by omega) hvS
        have hm := ctx.move1 hv hvS hvA (by omega); omega
      have hSc2_ge2 : 2 ≤ (ctx.S c2 ∩ ctx.P).card := by
        have hsub : ctx.A c1 \ ctx.A c2 ⊆ ctx.S c2 ∩ ctx.P := fun v hv => by
          have hv1 := (mem_sdiff.mp hv).1; have hn2 := (mem_sdiff.mp hv).2
          rcases mem_union.mp (hA1_sub hv1) with hS | hA
          · exact mem_inter.mpr ⟨hS, ctx.hAsub c1 hv1⟩
          · exact absurd hA hn2
        have hc : 2 ≤ (ctx.A c1 \ ctx.A c2).card := by
          have := card_sdiff_add_card_inter (ctx.A c1) (ctx.A c2)
          have hle := card_le_card (inter_subset_right (s₁ := ctx.A c1) (s₂ := ctx.A c2)); omega
        exact hc.trans (card_le_card hsub)
      have hF_ge3 : 3 ≤ ctx.F.card := by
        have ha2_1 : ctx.a c2 = 1 := (hall_L_w4 c2 hc2L).1
        obtain ⟨B, hB_eq⟩ := card_eq_one.mp (by rw [← ctx.ha_def c2]; exact ha2_1 :
          (ctx.L3.attach.filter fun X => ctx.c3 X = c2 ∧ X.1.card = 4).card = 1)
        have hBm : B ∈ ctx.L3.attach.filter fun X => ctx.c3 X = c2 ∧ X.1.card = 4 := hB_eq.symm ▸ mem_singleton_self B
        have hsing : (ctx.L3.attach.filter fun X => ctx.c3 X = c2) = {B} := by
          obtain ⟨B', hB'⟩ := card_eq_one.mp (ctx.hlight_sing c2 (by omega))
          have hEq : B = B' := mem_singleton.mp (hB' ▸ mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp hBm).2.1⟩)
          exact hEq ▸ hB'
        have hS_eq : ctx.S c2 = B.1 := by rw [ctx.hS_def c2, hsing, singleton_biUnion]
        rw [hS_eq] at hSc2_ge2
        have := ctx.hF_blk B.1 (mem_filter.mpr ⟨(mem_filter.mp B.2).1, (mem_filter.mp hBm).2.2⟩) hSc2_ge2; omega
      have hsum_ge16 : 16 ≤ ∑ v ∈ ctx.P, (ctx.need v + if v ∈ ctx.F then 1 else 0) := by
        rw [sum_add_distrib]
        have hFsum : ∑ v ∈ ctx.P, (if v ∈ ctx.F then (1 : ℕ) else 0) = ctx.F.card := by
          rw [sum_boole, Nat.cast_id]; congr 1; ext v; simp only [mem_filter]; exact and_iff_right_iff_imp.mpr fun h => ctx.hFsub h
        rw [hFsum]; omega
      -- P \ A c1 = {p0} (size 1)! On A c1, every d4=1 vertex has need + [F] <= 2!
      obtain ⟨p0, hp0_eq⟩ := card_eq_one.mp (by rw [card_sdiff_of_subset (ctx.hAsub c1), hP6, hA1_5] : (ctx.P \ ctx.A c1).card = 1)
      have hp0P : p0 ∈ ctx.P := (mem_sdiff.mp (hp0_eq.symm ▸ mem_singleton_self p0)).1
      have hp0n1 : p0 ∉ ctx.A c1 := (mem_sdiff.mp (hp0_eq.symm ▸ mem_singleton_self p0)).2
      have hP_eq_ins : ctx.P = insert p0 (ctx.A c1) := by
        ext v; simp only [mem_insert]; constructor
        · intro hvP; by_cases hv1 : v ∈ ctx.A c1; exact Or.inr hv1
          exact Or.inl (mem_singleton.mp (hp0_eq ▸ mem_sdiff.mpr ⟨hvP, hv1⟩))
        · rintro (rfl | hv1); exact hp0P; exact ctx.hAsub c1 hv1
      have hp0_ub : ctx.need p0 ≤ 2 + (if p0 ∈ ctx.A cH1 then 1 else 0) := by
        rw [← ctx.hAdeg p0 hp0P]
        have hsub : univ.filter (fun c => p0 ∈ ctx.A c) ⊆ {c0, c2} ∪ (if p0 ∈ ctx.A cH1 then {cH1} else ∅) := fun c hc => by
          rcases ctx.hw_split c with h4 | h6
          · have hcL : c ∈ ctx.Light := mem_filter.mpr ⟨mem_univ c, h4⟩; rw [hL_eq] at hcL
            rcases mem_insert.mp hcL with rfl | h'; exact mem_union_left _ (mem_insert_self _ _)
            rcases mem_insert.mp h' with rfl | h''; exact absurd (mem_filter.mp hc).2 hp0n1
            rw [mem_singleton.mp h'']; exact mem_union_left _ (mem_insert_of_mem (mem_singleton_self _))
          · by_cases hEq : c = cH1
            · rw [hEq] at hc ⊢; rw [if_pos (mem_filter.mp hc).2]; exact mem_union_right _ (mem_singleton_self _)
            · exfalso; have hmA := (mem_filter.mp hc).2; rw [hotherH0 c (mem_filter.mpr ⟨mem_univ c, h6⟩) hEq] at hmA; exact notMem_empty _ hmA
        have h1 := (card_le_card hsub).trans (card_union_le _ _)
        have h2 : ({c0, c2} : Finset (Fin 7)).card ≤ 2 := card_le_two
        split_ifs at h1 ⊢ <;> simp at h1 <;> omega
      have hA1_d41_ub : ∀ v ∈ ctx.A c1, ctx.d4 v = 1 → ctx.need v + (if v ∈ ctx.F then 1 else 0) ≤ 2 := fun v hv1 hd41 => by
        have hhit := ctx.P6_empty_w6_hit hwH0_6 hAH0 (by omega : 8 ≤ ctx.W c1) hv1 hd41
        split_ifs at hhit ⊢ <;> omega
      by_cases hexW0 : ∃ v0 ∈ ctx.A c1, ctx.d4 v0 = 0
      · obtain ⟨v0, hv0_1, hv0_d40⟩ := hexW0
        have hv0_ne : v0 ≠ p0 := fun h => hp0n1 (h ▸ hv0_1)
        have hother_d41 : ∀ v ∈ (ctx.A c1).erase v0, ctx.d4 v = 1 := fun v hv => by
          have hv1 := mem_of_mem_erase hv; have hne := (mem_erase.mp hv).1; have hq3 := ctx.P_q_le3 (ctx.hAsub c1 hv1)
          by_contra hne1
          have hsub : ({v0, v} : Finset (Fin 13)) ⊆ ctx.P.filter fun x => ctx.d4 x = 0 := fun x hx => by
            rcases mem_insert.mp hx with rfl | hx'; exact mem_filter.mpr ⟨ctx.hAsub c1 hv0_1, hv0_d40⟩
            rw [mem_singleton.mp hx']; exact mem_filter.mpr ⟨ctx.hAsub c1 hv1, by omega⟩
          have hc := card_le_card hsub; rw [card_pair hne.symm] at hc; omega
        have hv0_ub : ctx.need v0 ≤ 3 + (if v0 ∈ ctx.A cH1 then 1 else 0) := by
          rw [← ctx.hAdeg v0 (ctx.hAsub c1 hv0_1)]
          have hsub : univ.filter (fun c => v0 ∈ ctx.A c) ⊆ ctx.Light ∪ (if v0 ∈ ctx.A cH1 then {cH1} else ∅) := fun c hc => by
            rcases ctx.hw_split c with h4 | h6
            · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ c, h4⟩)
            · by_cases hEq : c = cH1
              · rw [hEq] at hc ⊢; rw [if_pos (mem_filter.mp hc).2]; exact mem_union_right _ (mem_singleton_self _)
              · exfalso; have hmA := (mem_filter.mp hc).2; rw [hotherH0 c (mem_filter.mpr ⟨mem_univ c, h6⟩) hEq] at hmA; exact notMem_empty _ hmA
          have h1 := (card_le_card hsub).trans (card_union_le _ _)
          split_ifs at h1 ⊢ <;> simp [hL3] at h1 <;> omega
        have hnot_both_H1 : (if p0 ∈ ctx.A cH1 then 1 else 0) + (if v0 ∈ ctx.A cH1 then 1 else 0) ≤ 1 := by
          by_contra hgt
          have hp : p0 ∈ ctx.A cH1 := by split_ifs at hgt with h <;> first | exact h | omega
          have hv : v0 ∈ ctx.A cH1 := by split_ifs at hgt with h1 h2 <;> first | exact h2 | omega
          have hsub : ({v0, p0} : Finset (Fin 13)) ⊆ ctx.A cH1 := fun x hx => by
            rcases mem_insert.mp hx with rfl | hx'; exact hv; rw [mem_singleton.mp hx']; exact hp
          have hc := card_le_card hsub; rw [card_pair hv0_ne, hAH1_1] at hc; omega
        have h4_ub : ∑ v ∈ (ctx.A c1).erase v0, (ctx.need v + if v ∈ ctx.F then 1 else 0) ≤ 8 := by
          calc _ ≤ ∑ _v ∈ (ctx.A c1).erase v0, 2 := sum_le_sum fun v hv => hA1_d41_ub v (mem_of_mem_erase hv) (hother_d41 v hv)
            _ = 8 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hv0_1, hA1_5]
        have hspP : ∑ v ∈ ctx.P, (ctx.need v + if v ∈ ctx.F then 1 else 0) =
            (ctx.need p0 + if p0 ∈ ctx.F then 1 else 0) +
            (ctx.need v0 + if v0 ∈ ctx.F then 1 else 0) +
            ∑ v ∈ (ctx.A c1).erase v0, (ctx.need v + if v ∈ ctx.F then 1 else 0) := by
          rw [hP_eq_ins, sum_insert hp0n1, ← add_sum_erase (ctx.A c1) _ hv0_1]; omega
        -- Wait: need p0 <= 2 + [p0 ∈ A cH1], need v0 <= 3 + [v0 ∈ A cH1], sum of both + [F] <= 8?
        -- Check: if p0 ∈ A c0, then p0 ∈ A c0 has d4 p0 = 1 => P6_empty_w6_hit on c0 gives need p0 + [p0 ∈ F] <= 2!!
        -- If p0 ∉ A c0, then need p0 <= 1 + [p0 ∈ A cH1] => need p0 + [p0 ∈ F] <= 2 + [p0 ∈ A cH1]!
        have hp0_sharp : ctx.need p0 + (if p0 ∈ ctx.F then 1 else 0) ≤ 2 + (if p0 ∈ ctx.A cH1 then 1 else 0) := by
          by_cases hp0_0 : p0 ∈ ctx.A c0
          · have hp0_d41 : ctx.d4 p0 = 1 := by
              have hq3 := ctx.P_q_le3 hp0P; by_contra hne1
              have hsub : ({v0, p0} : Finset (Fin 13)) ⊆ ctx.P.filter fun x => ctx.d4 x = 0 := fun x hx => by
                rcases mem_insert.mp hx with rfl | hx'; exact mem_filter.mpr ⟨ctx.hAsub c1 hv0_1, hv0_d40⟩
                rw [mem_singleton.mp hx']; exact mem_filter.mpr ⟨hp0P, by omega⟩
              have hc := card_le_card hsub; rw [card_pair hv0_ne] at hc; omega
            have hhit := ctx.P6_empty_w6_hit hwH0_6 hAH0 (by omega : 8 ≤ ctx.W c0) hp0_0 hp0_d41
            split_ifs at hhit ⊢ <;> omega
          · have hnd_le : ctx.need p0 ≤ 1 + (if p0 ∈ ctx.A cH1 then 1 else 0) := by
              rw [← ctx.hAdeg p0 hp0P]
              have hsub : univ.filter (fun c => p0 ∈ ctx.A c) ⊆ {c2} ∪ (if p0 ∈ ctx.A cH1 then {cH1} else ∅) := fun c hc => by
                rcases ctx.hw_split c with h4 | h6
                · have hcL : c ∈ ctx.Light := mem_filter.mpr ⟨mem_univ c, h4⟩; rw [hL_eq] at hcL
                  rcases mem_insert.mp hcL with rfl | h'; exact absurd (mem_filter.mp hc).2 hp0_0
                  rcases mem_insert.mp h' with rfl | h''; exact absurd (mem_filter.mp hc).2 hp0n1
                  rw [mem_singleton.mp h'']; exact mem_union_left _ (mem_singleton_self _)
                · by_cases hEq : c = cH1
                  · rw [hEq] at hc ⊢; rw [if_pos (mem_filter.mp hc).2]; exact mem_union_right _ (mem_singleton_self _)
                  · exfalso; have hmA := (mem_filter.mp hc).2; rw [hotherH0 c (mem_filter.mpr ⟨mem_univ c, h6⟩) hEq] at hmA; exact notMem_empty _ hmA
              have h1 := (card_le_card hsub).trans (card_union_le _ _)
              split_ifs at h1 ⊢ <;> simp at h1 <;> omega
            split_ifs at hnd_le ⊢ <;> omega
        split_ifs at hv0_ub hp0_sharp hnot_both_H1 hspP <;> omega
      · push Not at hexW0
        have h5_ub : ∑ v ∈ ctx.A c1, (ctx.need v + if v ∈ ctx.F then 1 else 0) ≤ 10 := by
          calc _ ≤ ∑ _v ∈ ctx.A c1, 2 := sum_le_sum fun v hv => hA1_d41_ub v hv (by
                have hq3 := ctx.P_q_le3 (ctx.hAsub c1 hv); have := hexW0 v hv; omega)
            _ = 10 := by rw [sum_const, smul_eq_mul, hA1_5]
        have hspP : ∑ v ∈ ctx.P, (ctx.need v + if v ∈ ctx.F then 1 else 0) =
            (ctx.need p0 + if p0 ∈ ctx.F then 1 else 0) + ∑ v ∈ ctx.A c1, (ctx.need v + if v ∈ ctx.F then 1 else 0) := by
          rw [hP_eq_ins, sum_insert hp0n1]
        split_ifs at hp0_ub hspP <;> omega
  -- Case 2: sumL = 23 => W c0 = 8, W c1 = 8, W c2 = 7, |A c0| = 4, |A c1| = 4, |A c2| = 3, HA ∈ {1, 2}!
  have hsumL23 : ∑ cL ∈ ctx.Light, ctx.W cL = 23 := by omega
  have hW1_8 : ctx.W c1 = 8 := by omega
  have hW2_7 : ctx.W c2 = 7 := by omega
  have hA1_4 : (ctx.A c1).card = 4 := by dsimp only [W] at hW1_8; omega
  have hA2_3 : (ctx.A c2).card = 3 := by dsimp only [W] at hW2_7; omega
  have hHA_le2 : ∑ cH ∈ ctx.Heavy, (ctx.A cH).card ≤ 2 := by omega
  -- Subcase 2a: m0 < m2 OR m1 < m2 (symmetric helper on (cA, cB) = (c0, c1) or (c1, c0)!)
  have hno_Flt : ∀ cA cB : Fin 7, cA ∈ U → cB ∈ U → cA ∈ ctx.Light → cB ∈ ctx.Light →
      cA ≠ cB → cA ≠ c2 → cB ≠ c2 → ctx.W cA = 8 → ctx.W cB = 8 →
      ctx.w cA = 4 → ctx.w cB = 4 →
      (ctx.A cA ∩ ctx.F).card < (ctx.A c2 ∩ ctx.F).card → False := by
    intro cA cB hcAU hcBU hcAL hcBL hneAB hneA2 hneB2 hWA8 hWB8 hwA4 hwB4 hFlt
    have hAA4 : (ctx.A cA).card = 4 := by dsimp only [W] at hWA8; omega
    have hAB4 : (ctx.A cB).card = 4 := by dsimp only [W] at hWB8; omega
    have hcovA := ctx.P6_moveNF_F_le hcAL hc2L hWA8 hW2_7 hFlt
    -- Every v ∈ A cA has bonA(v) := [v ∈ F] + [v ∈ A c2] + [v ∈ S c2] >= 1!
    -- By P6_W8_no_2good, every v ∈ A cA has [v ∈ F] + saved U v + Hbonus v cA = 1!
    have hallA1 : ∀ v ∈ ctx.A cA, (if v ∈ ctx.F then 1 else 0) + ctx.saved U v + ctx.Hbonus v cA = 1 := fun v hv => by
      have hge1 : 1 ≤ (if v ∈ ctx.F then 1 else 0) + ctx.saved U v + ctx.Hbonus v cA := by
        by_cases hvF : v ∈ ctx.F; rw [if_pos hvF]; omega
        rcases mem_union.mp (hcovA (mem_sdiff.mpr ⟨hv, hvF⟩)) with hS | hA
        · have := ctx.P6_Hbonus_of_SL hneA2.symm hc2L hS; omega
        · have : 1 ≤ ctx.saved U v := card_pos.mpr ⟨c2, mem_filter.mpr ⟨mem_univ c2, hc2nU, hA⟩⟩; omega
      by_contra hne1
      obtain ⟨v2, hv2e⟩ := card_pos.mp (by rw [card_erase_of_mem hv, hAA4]; omega : 0 < ((ctx.A cA).erase v).card)
      have hv2A := mem_of_mem_erase hv2e
      have hge1_2 : 1 ≤ (if v2 ∈ ctx.F then 1 else 0) + ctx.saved U v2 + ctx.Hbonus v2 cA := by
        by_cases hvF : v2 ∈ ctx.F; rw [if_pos hvF]; omega
        rcases mem_union.mp (hcovA (mem_sdiff.mpr ⟨hv2A, hvF⟩)) with hS | hA
        · have := ctx.P6_Hbonus_of_SL hneA2.symm hc2L hS; omega
        · have : 1 ≤ ctx.saved U v2 := card_pos.mpr ⟨c2, mem_filter.mpr ⟨mem_univ c2, hc2nU, hA⟩⟩; omega
      have hms1 := ctx.master_score hcAU hv; have hms2 := ctx.master_score hcAU hv2A
      exact ctx.P6_W8_no_2good hno hcAU hWA8 hv hv2A (mem_erase.mp hv2e).1.symm (by omega) (by omega)
    -- Therefore A cA ∩ F is disjoint from A c2, so A c2 ∩ F ⊆ F \ A cA ⊆ P \ A cA (size 2)!
    have hA2_disj_AF : Disjoint (ctx.A c2) (ctx.A cA ∩ ctx.F) := disjoint_left.mpr fun v hv2 hvAF => by
      have h1 := hallA1 v (mem_inter.mp hvAF).1; rw [if_pos (mem_inter.mp hvAF).2] at h1
      have : 1 ≤ ctx.saved U v := card_pos.mpr ⟨c2, mem_filter.mpr ⟨mem_univ c2, hc2nU, hv2⟩⟩; omega
    have hA2_int_A : (ctx.A cA ∩ ctx.A c2).card + (ctx.A c2 ∩ ctx.F).card ≤ 3 := by
      have hd : Disjoint (ctx.A cA ∩ ctx.A c2) (ctx.A c2 ∩ ctx.F) := disjoint_left.mpr fun v h1 h2 =>
        disjoint_left.mp hA2_disj_AF (mem_inter.mp h2).1 (mem_inter.mpr ⟨(mem_inter.mp h1).1, (mem_inter.mp h2).2⟩)
      have hsub : (ctx.A cA ∩ ctx.A c2) ∪ (ctx.A c2 ∩ ctx.F) ⊆ ctx.A c2 := union_subset inter_subset_right inter_subset_left
      rw [← card_union_of_disjoint hd]; exact (card_le_card hsub).trans (by omega)
    -- And (A cA \ F) \ A c2 ⊆ S c2 ∩ P => |S c2 ∩ P| >= (4 - mA) - (3 - m2) = 1 + m2 - mA >= 2!
    have hSc2_lb : 1 + ((ctx.A c2 ∩ ctx.F).card - (ctx.A cA ∩ ctx.F).card) ≤ (ctx.S c2 ∩ ctx.P).card := by
      have hsub : (ctx.A cA \ ctx.F) \ ctx.A c2 ⊆ ctx.S c2 ∩ ctx.P := fun v hv => by
        have hv1 := (mem_sdiff.mp hv).1; have hn2 := (mem_sdiff.mp hv).2
        rcases mem_union.mp (hcovA hv1) with hS | hA
        · exact mem_inter.mpr ⟨hS, ctx.hAsub cA (mem_sdiff.mp hv1).1⟩
        · exact absurd hA hn2
      have h1 := card_sdiff_add_card_inter (ctx.A cA \ ctx.F) (ctx.A c2)
      have h2 := card_sdiff_add_card_inter (ctx.A cA) ctx.F
      have hle : ((ctx.A cA \ ctx.F) ∩ ctx.A c2).card ≤ (ctx.A cA ∩ ctx.A c2).card :=
        card_le_card fun v hv => mem_inter.mpr ⟨sdiff_subset (mem_inter.mp hv).1, (mem_inter.mp hv).2⟩
      have hc := card_le_card hsub; omega
    -- Apply hF_blk to S c2 (single 4-block!): |F| >= |S c2 ∩ P| + 1 >= 2 + m2 - mA!
    have hF_lb : 2 + ((ctx.A c2 ∩ ctx.F).card - (ctx.A cA ∩ ctx.F).card) ≤ ctx.F.card := by
      have ha2_1 : ctx.a c2 = 1 := (hall_L_w4 c2 hc2L).1
      obtain ⟨B, hB_eq⟩ := card_eq_one.mp (by rw [← ctx.ha_def c2]; exact ha2_1 :
        (ctx.L3.attach.filter fun X => ctx.c3 X = c2 ∧ X.1.card = 4).card = 1)
      have hBm : B ∈ ctx.L3.attach.filter fun X => ctx.c3 X = c2 ∧ X.1.card = 4 := hB_eq.symm ▸ mem_singleton_self B
      have hsing : (ctx.L3.attach.filter fun X => ctx.c3 X = c2) = {B} := by
        obtain ⟨B', hB'⟩ := card_eq_one.mp (ctx.hlight_sing c2 (by omega))
        have hEq : B = B' := mem_singleton.mp (hB' ▸ mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp hBm).2.1⟩)
        exact hEq ▸ hB'
      have hS_eq : ctx.S c2 = B.1 := by rw [ctx.hS_def c2, hsing, singleton_biUnion]
      have hB2 : 2 ≤ (B.1 ∩ ctx.P).card := by rw [← hS_eq]; omega
      have hblk := ctx.hF_blk B.1 (mem_filter.mpr ⟨(mem_filter.mp B.2).1, (mem_filter.mp hBm).2.2⟩) hB2
      rw [← hS_eq] at hblk; omega
    -- Also |F| <= mA + 2 (since F \ A cA ⊆ P \ A cA of size 2) and m2 <= |F \ A cA| <= 2!
    have hF_ub : ctx.F.card ≤ (ctx.A cA ∩ ctx.F).card + 2 := by
      have h1 := card_sdiff_add_card_inter ctx.F (ctx.A cA)
      have hle : (ctx.F \ ctx.A cA).card ≤ 2 :=
        (card_le_card (sdiff_subset_sdiff ctx.hFsub Subset.rfl)).trans (by rw [card_sdiff_of_subset (ctx.hAsub cA), hP6, hAA4])
      rw [inter_comm] at h1; omega
    have hm2_ub : (ctx.A c2 ∩ ctx.F).card ≤ 2 := by
      have hsub : ctx.A c2 ∩ ctx.F ⊆ ctx.P \ ctx.A cA := fun v hv =>
        mem_sdiff.mpr ⟨ctx.hAsub c2 (mem_inter.mp hv).1, fun hvA =>
          disjoint_left.mp hA2_disj_AF (mem_inter.mp hv).1 (mem_inter.mpr ⟨hvA, (mem_inter.mp hv).2⟩)⟩
      exact (card_le_card hsub).trans (by rw [card_sdiff_of_subset (ctx.hAsub cA), hP6, hAA4])
    -- This forces mA = 1, m2 = 2, |F| = 3, |A cA ∩ A c2| = 1, A c2 ∩ F = P \ A cA = F \ A cA, A cA \ F = P \ F!
    have hmA_1 : (ctx.A cA ∩ ctx.F).card = 1 := by omega
    have hm2_2 : (ctx.A c2 ∩ ctx.F).card = 2 := by omega
    have hF_3 : ctx.F.card = 3 := by omega
    have hIA2_1 : (ctx.A cA ∩ ctx.A c2).card = 1 := by
      have hu := card_union_add_card_inter (ctx.A cA) (ctx.A c2)
      have hle := card_le_card (union_subset (ctx.hAsub cA) (ctx.hAsub c2)); omega
    have hA2F_eq : ctx.A c2 ∩ ctx.F = ctx.P \ ctx.A cA := by
      have hsub : ctx.A c2 ∩ ctx.F ⊆ ctx.P \ ctx.A cA := fun v hv =>
        mem_sdiff.mpr ⟨ctx.hAsub c2 (mem_inter.mp hv).1, fun hvA =>
          disjoint_left.mp hA2_disj_AF (mem_inter.mp hv).1 (mem_inter.mpr ⟨hvA, (mem_inter.mp hv).2⟩)⟩
      exact eq_of_subset_of_card_le hsub (by rw [card_sdiff_of_subset (ctx.hAsub cA), hP6, hAA4, hm2_2])
    have hAA_sdiff_eq : ctx.A cA \ ctx.F = ctx.P \ ctx.F :=
      eq_of_subset_of_card_le (sdiff_subset_sdiff (ctx.hAsub cA) Subset.rfl)
        (by rw [card_sdiff_of_subset ctx.hFsub, hP6, hF_3]; have := card_sdiff_add_card_inter (ctx.A cA) ctx.F; omega)
    -- Now check cB (W cB = 8, |A cB| = 4):
    -- If |A cB ∩ F| >= 2: since |A c2 ∩ F| = 2 and |F| = 3, ∃ f* ∈ A cB ∩ A c2 ∩ F => P6_W8_no_2good kills cB!
    have hmB_le1 : (ctx.A cB ∩ ctx.F).card ≤ 1 := by
      by_contra hgt
      have hu := card_union_add_card_inter (ctx.A cB ∩ ctx.F) (ctx.A c2 ∩ ctx.F)
      have hle := card_le_card (union_subset (inter_subset_right (s₁ := ctx.A cB) (s₂ := ctx.F)) (inter_subset_right (s₁ := ctx.A c2) (s₂ := ctx.F)))
      obtain ⟨fstar, hfm⟩ := card_pos.mp (by omega : 0 < ((ctx.A cB ∩ ctx.F) ∩ (ctx.A c2 ∩ ctx.F)).card)
      have hfB := (mem_inter.mp (mem_inter.mp hfm).1).1; have hfF := (mem_inter.mp (mem_inter.mp hfm).1).2
      have hf2 := (mem_inter.mp (mem_inter.mp hfm).2).1
      obtain ⟨f2, hf2e⟩ := card_pos.mp (by rw [card_erase_of_mem (mem_inter.mpr ⟨hfB, hfF⟩)]; omega :
        0 < ((ctx.A cB ∩ ctx.F).erase fstar).card)
      have hf2B := (mem_inter.mp (mem_of_mem_erase hf2e)).1; have hf2F := (mem_inter.mp (mem_of_mem_erase hf2e)).2
      have hsav_f : 1 ≤ ctx.saved U fstar := card_pos.mpr ⟨c2, mem_filter.mpr ⟨mem_univ c2, hc2nU, hf2⟩⟩
      have hms1 := ctx.master_score hcBU hfB; rw [if_pos hfF] at hms1
      have hms2 := ctx.master_score hcBU hf2B; rw [if_pos hf2F] at hms2
      exact ctx.P6_W8_no_2good hno hcBU hWB8 hfB hf2B (mem_erase.mp hf2e).1.symm (by omega) (by omega)
    -- So mB <= 1 < 2 = m2! Since |P \ F| = 3 and |A cB| = 4, mB = 1 AND A cB \ F = P \ F = A cA \ F!
    have hmB_1 : (ctx.A cB ∩ ctx.F).card = 1 := by
      have h1 := card_sdiff_add_card_inter (ctx.A cB) ctx.F
      have hle := (card_le_card (sdiff_subset_sdiff (ctx.hAsub cB) Subset.rfl)).trans (by rw [card_sdiff_of_subset ctx.hFsub, hP6, hF_3])
      omega
    have hAB_sdiff_eq : ctx.A cB \ ctx.F = ctx.P \ ctx.F :=
      eq_of_subset_of_card_le (sdiff_subset_sdiff (ctx.hAsub cB) Subset.rfl)
        (by rw [card_sdiff_of_subset ctx.hFsub, hP6, hF_3]; have := card_sdiff_add_card_inter (ctx.A cB) ctx.F; omega)
    -- And A cB ∩ F CANNOT hit A c2 ∩ F (else f* ∈ A cB ∩ A c2 ∩ F and v* ∈ A cA ∩ A c2 ⊆ P \ F ⊆ A cB kills cB!),
    -- so A cB ∩ F = A cA ∩ F => A cB = A cA!
    obtain ⟨vstar, hvsm⟩ := card_pos.mp (by omega : 0 < (ctx.A cA ∩ ctx.A c2).card)
    have hvsA := (mem_inter.mp hvsm).1; have hvs2 := (mem_inter.mp hvsm).2
    have hvs_nF : vstar ∉ ctx.F := fun hf => disjoint_left.mp hA2_disj_AF hvs2 (mem_inter.mpr ⟨hvsA, hf⟩)
    have hvsB : vstar ∈ ctx.A cB := (mem_sdiff.mp (hAB_sdiff_eq.symm ▸ mem_sdiff.mpr ⟨ctx.hAsub cA hvsA, hvs_nF⟩)).1
    obtain ⟨f1, hf1m⟩ := card_pos.mp (by omega : 0 < (ctx.A cA ∩ ctx.F).card)
    have hf1A := (mem_inter.mp hf1m).1; have hf1F := (mem_inter.mp hf1m).2
    have hf1B : f1 ∈ ctx.A cB := by
      obtain ⟨f1', hf1'm⟩ := card_pos.mp (by omega : 0 < (ctx.A cB ∩ ctx.F).card)
      have hf1'B := (mem_inter.mp hf1'm).1; have hf1'F := (mem_inter.mp hf1'm).2
      by_cases hEq : f1' = f1; exact hEq ▸ hf1'B
      exfalso
      have hf1'_nA : f1' ∉ ctx.A cA := fun h => by
        have hsub : ({f1, f1'} : Finset (Fin 13)) ⊆ ctx.A cA ∩ ctx.F := fun x hx => by
          rcases mem_insert.mp hx with rfl | hx'; exact hf1m
          rw [mem_singleton.mp hx']; exact mem_inter.mpr ⟨h, hf1'F⟩
        have hc := card_le_card hsub; rw [card_pair (Ne.symm hEq), hmA_1] at hc; omega
      have hf1'_2 : f1' ∈ ctx.A c2 := (mem_inter.mp (hA2F_eq.symm ▸ mem_sdiff.mpr ⟨ctx.hFsub hf1'F, hf1'_nA⟩)).1
      have hsav_f : 1 ≤ ctx.saved U f1' := card_pos.mpr ⟨c2, mem_filter.mpr ⟨mem_univ c2, hc2nU, hf1'_2⟩⟩
      have hsav_v : 1 ≤ ctx.saved U vstar := card_pos.mpr ⟨c2, mem_filter.mpr ⟨mem_univ c2, hc2nU, hvs2⟩⟩
      have hms1 := ctx.master_score hcBU hf1'B; rw [if_pos hf1'F] at hms1
      have hms2 := ctx.master_score hcBU hvsB
      exact ctx.P6_W8_no_2good hno hcBU hWB8 hf1'B hvsB (fun h => hvs_nF (h ▸ hf1'F)) (by omega) (by omega)
    -- Now f1 ∈ A cA ∩ A cB ∩ F (f1 ∉ A c2) AND vstar ∈ A cA ∩ A cB ∩ A c2 (vstar ∉ F), with f1 ≠ vstar!
    have hne_fv : f1 ≠ vstar := fun h => hvs_nF (h ▸ hf1F)
    -- Both f1 and vstar must have d4 = 0, contradicting W0_P <= 1!
    -- Check if ∃ empty w=6 color cH0 vs NO empty w=6 color!
    by_cases hex_ew6 : ∃ cH0 ∈ ctx.Heavy, ctx.w cH0 = 6 ∧ ctx.A cH0 = ∅
    · obtain ⟨cH0, _, hwH0_6, hAH0⟩ := hex_ew6
      have hf1_d40 : ctx.d4 f1 = 0 := by
        have hq3 := ctx.P_q_le3 (ctx.hFsub hf1F); by_contra hne0
        have hhit := ctx.P6_empty_w6_hit hwH0_6 hAH0 (by omega : 8 ≤ ctx.W cA) hf1A (by omega)
        rw [if_pos hf1F] at hhit
        have hnd2 : 2 ≤ ctx.need f1 := by
          rw [← ctx.hAdeg f1 (ctx.hFsub hf1F)]
          have hsub : ({cA, cB} : Finset (Fin 7)) ⊆ univ.filter fun c => f1 ∈ ctx.A c := fun c hc => by
            rcases mem_insert.mp hc with rfl | h'; exact mem_filter.mpr ⟨mem_univ _, hf1A⟩
            rw [mem_singleton.mp h']; exact mem_filter.mpr ⟨mem_univ _, hf1B⟩
          exact (by rw [card_pair hneAB] : 2 ≤ ({cA, cB} : Finset (Fin 7)).card).trans (card_le_card hsub)
        omega
      have hvs_d40 : ctx.d4 vstar = 0 := by
        have hq3 := ctx.P_q_le3 (ctx.hAsub cA hvsA); by_contra hne0
        have hhit := ctx.P6_empty_w6_hit hwH0_6 hAH0 (by omega : 8 ≤ ctx.W cA) hvsA (by omega)
        rw [if_neg hvs_nF] at hhit
        have hnd3 : 3 ≤ ctx.need vstar := by
          rw [← ctx.hAdeg vstar (ctx.hAsub cA hvsA)]
          have hsub : ({cA, cB, c2} : Finset (Fin 7)) ⊆ univ.filter fun c => vstar ∈ ctx.A c := fun c hc => by
            rcases mem_insert.mp hc with rfl | h'; exact mem_filter.mpr ⟨mem_univ _, hvsA⟩
            rcases mem_insert.mp h' with rfl | h''; exact mem_filter.mpr ⟨mem_univ _, hvsB⟩
            rw [mem_singleton.mp h'']; exact mem_filter.mpr ⟨mem_univ _, hvs2⟩
          have hc := card_le_card hsub
          rw [card_insert_of_notMem (by simp [hneAB, hneA2]), card_pair hneB2] at hc; exact hc
        omega
      have hsub : ({f1, vstar} : Finset (Fin 13)) ⊆ ctx.P.filter fun x => ctx.d4 x = 0 := fun x hx => by
        rcases mem_insert.mp hx with rfl | hx'; exact mem_filter.mpr ⟨ctx.hFsub hf1F, hf1_d40⟩
        rw [mem_singleton.mp hx']; exact mem_filter.mpr ⟨ctx.hAsub cA hvsA, hvs_d40⟩
      have hc := card_le_card hsub; rw [card_pair hne_fv] at hc; omega
    · push Not at hex_ew6
      -- Every w=6 color in Heavy is nonempty! Since HA <= 2 and >= 2 w=6 colors:
      -- Heavy has EXACTLY 2 w=6 colors, each with |A| = 1, and all other heavy colors have A = ∅!
      have h2w6 := ctx.heavy4_two_w6_of_a2 hH4 haH2
      have hsub_ne : ctx.Heavy.filter (fun c => ctx.w c = 6) ⊆ ctx.Heavy.filter fun c => (ctx.A c).Nonempty := fun c hc =>
        mem_filter.mpr ⟨(mem_filter.mp hc).1, hex_ew6 c (mem_filter.mp hc).1 (mem_filter.mp hc).2⟩
      have hne_le2 : (ctx.Heavy.filter fun c => (ctx.A c).Nonempty).card ≤ 2 := by
        have h1 : (ctx.Heavy.filter fun c => (ctx.A c).Nonempty).card ≤ ∑ cH ∈ ctx.Heavy, (ctx.A cH).card := by
          calc _ = ∑ _c ∈ ctx.Heavy.filter (fun c => (ctx.A c).Nonempty), 1 := by simp
            _ ≤ ∑ c ∈ ctx.Heavy.filter (fun c => (ctx.A c).Nonempty), (ctx.A c).card := sum_le_sum fun c hc => card_pos.mpr (mem_filter.mp hc).2
            _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)
        omega
      have hEq_w6 : ctx.Heavy.filter (fun c => ctx.w c = 6) = ctx.Heavy.filter fun c => (ctx.A c).Nonempty :=
        eq_of_subset_of_card_le hsub_ne (by omega)
      -- Every cH ∈ Heavy with A cH nonempty has w cH = 6 AND |A cH| = 1!
      have hallH_w6_1 : ∀ cH ∈ ctx.Heavy, (ctx.A cH).Nonempty → ctx.w cH = 6 ∧ (ctx.A cH).card = 1 := fun cH hcHH hne => by
        have hm : cH ∈ ctx.Heavy.filter fun c => ctx.w c = 6 := hEq_w6.symm ▸ mem_filter.mpr ⟨hcHH, hne⟩
        have hw6 := (mem_filter.mp hm).2
        have h1 : (ctx.A cH).card = 1 := by
          have hpos : 1 ≤ (ctx.A cH).card := card_pos.mpr hne
          obtain ⟨cH', hcH'm⟩ := card_pos.mp (by
            rw [card_erase_of_mem (mem_filter.mpr ⟨hcHH, hne⟩), ← hEq_w6]; omega :
            0 < ((ctx.Heavy.filter fun c => (ctx.A c).Nonempty).erase cH).card)
          have hne' := (mem_erase.mp hcH'm).1; have hm' := mem_of_mem_erase hcH'm
          have hpos' : 1 ≤ (ctx.A cH').card := card_pos.mpr (mem_filter.mp hm').2
          have hle : (ctx.A cH).card + (ctx.A cH').card ≤ ∑ c ∈ ctx.Heavy, (ctx.A c).card := by
            rw [← sum_pair (f := fun c => (ctx.A c).card) hne'.symm]
            exact sum_le_sum_of_subset (fun c hc => by
              rcases mem_insert.mp hc with rfl | h'; exact hcHH; rw [mem_singleton.mp h']; exact (mem_filter.mp hm').1)
          omega
        exact ⟨hw6, h1⟩
      -- Every v ∈ P is in F ∪ S c2 ∪ A c2 (since P \ F = A cA \ F ⊆ S c2 ∪ A c2!), so NO cH ∈ U ∩ Heavy!
      have hH_nU : ∀ cH ∈ ctx.Heavy, cH ∉ U := fun cH hcHH hcHU => by
        have hne : (ctx.A cH).Nonempty := (mem_filter.mp (hUsub hcHU)).2
        obtain ⟨hw6, h1⟩ := hallH_w6_1 cH hcHH hne
        obtain ⟨x, hx_eq⟩ := card_eq_one.mp h1
        have hxA : x ∈ ctx.A cH := hx_eq.symm ▸ mem_singleton_self x
        have hms := ctx.master_score hcHU hxA
        have hbon1 : 1 ≤ (if x ∈ ctx.F then 1 else 0) + ctx.saved U x + ctx.Hbonus x cH := by
          by_cases hxF : x ∈ ctx.F; rw [if_pos hxF]; omega
          have hx_sdiff : x ∈ ctx.A cA \ ctx.F := hAA_sdiff_eq.symm ▸ mem_sdiff.mpr ⟨ctx.hAsub cH hxA, hxF⟩
          rcases mem_union.mp (hcovA hx_sdiff) with hS | hA
          · have := ctx.P6_Hbonus_of_SL (c0 := cH) (fun h => disjoint_left.mp hdLH (h ▸ hc2L) hcHH) hc2L hS; omega
          · have : 1 ≤ ctx.saved U x := card_pos.mpr ⟨c2, mem_filter.mpr ⟨mem_univ c2, hc2nU, hA⟩⟩; omega
        refine hno cH hcHU (Or.inl fun b => ?_)
        by_cases hb0 : b = 0
        · subst hb0; rw [hx_eq]; exact Nat.le_zero.mpr (card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun v hv => by have hEq := mem_singleton.mp (mem_filter.mp hv).1; subst hEq; have := (mem_filter.mp hv).2; omega))
        · exact (card_le_card (filter_subset _ _)).trans (by omega)
      -- Since every cH ∈ Heavy has cH ∉ U, A cH ∩ A cA = ∅ (else hallA1 fails on f1 or vstar? Check!)
      have hH_disjA : ∀ cH ∈ ctx.Heavy, ∀ v ∈ ctx.A cH, v ∉ ctx.A cA := fun cH hcHH v hvAH hvA => by
        have h1 := hallA1 v hvA
        have hsav_H : 1 ≤ ctx.saved U v := card_pos.mpr ⟨cH, mem_filter.mpr ⟨mem_univ cH, hH_nU cH hcHH, hvAH⟩⟩
        by_cases hvF : v ∈ ctx.F
        · rw [if_pos hvF] at h1; omega
        · rcases mem_union.mp (hcovA (mem_sdiff.mpr ⟨hvA, hvF⟩)) with hS | hA
          · have := ctx.P6_Hbonus_of_SL hneA2.symm hc2L hS; omega
          · have h2 : 2 ≤ ctx.saved U v := by
              have hne2H : c2 ≠ cH := fun h => disjoint_left.mp hdLH hc2L (h ▸ hcHH)
              have hsub : ({c2, cH} : Finset (Fin 7)) ⊆ univ.filter fun c => c ∉ U ∧ v ∈ ctx.A c := fun c hc => by
                rcases mem_insert.mp hc with rfl | h'; exact mem_filter.mpr ⟨mem_univ _, hc2nU, hA⟩
                rw [mem_singleton.mp h']; exact mem_filter.mpr ⟨mem_univ _, hH_nU cH hcHH, hvAH⟩
              exact (by rw [card_pair hne2H] : 2 ≤ ({c2, cH} : Finset (Fin 7)).card).trans (card_le_card hsub)
            omega
      -- Therefore need f1 = 2 (∈ F => d4 f1 = 0) AND need vstar = 3 (∉ F => d4 vstar = 0), contradicting W0_P <= 1!
      have hf1_nd2 : ctx.need f1 = 2 := by
        rw [← ctx.hAdeg f1 (ctx.hFsub hf1F)]
        have hEq : univ.filter (fun c => f1 ∈ ctx.A c) = {cA, cB} := by
          ext c; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]; constructor
          · intro hfc
            rcases ctx.hw_split c with h4 | h6
            · have hcL : c ∈ ctx.Light := mem_filter.mpr ⟨mem_univ c, h4⟩
              by_cases hEqA : c = cA; exact Or.inl hEqA
              by_cases hEqB : c = cB; exact Or.inr hEqB
              exfalso
              have hEq2 : c = c2 := by
                have hL3_eq : ctx.Light = {cA, cB, c2} := by
                  have hsub : ({cA, cB, c2} : Finset (Fin 7)) ⊆ ctx.Light := fun x hx => by
                    rcases mem_insert.mp hx with rfl | h'; exact hcAL
                    rcases mem_insert.mp h' with rfl | h''; exact hcBL; rw [mem_singleton.mp h'']; exact hc2L
                  refine (eq_of_subset_of_card_le hsub ?_).symm
                  rw [card_insert_of_notMem (by simp [hneAB, hneA2]), card_pair hneB2, hL3]
                rcases mem_insert.mp (hL3_eq ▸ hcL) with rfl | h'
                · exact absurd rfl hEqA
                · rcases mem_insert.mp h' with rfl | h''
                  · exact absurd rfl hEqB
                  · exact mem_singleton.mp h''
              exact disjoint_left.mp hA2_disj_AF (hEq2 ▸ hfc) hf1m
            · exact absurd hf1A (hH_disjA c (mem_filter.mpr ⟨mem_univ c, h6⟩) f1 hfc)
          · rintro (rfl | rfl); exact hf1A; exact hf1B
        rw [hEq, card_pair hneAB]
      have hvs_nd3 : ctx.need vstar = 3 := by
        rw [← ctx.hAdeg vstar (ctx.hAsub cA hvsA)]
        have hEq : univ.filter (fun c => vstar ∈ ctx.A c) = {cA, cB, c2} := by
          ext c; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]; constructor
          · intro hvc
            rcases ctx.hw_split c with h4 | h6
            · have hcL : c ∈ ctx.Light := mem_filter.mpr ⟨mem_univ c, h4⟩
              have hL3_eq : ctx.Light = {cA, cB, c2} := by
                have hsub : ({cA, cB, c2} : Finset (Fin 7)) ⊆ ctx.Light := fun x hx => by
                  rcases mem_insert.mp hx with rfl | h'; exact hcAL
                  rcases mem_insert.mp h' with rfl | h''; exact hcBL; rw [mem_singleton.mp h'']; exact hc2L
                refine (eq_of_subset_of_card_le hsub ?_).symm
                rw [card_insert_of_notMem (by simp [hneAB, hneA2]), card_pair hneB2, hL3]
              rcases mem_insert.mp (hL3_eq ▸ hcL) with rfl | h'
              · exact Or.inl rfl
              · rcases mem_insert.mp h' with rfl | h''
                · exact Or.inr (Or.inl rfl)
                · exact Or.inr (Or.inr (mem_singleton.mp h''))
            · exact absurd hvsA (hH_disjA c (mem_filter.mpr ⟨mem_univ c, h6⟩) vstar hvc)
          · rintro (rfl | rfl | rfl); exact hvsA; exact hvsB; exact hvs2
        rw [hEq, card_insert_of_notMem (by simp [hneAB, hneA2]), card_pair hneB2]
      have hf1_d40 : ctx.d4 f1 = 0 := by
        have hq3 := ctx.P_q_le3 (ctx.hFsub hf1F); by_contra hne0
        have := (ctx.P6_need_parity (ctx.hFsub hf1F) (by omega)).2 hf1F; omega
      have hvs_d40 : ctx.d4 vstar = 0 := by
        have hq3 := ctx.P_q_le3 (ctx.hAsub cA hvsA); by_contra hne0
        have := (ctx.P6_need_parity (ctx.hAsub cA hvsA) (by omega)).1 hvs_nF; omega
      have hsub : ({f1, vstar} : Finset (Fin 13)) ⊆ ctx.P.filter fun x => ctx.d4 x = 0 := fun x hx => by
        rcases mem_insert.mp hx with rfl | hx'; exact mem_filter.mpr ⟨ctx.hFsub hf1F, hf1_d40⟩
        rw [mem_singleton.mp hx']; exact mem_filter.mpr ⟨ctx.hAsub cA hvsA, hvs_d40⟩
      have hc := card_le_card hsub; rw [card_pair hne_fv] at hc; omega
  have hm2_le_m0 : (ctx.A c2 ∩ ctx.F).card ≤ (ctx.A c0 ∩ ctx.F).card := by
    by_contra hgt; exact hno_Flt c0 c1 hc0U hc1U hc0L hc1L hne10.symm hne20.symm hne21.symm hW0_8 hW1_8 hw0_4 hw1_4 (by omega)
  have hm2_le_m1 : (ctx.A c2 ∩ ctx.F).card ≤ (ctx.A c1 ∩ ctx.F).card := by
    by_contra hgt; exact hno_Flt c1 c0 hc1U hc0U hc1L hc0L hne10 hne21.symm hne20.symm hW1_8 hW0_8 hw1_4 hw0_4 (by omega)
  -- Subcase 2b: m2 <= m0 AND m2 <= m1!
  -- First: A c0 ∩ A c2 ∩ F = ∅ AND A c1 ∩ A c2 ∩ F = ∅!
  have hdisj_AF2 : ∀ cA : Fin 7, cA ∈ U → cA ∈ ctx.Light → cA ≠ c2 → ctx.W cA = 8 → ctx.w cA = 4 →
      (ctx.A c2 ∩ ctx.F).card ≤ (ctx.A cA ∩ ctx.F).card →
      Disjoint (ctx.A cA ∩ ctx.F) (ctx.A c2) := by
    intro cA hcAU hcAL hneA2 hWA8 hwA4 hmle
    have hAA4 : (ctx.A cA).card = 4 := by dsimp only [W] at hWA8; omega
    refine disjoint_left.mpr fun f hfAF hf2 => ?_
    have hfA := (mem_inter.mp hfAF).1; have hfF := (mem_inter.mp hfAF).2
    have hsav_f : 1 ≤ ctx.saved U f := card_pos.mpr ⟨c2, mem_filter.mpr ⟨mem_univ c2, hc2nU, hf2⟩⟩
    have hsc_f : (ctx.A cA).card ≤ ctx.score U cA f := by
      have hms := ctx.master_score hcAU hfA; rw [if_pos hfF] at hms; omega
    -- Every v ∈ (A cA).erase f must have v ∉ F and v ∉ A c2!
    have her_clean : ∀ v ∈ (ctx.A cA).erase f, v ∉ ctx.F ∧ v ∉ ctx.A c2 := fun v hv => by
      have hne := (mem_erase.mp hv).1; have hvA := mem_of_mem_erase hv
      have hms := ctx.master_score hcAU hvA
      refine ⟨fun hvF => ?_, fun hv2 => ?_⟩
      · rw [if_pos hvF] at hms; exact ctx.P6_W8_no_2good hno hcAU hWA8 hfA hvA hne.symm hsc_f (by omega)
      · have : 1 ≤ ctx.saved U v := card_pos.mpr ⟨c2, mem_filter.mpr ⟨mem_univ c2, hc2nU, hv2⟩⟩
        exact ctx.P6_W8_no_2good hno hcAU hWA8 hfA hvA hne.symm hsc_f (by omega)
    have hA2_sub : ctx.A c2 ⊆ insert f (ctx.P \ ctx.A cA) := fun v hv => by
      by_cases hvA : v ∈ ctx.A cA
      · by_cases hEq : v = f; exact mem_insert.mpr (Or.inl hEq)
        exact absurd hv (her_clean v (mem_erase.mpr ⟨hEq, hvA⟩)).2
      · exact mem_insert_of_mem (mem_sdiff.mpr ⟨ctx.hAsub c2 hv, hvA⟩)
    have hA2_eq : ctx.A c2 = insert f (ctx.P \ ctx.A cA) :=
      eq_of_subset_of_card_le hA2_sub (by
        rw [card_insert_of_notMem (by simp [hfA]), card_sdiff_of_subset (ctx.hAsub cA), hP6, hAA4, hA2_3])
    have hF_sub2 : ctx.F ⊆ ctx.A c2 := fun x hx => by
      rw [hA2_eq]; by_cases hxA : x ∈ ctx.A cA
      · by_cases hEq : x = f; exact mem_insert.mpr (Or.inl hEq)
        exact absurd hx (her_clean x (mem_erase.mpr ⟨hEq, hxA⟩)).1
      · exact mem_insert_of_mem (mem_sdiff.mpr ⟨ctx.hFsub hx, hxA⟩)
    have hmA_1 : (ctx.A cA ∩ ctx.F).card = 1 := by
      have hEq : ctx.A cA ∩ ctx.F = {f} := by
        ext x; simp only [mem_inter, mem_singleton]; constructor
        · rintro ⟨hxA, hxF⟩; by_contra hne; exact (her_clean x (mem_erase.mpr ⟨hne, hxA⟩)).1 hxF
        · rintro rfl; exact ⟨hfA, hfF⟩
      rw [hEq, card_singleton]
    rw [inter_eq_right.mpr hF_sub2] at hmle; omega
  have hdisj02F := hdisj_AF2 c0 hc0U hc0L hne20.symm hW0_8 hw0_4 hm2_le_m0
  have hdisj12F := hdisj_AF2 c1 hc1U hc1L hne21.symm hW1_8 hw1_4 hm2_le_m1
  -- Define Bad := (P \ F) \ A c2!
  let Bad := (ctx.P \ ctx.F) \ ctx.A c2
  have hBad_card : Bad.card + ctx.F.card = 3 + (ctx.A c2 ∩ ctx.F).card := by
    have h1 := card_sdiff_add_card_inter (ctx.P \ ctx.F) (ctx.A c2)
    have h2 := card_sdiff_add_card_inter ctx.P ctx.F
    have h3 := card_sdiff_add_card_inter (ctx.A c2) ctx.F
    have hEq : (ctx.P \ ctx.F) ∩ ctx.A c2 = ctx.A c2 \ ctx.F := by
      ext v; simp only [mem_inter, mem_sdiff]; exact ⟨fun ⟨⟨_, hnF⟩, hv2⟩ => ⟨hv2, hnF⟩, fun ⟨hv2, hnF⟩ => ⟨⟨ctx.hAsub c2 hv2, hnF⟩, hv2⟩⟩
    rw [hEq] at h1; rw [inter_eq_right.mpr ctx.hFsub] at h2; dsimp only [Bad]; omega
  have hBad_le2 : Bad.card ≤ 2 := by
    have hm_sum : (ctx.A c0 ∩ ctx.F).card + (ctx.A c2 ∩ ctx.F).card ≤ ctx.F.card := by
      have hd : Disjoint (ctx.A c0 ∩ ctx.F) (ctx.A c2 ∩ ctx.F) :=
        disjoint_left.mpr fun v h1 h2 => disjoint_left.mp hdisj02F h1 (mem_inter.mp h2).1
      rw [← card_union_of_disjoint hd]
      exact card_le_card (union_subset inter_subset_right inter_subset_right)
    -- If m2 = 0: Bad.card = 3 - |F| <= 1; if m2 >= 1: |F| >= 2 * m2 => Bad.card = 3 + m2 - |F| <= 3 - m2 <= 2!
    omega
  -- Key Unified Lemma: (A c0 ∩ A c1) \ Bad ⊆ W0_P, hence |((A c0 ∩ A c1) \ Bad)| <= 1!
  have hI01_sdiff_Bad_le1 : ((ctx.A c0 ∩ ctx.A c1) \ Bad).card ≤ 1 := by
    -- Show every z ∈ (A c0 ∩ A c1) \ Bad has d4 z = 0!
    have hsubW0 : (ctx.A c0 ∩ ctx.A c1) \ Bad ⊆ ctx.P.filter fun x => ctx.d4 x = 0 := by
      by_cases hex_ew6 : ∃ cH0 ∈ ctx.Heavy, ctx.w cH0 = 6 ∧ ctx.A cH0 = ∅
      · obtain ⟨cH0, _, hwH0_6, hAH0⟩ := hex_ew6
        intro z hz
        have hz0 := (mem_inter.mp (mem_sdiff.mp hz).1).1
        have hz1 := (mem_inter.mp (mem_sdiff.mp hz).1).2
        have hznBad := (mem_sdiff.mp hz).2
        refine mem_filter.mpr ⟨ctx.hAsub c0 hz0, ?_⟩
        have hq3 := ctx.P_q_le3 (ctx.hAsub c0 hz0); by_contra hne0
        have hhit := ctx.P6_empty_w6_hit hwH0_6 hAH0 (by omega : 8 ≤ ctx.W c0) hz0 (by omega)
        by_cases hzF : z ∈ ctx.F
        · rw [if_pos hzF] at hhit
          have hnd2 : 2 ≤ ctx.need z := by
            rw [← ctx.hAdeg z (ctx.hAsub c0 hz0)]
            have hsub : ({c0, c1} : Finset (Fin 7)) ⊆ univ.filter fun c => z ∈ ctx.A c := fun c hc => by
              rcases mem_insert.mp hc with rfl | h'; exact mem_filter.mpr ⟨mem_univ _, hz0⟩
              rw [mem_singleton.mp h']; exact mem_filter.mpr ⟨mem_univ _, hz1⟩
            exact (by rw [card_pair hne10.symm] : 2 ≤ ({c0, c1} : Finset (Fin 7)).card).trans (card_le_card hsub)
          omega
        · rw [if_neg hzF] at hhit
          have hz2 : z ∈ ctx.A c2 := by
            by_contra hn2; exact hznBad (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨ctx.hAsub c0 hz0, hzF⟩, hn2⟩)
          have hnd3 : 3 ≤ ctx.need z := by
            rw [← ctx.hAdeg z (ctx.hAsub c0 hz0)]
            have hsub : ({c0, c1, c2} : Finset (Fin 7)) ⊆ univ.filter fun c => z ∈ ctx.A c := fun c hc => by
              rcases mem_insert.mp hc with rfl | h'; exact mem_filter.mpr ⟨mem_univ _, hz0⟩
              rcases mem_insert.mp h' with rfl | h''; exact mem_filter.mpr ⟨mem_univ _, hz1⟩
              rw [mem_singleton.mp h'']; exact mem_filter.mpr ⟨mem_univ _, hz2⟩
            have hc := card_le_card hsub
            rw [card_insert_of_notMem (by simp [hne10.symm, hne20.symm]), card_pair hne21.symm] at hc; exact hc
          omega
      · push Not at hex_ew6
        -- No empty w=6 => every nonempty Heavy has w=6, |A|=1!
        have h2w6 := ctx.heavy4_two_w6_of_a2 hH4 haH2
        have hsub_ne : ctx.Heavy.filter (fun c => ctx.w c = 6) ⊆ ctx.Heavy.filter fun c => (ctx.A c).Nonempty := fun c hc =>
          mem_filter.mpr ⟨(mem_filter.mp hc).1, hex_ew6 c (mem_filter.mp hc).1 (mem_filter.mp hc).2⟩
        have hne_le2 : (ctx.Heavy.filter fun c => (ctx.A c).Nonempty).card ≤ 2 := by
          have h1 : (ctx.Heavy.filter fun c => (ctx.A c).Nonempty).card ≤ ∑ cH ∈ ctx.Heavy, (ctx.A cH).card := by
            calc _ = ∑ _c ∈ ctx.Heavy.filter (fun c => (ctx.A c).Nonempty), 1 := by simp
              _ ≤ ∑ c ∈ ctx.Heavy.filter (fun c => (ctx.A c).Nonempty), (ctx.A c).card := sum_le_sum fun c hc => card_pos.mpr (mem_filter.mp hc).2
              _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)
          omega
        have hEq_w6 : ctx.Heavy.filter (fun c => ctx.w c = 6) = ctx.Heavy.filter fun c => (ctx.A c).Nonempty :=
          eq_of_subset_of_card_le hsub_ne (by omega)
        have hallH_w6_1 : ∀ cH ∈ ctx.Heavy, (ctx.A cH).Nonempty → ctx.w cH = 6 ∧ (ctx.A cH).card = 1 := fun cH hcHH hne => by
          have hw6 := (mem_filter.mp (hEq_w6.symm ▸ mem_filter.mpr ⟨hcHH, hne⟩)).2
          obtain ⟨cH', hcH'm⟩ := card_pos.mp (by
            rw [card_erase_of_mem (mem_filter.mpr ⟨hcHH, hne⟩), ← hEq_w6]; omega :
            0 < ((ctx.Heavy.filter fun c => (ctx.A c).Nonempty).erase cH).card)
          have hne' := (mem_erase.mp hcH'm).1; have hm' := mem_of_mem_erase hcH'm
          have hpos : 1 ≤ (ctx.A cH).card := card_pos.mpr hne
          have hpos' : 1 ≤ (ctx.A cH').card := card_pos.mpr (mem_filter.mp hm').2
          have hle : (ctx.A cH).card + (ctx.A cH').card ≤ ∑ c ∈ ctx.Heavy, (ctx.A c).card := by
            rw [← sum_pair (f := fun c => (ctx.A c).card) hne'.symm]
            exact sum_le_sum_of_subset (fun c hc => by
              rcases mem_insert.mp hc with rfl | h'; exact hcHH; rw [mem_singleton.mp h']; exact (mem_filter.mp hm').1)
          exact ⟨hw6, by omega⟩
        -- No Heavy color can hit any z ∈ A c0 \ Bad!
        have hnoH_hit : ∀ cH ∈ ctx.Heavy, ∀ z ∈ ctx.A c0 \ Bad, z ∉ ctx.A cH := fun cH hcHH z hz hzH => by
          have hz0 := (mem_sdiff.mp hz).1; have hznBad := (mem_sdiff.mp hz).2
          have hz_cov : z ∈ ctx.F ∨ z ∈ ctx.A c2 := by
            by_cases hzF : z ∈ ctx.F; exact Or.inl hzF
            by_cases hz2 : z ∈ ctx.A c2; exact Or.inr hz2
            exact absurd (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨ctx.hAsub c0 hz0, hzF⟩, hz2⟩) hznBad
          by_cases hcHU : cH ∈ U
          · obtain ⟨hw6, h1⟩ := hallH_w6_1 cH hcHH ⟨z, hzH⟩
            have hsing : ctx.A cH = {z} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hzH) (by rw [card_singleton, h1])).symm
            have hms := ctx.master_score hcHU hzH
            have hsc1 : 1 ≤ ctx.score U cH z := by
              rcases hz_cov with hzF | hz2
              · rw [if_pos hzF] at hms; omega
              · have : 1 ≤ ctx.saved U z := card_pos.mpr ⟨c2, mem_filter.mpr ⟨mem_univ c2, hc2nU, hz2⟩⟩; omega
            refine hno cH hcHU (Or.inl fun b => ?_)
            by_cases hb0 : b = 0
            · subst hb0; rw [hsing]; exact Nat.le_zero.mpr (card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun v hv => by have hEq := mem_singleton.mp (mem_filter.mp hv).1; subst hEq; have := (mem_filter.mp hv).2; omega))
            · exact (card_le_card (filter_subset _ _)).trans (by omega)
          · -- cH ∉ U => z ∈ A c0 \ Bad has bon >= 2! Since |A c0 \ Bad| >= 4 - 2 = 2, ∃ v2 != z in A c0 \ Bad with bon >= 1!
            have hA0_sdiff_ge2 : 2 ≤ (ctx.A c0 \ Bad).card := by
              have h1 := card_sdiff_add_card_inter (ctx.A c0) Bad
              have hle := (card_le_card (inter_subset_right (s₁ := ctx.A c0) (s₂ := Bad))).trans hBad_le2; omega
            obtain ⟨v2, hv2e⟩ := card_pos.mp (by rw [card_erase_of_mem hz]; omega : 0 < ((ctx.A c0 \ Bad).erase z).card)
            have hv2_0 := (mem_sdiff.mp (mem_of_mem_erase hv2e)).1
            have hv2_nBad := (mem_sdiff.mp (mem_of_mem_erase hv2e)).2
            have hms_z := ctx.master_score hc0U hz0
            have hsc_z : 4 ≤ ctx.score U c0 z := by
              rcases hz_cov with hzF | hz2
              · rw [if_pos hzF] at hms_z
                have : 1 ≤ ctx.saved U z := card_pos.mpr ⟨cH, mem_filter.mpr ⟨mem_univ cH, hcHU, hzH⟩⟩; omega
              · have hne2H : c2 ≠ cH := fun h => disjoint_left.mp hdLH hc2L (h ▸ hcHH)
                have h2 : 2 ≤ ctx.saved U z := by
                  have hsub : ({c2, cH} : Finset (Fin 7)) ⊆ univ.filter fun c => c ∉ U ∧ z ∈ ctx.A c := fun c hc => by
                    rcases mem_insert.mp hc with rfl | h'; exact mem_filter.mpr ⟨mem_univ _, hc2nU, hz2⟩
                    rw [mem_singleton.mp h']; exact mem_filter.mpr ⟨mem_univ _, hcHU, hzH⟩
                  exact (by rw [card_pair hne2H] : 2 ≤ ({c2, cH} : Finset (Fin 7)).card).trans (card_le_card hsub)
                omega
            have hms_2 := ctx.master_score hc0U hv2_0
            have hsc_2 : 3 ≤ ctx.score U c0 v2 := by
              by_cases hv2F : v2 ∈ ctx.F; rw [if_pos hv2F] at hms_2; omega
              have hv2_2 : v2 ∈ ctx.A c2 := by
                by_contra hn2; exact hv2_nBad (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨ctx.hAsub c0 hv2_0, hv2F⟩, hn2⟩)
              have : 1 ≤ ctx.saved U v2 := card_pos.mpr ⟨c2, mem_filter.mpr ⟨mem_univ c2, hc2nU, hv2_2⟩⟩; omega
            exact ctx.P6_W8_no_2good hno hc0U hW0_8 hz0 hv2_0 (mem_erase.mp hv2e).1.symm (by omega) (by omega)
        -- Now every z ∈ (A c0 ∩ A c1) \ Bad has exact need = 2 (if z ∈ F) or = 3 (if z ∉ F) => d4 z = 0!
        intro z hz
        have hz0 := (mem_inter.mp (mem_sdiff.mp hz).1).1
        have hz1 := (mem_inter.mp (mem_sdiff.mp hz).1).2
        have hznBad := (mem_sdiff.mp hz).2
        refine mem_filter.mpr ⟨ctx.hAsub c0 hz0, ?_⟩
        have hq3 := ctx.P_q_le3 (ctx.hAsub c0 hz0); by_contra hne0
        have hpar := ctx.P6_need_parity (ctx.hAsub c0 hz0) (by omega)
        by_cases hzF : z ∈ ctx.F
        · have hzn2 : z ∉ ctx.A c2 := fun hz2 => disjoint_left.mp hdisj02F (mem_inter.mpr ⟨hz0, hzF⟩) hz2
          have hnd2 : ctx.need z = 2 := by
            rw [← ctx.hAdeg z (ctx.hAsub c0 hz0)]
            have hEq : univ.filter (fun c => z ∈ ctx.A c) = {c0, c1} := by
              ext c; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]; constructor
              · intro hzc
                rcases ctx.hw_split c with h4 | h6
                · have hcL : c ∈ ctx.Light := mem_filter.mpr ⟨mem_univ c, h4⟩; rw [hL_eq] at hcL
                  rcases mem_insert.mp hcL with rfl | h'; exact Or.inl rfl
                  rcases mem_insert.mp h' with rfl | h''; exact Or.inr rfl
                  rw [mem_singleton.mp h''] at hzc; exact absurd hzc hzn2
                · exact absurd hzc (hnoH_hit c (mem_filter.mpr ⟨mem_univ c, h6⟩) z (mem_sdiff.mpr ⟨hz0, hznBad⟩))
              · rintro (rfl | rfl); exact hz0; exact hz1
            rw [hEq, card_pair hne10.symm]
          have := hpar.2 hzF; omega
        · have hz2 : z ∈ ctx.A c2 := by
            by_contra hn2; exact hznBad (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨ctx.hAsub c0 hz0, hzF⟩, hn2⟩)
          have hnd3 : ctx.need z = 3 := by
            rw [← ctx.hAdeg z (ctx.hAsub c0 hz0)]
            have hEq : univ.filter (fun c => z ∈ ctx.A c) = {c0, c1, c2} := by
              ext c; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]; constructor
              · intro hzc
                rcases ctx.hw_split c with h4 | h6
                · have hcL : c ∈ ctx.Light := mem_filter.mpr ⟨mem_univ c, h4⟩; rw [hL_eq] at hcL; simp_all
                · exact absurd hzc (hnoH_hit c (mem_filter.mpr ⟨mem_univ c, h6⟩) z (mem_sdiff.mpr ⟨hz0, hznBad⟩))
              · rintro (rfl | rfl | rfl); exact hz0; exact hz1; exact hz2
            rw [hEq, card_insert_of_notMem (by simp [hne10.symm, hne20.symm]), card_pair hne21.symm]
          have := hpar.1 hzF; omega
    exact (card_le_card hsubW0).trans hW0_1
  -- Now finish in 3 tiny cases on Bad.card ∈ {0, 1, 2}!
  have hI01_ge2 : 2 ≤ (ctx.A c0 ∩ ctx.A c1).card := by
    have hu := card_union_add_card_inter (ctx.A c0) (ctx.A c1)
    have hle := card_le_card (union_subset (ctx.hAsub c0) (ctx.hAsub c1)); omega
  by_cases hBad0 : Bad.card = 0
  · have h1 := card_sdiff_add_card_inter (ctx.A c0 ∩ ctx.A c1) Bad
    have hle : ((ctx.A c0 ∩ ctx.A c1) ∩ Bad).card ≤ 0 := (card_le_card inter_subset_right).trans (by omega)
    omega
  · by_cases hBad1 : Bad.card = 1
    · -- Bad = {u0}, |A c0 ∩ A c1| = 2 (so A c0 ∪ A c1 = P!), u0 ∈ A c0 ∩ A c1!
      obtain ⟨u0, hu0_eq⟩ := card_eq_one.mp hBad1
      have h1 := card_sdiff_add_card_inter (ctx.A c0 ∩ ctx.A c1) Bad
      have hle : ((ctx.A c0 ∩ ctx.A c1) ∩ Bad).card ≤ 1 := (card_le_card inter_subset_right).trans (by omega)
      have hI01_2 : (ctx.A c0 ∩ ctx.A c1).card = 2 := by omega
      have hU01_eqP : ctx.A c0 ∪ ctx.A c1 = ctx.P := by
        have hu := card_union_add_card_inter (ctx.A c0) (ctx.A c1)
        exact eq_of_subset_of_card_le (union_subset (ctx.hAsub c0) (ctx.hAsub c1)) (by omega)
      have hu0_in01 : u0 ∈ ctx.A c0 ∩ ctx.A c1 := by
        have hpos : 1 ≤ ((ctx.A c0 ∩ ctx.A c1) ∩ Bad).card := by omega
        obtain ⟨x, hx⟩ := card_pos.mp hpos
        have hEq : x = u0 := mem_singleton.mp (hu0_eq ▸ (mem_inter.mp hx).2)
        exact hEq ▸ (mem_inter.mp hx).1
      -- Check |F| = 2 vs |F| >= 3!
      by_cases hF2eq : ctx.F.card = 2
      · -- |F| = 2, m2 = 0! By P6_F2_every_4blk_hits_P, S c0 ∩ P = {y0}!
        -- Since y0 ∉ A c0 and A c0 ∪ A c1 = P: y0 ∈ A c1 \ {u0} = A c1 \ Bad!
        -- So y0 ∈ A c1 \ Bad AND y0 ∈ S c0 => score U c1 y0 >= 4, and |A c1 \ Bad| = 3 gives v2 != y0 with score >= 3!
        have hS0_1 := (ctx.P6_F2_every_4blk_hits_P hP6 hF2eq).2 c0 hw0_4
        obtain ⟨y0, hy0m⟩ := card_pos.mp (by omega : 0 < (ctx.S c0 ∩ ctx.P).card)
        have hy0S := (mem_inter.mp hy0m).1; have hy0P := (mem_inter.mp hy0m).2
        have hy0n0 : y0 ∉ ctx.A c0 := fun h => (ctx.hAval c0 y0 h).1 hy0S
        have hy0_1 : y0 ∈ ctx.A c1 := by
          rcases mem_union.mp (hU01_eqP.symm ▸ hy0P) with h0 | h1; exact absurd h0 hy0n0; exact h1
        have hy0_ne : y0 ≠ u0 := fun h => hy0n0 (h ▸ (mem_inter.mp hu0_in01).1)
        have hy0_nBad : y0 ∉ Bad := by rw [hu0_eq, mem_singleton]; exact hy0_ne
        have hA1_sdiff_3 : (ctx.A c1 \ Bad).card = 3 := by
          have hEq : ctx.A c1 \ Bad = (ctx.A c1).erase u0 := by
            rw [hu0_eq]; ext v; simp [mem_sdiff, mem_erase, and_comm]
          rw [hEq, card_erase_of_mem (mem_inter.mp hu0_in01).2, hA1_4]
        obtain ⟨v2, hv2e⟩ := card_pos.mp (by
          rw [card_erase_of_mem (mem_sdiff.mpr ⟨hy0_1, hy0_nBad⟩), hA1_sdiff_3]; omega :
          0 < ((ctx.A c1 \ Bad).erase y0).card)
        have hv2_1 := (mem_sdiff.mp (mem_of_mem_erase hv2e)).1
        have hv2_nBad := (mem_sdiff.mp (mem_of_mem_erase hv2e)).2
        have hHb := ctx.P6_Hbonus_of_SL hne10.symm hc0L hy0S
        have hms_y := ctx.master_score hc1U hy0_1
        have hsc_y : 4 ≤ ctx.score U c1 y0 := by
          by_cases hyF : y0 ∈ ctx.F; rw [if_pos hyF] at hms_y; omega
          have hy2 : y0 ∈ ctx.A c2 := by
            by_contra hn2; exact hy0_nBad (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hy0P, hyF⟩, hn2⟩)
          have : 1 ≤ ctx.saved U y0 := card_pos.mpr ⟨c2, mem_filter.mpr ⟨mem_univ c2, hc2nU, hy2⟩⟩; omega
        have hms_2 := ctx.master_score hc1U hv2_1
        have hsc_2 : 3 ≤ ctx.score U c1 v2 := by
          by_cases hvF : v2 ∈ ctx.F; rw [if_pos hvF] at hms_2; omega
          have hv2_2 : v2 ∈ ctx.A c2 := by
            by_contra hn2; exact hv2_nBad (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨ctx.hAsub c1 hv2_1, hvF⟩, hn2⟩)
          have : 1 ≤ ctx.saved U v2 := card_pos.mpr ⟨c2, mem_filter.mpr ⟨mem_univ c2, hc2nU, hv2_2⟩⟩; omega
        exact ctx.P6_W8_no_2good hno hc1U hW1_8 hy0_1 hv2_1 (mem_erase.mp hv2e).1.symm (by omega) (by omega)
      · -- |F| >= 3! Since Bad.card = 1, m2 = |F| - 2 >= 1!
        -- So (A c0 \ Bad) and (A c1 \ Bad) (each size 3!) live inside P \ (Bad ∪ (A c2 ∩ F)) (size 6 - 1 - m2 <= 4)!
        -- Therefore |(A c0 \ Bad) ∩ (A c1 \ Bad)| >= 3 + 3 - 4 = 2, contradicting hI01_sdiff_Bad_le1!!
        have hm2_ge1 : 1 ≤ (ctx.A c2 ∩ ctx.F).card := by omega
        have hsub0 : ctx.A c0 \ Bad ⊆ (ctx.P \ Bad) \ (ctx.A c2 ∩ ctx.F) := fun v hv => by
          have hv0 := (mem_sdiff.mp hv).1; have hnb := (mem_sdiff.mp hv).2
          exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨ctx.hAsub c0 hv0, hnb⟩, fun hv2F =>
            disjoint_left.mp hdisj02F (mem_inter.mpr ⟨hv0, (mem_inter.mp hv2F).2⟩) (mem_inter.mp hv2F).1⟩
        have hsub1 : ctx.A c1 \ Bad ⊆ (ctx.P \ Bad) \ (ctx.A c2 ∩ ctx.F) := fun v hv => by
          have hv1 := (mem_sdiff.mp hv).1; have hnb := (mem_sdiff.mp hv).2
          exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨ctx.hAsub c1 hv1, hnb⟩, fun hv2F =>
            disjoint_left.mp hdisj12F (mem_inter.mpr ⟨hv1, (mem_inter.mp hv2F).2⟩) (mem_inter.mp hv2F).1⟩
        have hA2F_sub : ctx.A c2 ∩ ctx.F ⊆ ctx.P \ Bad := fun v hv =>
          mem_sdiff.mpr ⟨ctx.hAsub c2 (mem_inter.mp hv).1, fun hb => (mem_sdiff.mp (mem_sdiff.mp hb).1).2 (mem_inter.mp hv).2⟩
        have hBad_subP : Bad ⊆ ctx.P := sdiff_subset.trans sdiff_subset
        have htot_le4 : ((ctx.P \ Bad) \ (ctx.A c2 ∩ ctx.F)).card ≤ 4 := by
          rw [card_sdiff_of_subset hA2F_sub, card_sdiff_of_subset hBad_subP, hP6, hBad1]; omega
        have h0_3 : (ctx.A c0 \ Bad).card = 3 := by
          have hEq : ctx.A c0 \ Bad = (ctx.A c0).erase u0 := by rw [hu0_eq]; ext v; simp [mem_sdiff, mem_erase, and_comm]
          rw [hEq, card_erase_of_mem (mem_inter.mp hu0_in01).1, hA0_4]
        have h1_3 : (ctx.A c1 \ Bad).card = 3 := by
          have hEq : ctx.A c1 \ Bad = (ctx.A c1).erase u0 := by rw [hu0_eq]; ext v; simp [mem_sdiff, mem_erase, and_comm]
          rw [hEq, card_erase_of_mem (mem_inter.mp hu0_in01).2, hA1_4]
        have hu := card_union_add_card_inter (ctx.A c0 \ Bad) (ctx.A c1 \ Bad)
        have hle := (card_le_card (union_subset hsub0 hsub1)).trans htot_le4
        have hEq_int : (ctx.A c0 \ Bad) ∩ (ctx.A c1 \ Bad) = (ctx.A c0 ∩ ctx.A c1) \ Bad := by
          ext v; simp only [mem_inter, mem_sdiff]; tauto
        rw [hEq_int] at hu; omega
    · -- Bad.card = 2 => |F| = 2, m2 = 1, m0 = 1, m1 = 1!
      have hBad2 : Bad.card = 2 := by omega
      have hF2eq : ctx.F.card = 2 := by
        have hm_sum : (ctx.A c0 ∩ ctx.F).card + (ctx.A c2 ∩ ctx.F).card ≤ ctx.F.card := by
          have hd : Disjoint (ctx.A c0 ∩ ctx.F) (ctx.A c2 ∩ ctx.F) :=
            disjoint_left.mpr fun v h1 h2 => disjoint_left.mp hdisj02F h1 (mem_inter.mp h2).1
          rw [← card_union_of_disjoint hd]
          exact card_le_card (union_subset inter_subset_right inter_subset_right)
        omega
      have hm2_1 : (ctx.A c2 ∩ ctx.F).card = 1 := by omega
      have hm0_1 : (ctx.A c0 ∩ ctx.F).card = 1 := by
        have hd : Disjoint (ctx.A c0 ∩ ctx.F) (ctx.A c2 ∩ ctx.F) :=
          disjoint_left.mpr fun v h1 h2 => disjoint_left.mp hdisj02F h1 (mem_inter.mp h2).1
        have hle := card_le_card (union_subset (inter_subset_right (s₁ := ctx.A c0) (s₂ := ctx.F)) (inter_subset_right (s₁ := ctx.A c2) (s₂ := ctx.F)))
        rw [card_union_of_disjoint hd] at hle; omega
      have hm1_1 : (ctx.A c1 ∩ ctx.F).card = 1 := by
        have hd : Disjoint (ctx.A c1 ∩ ctx.F) (ctx.A c2 ∩ ctx.F) :=
          disjoint_left.mpr fun v h1 h2 => disjoint_left.mp hdisj12F h1 (mem_inter.mp h2).1
        have hle := card_le_card (union_subset (inter_subset_right (s₁ := ctx.A c1) (s₂ := ctx.F)) (inter_subset_right (s₁ := ctx.A c2) (s₂ := ctx.F)))
        rw [card_union_of_disjoint hd] at hle; omega
      -- Let F = {f0, f2} where A c2 ∩ F = {f2}, and A c0 ∩ F = A c1 ∩ F = {f0}!
      obtain ⟨f2, hf2_eq⟩ := card_eq_one.mp hm2_1
      have hf2m : f2 ∈ ctx.A c2 ∩ ctx.F := hf2_eq.symm ▸ mem_singleton_self f2
      have hf2_2 := (mem_inter.mp hf2m).1; have hf2F := (mem_inter.mp hf2m).2
      obtain ⟨f0, hf0_eq⟩ := card_eq_one.mp (by rw [card_erase_of_mem hf2F, hF2eq] : (ctx.F.erase f2).card = 1)
      have hf0m : f0 ∈ ctx.F.erase f2 := hf0_eq.symm ▸ mem_singleton_self f0
      have hne_f02 : f0 ≠ f2 := (mem_erase.mp hf0m).1; have hf0F : f0 ∈ ctx.F := mem_of_mem_erase hf0m
      have hf0_in0 : f0 ∈ ctx.A c0 := by
        obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < (ctx.A c0 ∩ ctx.F).card)
        have hne : x ≠ f2 := fun h => disjoint_left.mp hdisj02F hx (h ▸ hf2_2)
        have hEq : x = f0 := mem_singleton.mp (hf0_eq ▸ mem_erase.mpr ⟨hne, (mem_inter.mp hx).2⟩)
        exact hEq ▸ (mem_inter.mp hx).1
      have hf0_in1 : f0 ∈ ctx.A c1 := by
        obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < (ctx.A c1 ∩ ctx.F).card)
        have hne : x ≠ f2 := fun h => disjoint_left.mp hdisj12F hx (h ▸ hf2_2)
        have hEq : x = f0 := mem_singleton.mp (hf0_eq ▸ mem_erase.mpr ⟨hne, (mem_inter.mp hx).2⟩)
        exact hEq ▸ (mem_inter.mp hx).1
      have hf0_nBad : f0 ∉ Bad := fun hb => (mem_sdiff.mp (mem_sdiff.mp hb).1).2 hf0F
      -- So (A c0 ∩ A c1) \ Bad = {f0}! Hence A c0 ∩ A c1 ∩ (A c2 \ F) = ∅!
      have hI01_eq_f0 : (ctx.A c0 ∩ ctx.A c1) \ Bad = {f0} :=
        (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨mem_inter.mpr ⟨hf0_in0, hf0_in1⟩, hf0_nBad⟩))
          (by rw [card_singleton]; exact hI01_sdiff_Bad_le1)).symm
      -- Also |A c2 \ F| = 2, and |A c0 ∩ (A c2 \ F)| >= 1, |A c1 ∩ (A c2 \ F)| >= 1, and they are disjoint!
      have hA2sF_2 : (ctx.A c2 \ ctx.F).card = 2 := by have := card_sdiff_add_card_inter (ctx.A c2) ctx.F; omega
      have h0_sF_3 : (ctx.A c0 \ ctx.F).card = 3 := by have := card_sdiff_add_card_inter (ctx.A c0) ctx.F; omega
      have h1_sF_3 : (ctx.A c1 \ ctx.F).card = 3 := by have := card_sdiff_add_card_inter (ctx.A c1) ctx.F; omega
      have hPsF_4 : (ctx.P \ ctx.F).card = 4 := by rw [card_sdiff_of_subset ctx.hFsub, hP6, hF2eq]
      have h0_hit2 : 1 ≤ (ctx.A c0 ∩ (ctx.A c2 \ ctx.F)).card := by
        have hu := card_union_add_card_inter (ctx.A c0 \ ctx.F) (ctx.A c2 \ ctx.F)
        have hle := card_le_card (union_subset (sdiff_subset_sdiff (ctx.hAsub c0) (Subset.refl ctx.F)) (sdiff_subset_sdiff (ctx.hAsub c2) (Subset.refl ctx.F)))
        have hsub : (ctx.A c0 \ ctx.F) ∩ (ctx.A c2 \ ctx.F) ⊆ ctx.A c0 ∩ (ctx.A c2 \ ctx.F) :=
          fun v hv => mem_inter.mpr ⟨sdiff_subset (mem_inter.mp hv).1, (mem_inter.mp hv).2⟩
        have := card_le_card hsub; omega
      have h1_hit2 : 1 ≤ (ctx.A c1 ∩ (ctx.A c2 \ ctx.F)).card := by
        have hu := card_union_add_card_inter (ctx.A c1 \ ctx.F) (ctx.A c2 \ ctx.F)
        have hle := card_le_card (union_subset (sdiff_subset_sdiff (ctx.hAsub c1) (Subset.refl ctx.F)) (sdiff_subset_sdiff (ctx.hAsub c2) (Subset.refl ctx.F)))
        have hsub : (ctx.A c1 \ ctx.F) ∩ (ctx.A c2 \ ctx.F) ⊆ ctx.A c1 ∩ (ctx.A c2 \ ctx.F) :=
          fun v hv => mem_inter.mpr ⟨sdiff_subset (mem_inter.mp hv).1, (mem_inter.mp hv).2⟩
        have := card_le_card hsub; omega
      have hdisj_01_on2 : Disjoint (ctx.A c0 ∩ (ctx.A c2 \ ctx.F)) (ctx.A c1 ∩ (ctx.A c2 \ ctx.F)) :=
        disjoint_left.mpr fun v h0 h1 => by
          have hv0 := (mem_inter.mp h0).1; have hv1 := (mem_inter.mp h1).1
          have hv2 := (mem_sdiff.mp (mem_inter.mp h0).2).1; have hvnF := (mem_sdiff.mp (mem_inter.mp h0).2).2
          have hv_nBad : v ∉ Bad := fun hb => (mem_sdiff.mp hb).2 hv2
          have hEq : v = f0 := mem_singleton.mp (hI01_eq_f0 ▸ mem_sdiff.mpr ⟨mem_inter.mpr ⟨hv0, hv1⟩, hv_nBad⟩)
          exact hvnF (hEq ▸ hf0F)
      -- So A c0 ∪ A c1 contains A c2 \ F (size 2), and A c0 \ F (size 3) + Bad (size 2) => Bad ⊆ A c0 ∩ A c1!
      have hBad_sub0 : Bad ⊆ ctx.A c0 := by
        have hcard1 : (ctx.A c0 ∩ (ctx.A c2 \ ctx.F)).card = 1 := by
          have hle := card_le_card (union_subset (inter_subset_right (s₁ := ctx.A c0) (s₂ := ctx.A c2 \ ctx.F)) (inter_subset_right (s₁ := ctx.A c1) (s₂ := ctx.A c2 \ ctx.F)))
          rw [card_union_of_disjoint hdisj_01_on2] at hle; omega
        have hsub : (ctx.A c0 \ ctx.F) \ (ctx.A c2 \ ctx.F) ⊆ Bad := fun v hv =>
          mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨ctx.hAsub c0 (mem_sdiff.mp (mem_sdiff.mp hv).1).1, (mem_sdiff.mp (mem_sdiff.mp hv).1).2⟩,
            fun hv2 => (mem_sdiff.mp hv).2 (mem_sdiff.mpr ⟨hv2, (mem_sdiff.mp (mem_sdiff.mp hv).1).2⟩)⟩
        have hc : ((ctx.A c0 \ ctx.F) \ (ctx.A c2 \ ctx.F)).card = 2 := by
          have h1 := card_sdiff_add_card_inter (ctx.A c0 \ ctx.F) (ctx.A c2 \ ctx.F)
          have hEq : (ctx.A c0 \ ctx.F) ∩ (ctx.A c2 \ ctx.F) = ctx.A c0 ∩ (ctx.A c2 \ ctx.F) := by
            ext v; simp only [mem_inter, mem_sdiff]; tauto
          rw [hEq] at h1; omega
        rw [← eq_of_subset_of_card_le hsub (by omega)]
        exact sdiff_subset.trans sdiff_subset
      have hBad_sub1 : Bad ⊆ ctx.A c1 := by
        have hcard1 : (ctx.A c1 ∩ (ctx.A c2 \ ctx.F)).card = 1 := by
          have hle := card_le_card (union_subset (inter_subset_right (s₁ := ctx.A c0) (s₂ := ctx.A c2 \ ctx.F)) (inter_subset_right (s₁ := ctx.A c1) (s₂ := ctx.A c2 \ ctx.F)))
          rw [card_union_of_disjoint hdisj_01_on2] at hle; omega
        have hsub : (ctx.A c1 \ ctx.F) \ (ctx.A c2 \ ctx.F) ⊆ Bad := fun v hv =>
          mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨ctx.hAsub c1 (mem_sdiff.mp (mem_sdiff.mp hv).1).1, (mem_sdiff.mp (mem_sdiff.mp hv).1).2⟩,
            fun hv2 => (mem_sdiff.mp hv).2 (mem_sdiff.mpr ⟨hv2, (mem_sdiff.mp (mem_sdiff.mp hv).1).2⟩)⟩
        have hc : ((ctx.A c1 \ ctx.F) \ (ctx.A c2 \ ctx.F)).card = 2 := by
          have h1 := card_sdiff_add_card_inter (ctx.A c1 \ ctx.F) (ctx.A c2 \ ctx.F)
          have hEq : (ctx.A c1 \ ctx.F) ∩ (ctx.A c2 \ ctx.F) = ctx.A c1 ∩ (ctx.A c2 \ ctx.F) := by
            ext v; simp only [mem_inter, mem_sdiff]; tauto
          rw [hEq] at h1; omega
        rw [← eq_of_subset_of_card_le hsub (by omega)]
        exact sdiff_subset.trans sdiff_subset
      -- By P6_F2_every_4blk_hits_P: (S c0 ∩ P).card = 1 AND (S c1 ∩ P).card = 1!
      -- Show BOTH S c0 ∩ P and S c1 ∩ P must contain f2 => contradicts d4 f2 <= 1!
      have hS0_f2 : f2 ∈ ctx.S c0 := by
        have hS0_1 := (ctx.P6_F2_every_4blk_hits_P hP6 hF2eq).2 c0 hw0_4
        obtain ⟨y0, hy0m⟩ := card_pos.mp (by omega : 0 < (ctx.S c0 ∩ ctx.P).card)
        have hy0S := (mem_inter.mp hy0m).1; have hy0P := (mem_inter.mp hy0m).2
        have hy0n0 : y0 ∉ ctx.A c0 := fun h => (ctx.hAval c0 y0 h).1 hy0S
        by_cases hEq : y0 = f2; exact hEq ▸ hy0S
        exfalso
        have hy0_nF : y0 ∉ ctx.F := fun hf => by
          have hEq0 : y0 = f0 := mem_singleton.mp (hf0_eq ▸ mem_erase.mpr ⟨hEq, hf⟩)
          exact hy0n0 (hEq0 ▸ hf0_in0)
        have hy0_nBad : y0 ∉ Bad := fun hb => hy0n0 (hBad_sub0 hb)
        have hy0_2 : y0 ∈ ctx.A c2 := by by_contra hn2; exact hy0_nBad (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hy0P, hy0_nF⟩, hn2⟩)
        -- Since y0 ∈ A c2 \ F and y0 ∉ A c0, y0 MUST be in A c1! (Because A c0 ∩ (A c2 \ F) and A c1 ∩ (A c2 \ F) partition A c2 \ F!)
        have hpart : (ctx.A c0 ∩ (ctx.A c2 \ ctx.F)) ∪ (ctx.A c1 ∩ (ctx.A c2 \ ctx.F)) = ctx.A c2 \ ctx.F :=
          eq_of_subset_of_card_le (union_subset inter_subset_right inter_subset_right)
            (by rw [card_union_of_disjoint hdisj_01_on2]; omega)
        have hy0_1 : y0 ∈ ctx.A c1 := by
          rcases mem_union.mp (hpart.symm ▸ mem_sdiff.mpr ⟨hy0_2, hy0_nF⟩) with h0 | h1
          · exact absurd (mem_inter.mp h0).1 hy0n0
          · exact (mem_inter.mp h1).1
        -- Now y0 ∈ A c1 ∩ A c2 ∩ S c0 (score >= 4) and f0 ∈ A c1 ∩ F (score >= 3) => kill c1!
        have hsav_y : 1 ≤ ctx.saved U y0 := card_pos.mpr ⟨c2, mem_filter.mpr ⟨mem_univ c2, hc2nU, hy0_2⟩⟩
        have hHb_y := ctx.P6_Hbonus_of_SL hne10.symm hc0L hy0S
        have hms_y := ctx.master_score hc1U hy0_1
        have hms_f := ctx.master_score hc1U hf0_in1; rw [if_pos hf0F] at hms_f
        exact ctx.P6_W8_no_2good hno hc1U hW1_8 hy0_1 hf0_in1 (fun h => hy0_nF (h ▸ hf0F)) (by omega) (by omega)
      have hS1_f2 : f2 ∈ ctx.S c1 := by
        have hS1_1 := (ctx.P6_F2_every_4blk_hits_P hP6 hF2eq).2 c1 hw1_4
        obtain ⟨y1, hy1m⟩ := card_pos.mp (by omega : 0 < (ctx.S c1 ∩ ctx.P).card)
        have hy1S := (mem_inter.mp hy1m).1; have hy1P := (mem_inter.mp hy1m).2
        have hy1n1 : y1 ∉ ctx.A c1 := fun h => (ctx.hAval c1 y1 h).1 hy1S
        by_cases hEq : y1 = f2; exact hEq ▸ hy1S
        exfalso
        have hy1_nF : y1 ∉ ctx.F := fun hf => by
          have hEq0 : y1 = f0 := mem_singleton.mp (hf0_eq ▸ mem_erase.mpr ⟨hEq, hf⟩)
          exact hy1n1 (hEq0 ▸ hf0_in1)
        have hy1_nBad : y1 ∉ Bad := fun hb => hy1n1 (hBad_sub1 hb)
        have hy1_2 : y1 ∈ ctx.A c2 := by by_contra hn2; exact hy1_nBad (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hy1P, hy1_nF⟩, hn2⟩)
        have hpart : (ctx.A c0 ∩ (ctx.A c2 \ ctx.F)) ∪ (ctx.A c1 ∩ (ctx.A c2 \ ctx.F)) = ctx.A c2 \ ctx.F :=
          eq_of_subset_of_card_le (union_subset inter_subset_right inter_subset_right)
            (by rw [card_union_of_disjoint hdisj_01_on2]; omega)
        have hy1_0 : y1 ∈ ctx.A c0 := by
          rcases mem_union.mp (hpart.symm ▸ mem_sdiff.mpr ⟨hy1_2, hy1_nF⟩) with h0 | h1
          · exact (mem_inter.mp h0).1
          · exact absurd (mem_inter.mp h1).1 hy1n1
        have hsav_y : 1 ≤ ctx.saved U y1 := card_pos.mpr ⟨c2, mem_filter.mpr ⟨mem_univ c2, hc2nU, hy1_2⟩⟩
        have hHb_y := ctx.P6_Hbonus_of_SL hne10 hc1L hy1S
        have hms_y := ctx.master_score hc0U hy1_0
        have hms_f := ctx.master_score hc0U hf0_in0; rw [if_pos hf0F] at hms_f
        exact ctx.P6_W8_no_2good hno hc0U hW0_8 hy1_0 hf0_in0 (fun h => hy1_nF (h ▸ hf0F)) (by omega) (by omega)
      -- Both S c0 and S c1 are 4-blocks (w=4 => a=1, b=0) containing f2 => d4 f2 >= 2, contradicting P_q_le3!
      have h4_of_w4 : ∀ c : Fin 7, ctx.w c = 4 → f2 ∈ ctx.S c →
          ∃ b ∈ ctx.L.filter (fun e => e.card = 4 ∧ f2 ∈ e), ∃ hL3 : b ∈ ctx.L3, ctx.c3 ⟨b, hL3⟩ = c := fun c hwc hfS => by
        have hb0 : ctx.b c = 0 := by have := ctx.hw_ab c; omega
        obtain ⟨B, hBF, hfB⟩ := mem_biUnion.mp (ctx.hS_def c ▸ hfS)
        have hBc := (mem_filter.mp hBF).2
        have hBL := (mem_filter.mp B.2).1; have hB3 := (mem_filter.mp B.2).2; have hB4 := ctx.hb4 B.1 hBL
        have hBne3 : B.1.card ≠ 3 := fun h3 => by
          have : 1 ≤ ctx.b c := by rw [ctx.hb_def c]; exact card_pos.mpr ⟨B, mem_filter.mpr ⟨mem_attach _ _, hBc, h3⟩⟩
          omega
        exact ⟨B.1, mem_filter.mpr ⟨hBL, by omega, hfB⟩, B.2, hBc⟩
      obtain ⟨b0, hb0m, hb0L3, hb0c⟩ := h4_of_w4 c0 hw0_4 hS0_f2
      obtain ⟨b1, hb1m, hb1L3, hb1c⟩ := h4_of_w4 c1 hw1_4 hS1_f2
      have hne_b : b0 ≠ b1 := fun h => hne10 (by rw [← hb1c, ← hb0c]; congr 1; exact Subtype.ext h.symm)
      have hsub : ({b0, b1} : Finset (Finset (Fin 13))) ⊆ ctx.L.filter fun e => e.card = 4 ∧ f2 ∈ e := fun b hb => by
        rcases mem_insert.mp hb with rfl | hb'; exact hb0m; rw [mem_singleton.mp hb']; exact hb1m
      have hd4_2 : 2 ≤ ctx.d4 f2 := (by rw [card_pair hne_b] : 2 ≤ ({b0, b1} : Finset (Finset (Fin 13))).card).trans (card_le_card hsub)
      have := ctx.P_q_le3 (ctx.hFsub hf2F); omega

-- ============================================================================
-- Main Dispatcher: peel_WL_eq8_K0_Pge6
-- ============================================================================
set_option maxHeartbeats 800000 in
lemma peel_WL_eq8_K0_Pge6 (ctx : CtxH2) {U : Finset (Fin 7)} (hUsub : U ⊆ ctx.Active)
    (hP6ge : 6 ≤ ctx.P.card) (hno : ∀ c ∈ U, ¬ ctx.CanLast U c)
    (hall8L : ∀ c ∈ U ∩ ctx.Light, 8 ≤ ctx.W c)
    {c0 : Fin 7} (hc0U : c0 ∈ U) (hc0L : c0 ∈ ctx.Light) (hW0_8 : ctx.W c0 = 8)
    (hK0 : ∀ c ∈ ctx.Light, c ∉ U → 7 ≤ ctx.W c) : False := by
  have hP6 : ctx.P.card = 6 := le_antisymm ctx.hP_le6 hP6ge
  have hsum51 : ∑ c : Fin 7, ctx.W c ≤ 51 := ctx.sumW_P5 (by omega)
  have hLH7 := ctx.light_add_heavy
  have hH_le4 := ctx.heavy_le4
  obtain ⟨hH_ge2, hH2_18, _, hH4_f⟩ := ctx.heavy_profile_6
  by_cases hH2 : ctx.Heavy.card = 2
  · have hL5 : ctx.Light.card = 5 := by omega
    have hH18 := hH2_18 hH2
    have huLH : ctx.Light ∪ ctx.Heavy = univ := by
      ext c; simp only [Light, Heavy, mem_union, mem_filter, mem_univ, true_and, iff_true]; exact ctx.hw_split c
    have hdLH : Disjoint ctx.Light ctx.Heavy := disjoint_left.mpr fun c h1 h2 => by
      have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    have hsum_all : ∑ c : Fin 7, ctx.W c = ∑ cL ∈ ctx.Light, ctx.W cL + ∑ cH ∈ ctx.Heavy, ctx.w cH + ∑ cH ∈ ctx.Heavy, (ctx.A cH).card := by
      have h1 : ∑ c : Fin 7, ctx.W c = ∑ cL ∈ ctx.Light, ctx.W cL + ∑ cH ∈ ctx.Heavy, ctx.W cH := by
        conv_lhs => rw [← huLH]; exact sum_union hdLH
      have h2 : ∑ cH ∈ ctx.Heavy, ctx.W cH = ∑ cH ∈ ctx.Heavy, ctx.w cH + ∑ cH ∈ ctx.Heavy, (ctx.A cH).card := by
        dsimp only [W]; exact sum_add_distrib
      omega
    have hsumL_ge36 : 36 ≤ ∑ cL ∈ ctx.Light, ctx.W cL := by
      have hsp := add_sum_erase ctx.Light ctx.W hc0L
      have hrest : 28 ≤ ∑ cL ∈ ctx.Light.erase c0, ctx.W cL := by
        calc 28 = ∑ _cL ∈ ctx.Light.erase c0, 7 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hc0L, hL5]
          _ ≤ _ := sum_le_sum fun c hc => by
                by_cases hU : c ∈ U
                · have := hall8L c (mem_inter.mpr ⟨hU, mem_of_mem_erase hc⟩); omega
                · exact hK0 c (mem_of_mem_erase hc) hU
      omega
    omega
  by_cases hH3 : ctx.Heavy.card = 3
  · exact ctx.P6_K0_Heavy3 hUsub hP6 hno hall8L hc0U hc0L hW0_8 hK0 hH3
  have hH4 : ctx.Heavy.card = 4 := by omega
  have hL3 : ctx.Light.card = 3 := by omega
  have hUL_le3 : (U ∩ ctx.Light).card ≤ 3 := (card_le_card inter_subset_right).trans (by omega)
  have hUL_pos : 1 ≤ (U ∩ ctx.Light).card := card_pos.mpr ⟨c0, mem_inter.mpr ⟨hc0U, hc0L⟩⟩
  by_cases hUL3 : (U ∩ ctx.Light).card = 3
  · exact ctx.P6_K0_H4_UL3 hUsub hP6 hno hall8L hc0U hc0L hW0_8 hH4 hL3 hUL3
  have hUL_le2 : (U ∩ ctx.Light).card ≤ 2 := by omega
  by_cases hw0_3 : ctx.w c0 = 3
  · exact ctx.P6_K0_H4_wc0_eq3 hUsub hP6 hno hall8L hc0U hc0L hW0_8 hK0 hH4 hL3 hUL_le2 hw0_3
  have hw0_4 : ctx.w c0 = 4 := by have := (mem_filter.mp hc0L).2; have := ctx.hw_ge3 c0; omega
  by_cases hHA0 : ∑ cH ∈ ctx.Heavy, (ctx.A cH).card = 0
  · exact ctx.P6_K0_H4_HA0 hUsub hP6 hno hall8L hc0U hc0L hW0_8 hK0 hH4 hL3 hUL_le2 hw0_4 hHA0
  have hHA_pos : 1 ≤ ∑ cH ∈ ctx.Heavy, (ctx.A cH).card := by omega
  obtain ⟨_, haH2_ge, _⟩ := hH4_f hH4
  by_cases haH3 : 3 ≤ ∑ cH ∈ ctx.Heavy, ctx.a cH
  · exact ctx.P6_K0_H4_HA_pos_aH34 hUsub hP6 hno hall8L hc0U hc0L hW0_8 hK0 hH4 hL3 hUL_le2 hw0_4 hHA_pos haH3
  have haH2 : ∑ cH ∈ ctx.Heavy, ctx.a cH = 2 := by omega
  by_cases hUL1 : (U ∩ ctx.Light).card = 1
  · exact ctx.P6_K0_H4_HA_pos_aH2_UL1 hUsub hP6 hno hc0U hc0L hW0_8 hK0 hH4 hL3 hUL1 hw0_4 hHA_pos haH2
  · exact ctx.P6_K0_H4_HA_pos_aH2_UL2 hUsub hP6 hno hall8L hc0U hc0L hW0_8 hK0 hH4 hL3 (by omega) hw0_4 hHA_pos haH2

end CtxH2
end E19L1H1H2_H2
end

open Finset E19H43Core E19L1H1Core E19L1H1H2 E19L1H1H2_H2 in
set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H4 := by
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
  obtain ⟨hP6, hall8L, ⟨c0, hc0UL, hW0_8⟩, hK0⟩ := hbranch
  exact ctx.peel_WL_eq8_K0_Pge6 hUsub hP6 hno' hall8L
    (mem_inter.mp hc0UL).1 (mem_inter.mp hc0UL).2 hW0_8 hK0
