import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1

/-!
# Proof of `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H4.R1.H3.R1.H3.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1`

Closes `U ⊆ Heavy` and `WL >= 9` peeling branches for `n = 13, n_4 = 5, n_3 = 6`.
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
-- Section 5: Geometric Helpers for Heavy=4 and Low=Light (n3 = 6)
-- ============================================================================

-- Generalized pair lemma for Heavy.card = 4 (where every c ∈ Heavy has a c + b c = 2):
-- (1) If Hbonus v c1 = 0 ∧ Hbonus v c2 = 0, then w c1 + w c2 - 4 <= d2 v.
-- (2) If cL ∈ Light has w cL = 3, v ∈ S cL, and Hbonus v c1 = 1 ∧ Hbonus v c2 = 1,
--     then w c1 + w c2 - 6 <= d2 v.
lemma Hbonus_heavy4_pair_lb (ctx : CtxH2) {c1 c2 : Fin 7} (hne : c1 ≠ c2)
    (hab1 : ctx.a c1 + ctx.b c1 = 2) (hab2 : ctx.a c2 + ctx.b c2 = 2)
    {v : Fin 13} (hv1 : v ∈ ctx.A c1) (hv2 : v ∈ ctx.A c2) :
    (ctx.Hbonus v c1 = 0 → ctx.Hbonus v c2 = 0 → ctx.w c1 + ctx.w c2 ≤ ctx.d2 v + 4) ∧
    (∀ cL ∈ ctx.Light, ctx.w cL = 3 → v ∈ ctx.S cL →
      ctx.Hbonus v c1 = 1 → ctx.Hbonus v c2 = 1 → ctx.w c1 + ctx.w c2 ≤ ctx.d2 v + 6) := by
  have hmul := card_inter_S_le_mul ctx.L ctx.hlin ctx.c3 hne
  dsimp only at hmul
  rw [← ctx.hS_def c1, ← ctx.hS_def c2, ctx.hcnt_ab c1, ctx.hcnt_ab c2, hab1, hab2] at hmul
  have hunion_ge : ctx.w c1 + ctx.w c2 ≤ (ctx.S c1 ∪ ctx.S c2).card + 4 := by
    have := card_union_add_card_inter (ctx.S c1) (ctx.S c2)
    rw [← ctx.hw_def c1, ← ctx.hw_def c2] at this; omega
  let N2v : Finset (Fin 13) := (ctx.L.filter fun e => e.card = 2 ∧ v ∈ e).biUnion fun e => e.erase v
  have hN2_card : N2v.card ≤ ctx.d2 v := by
    calc N2v.card ≤ ∑ e ∈ ctx.L.filter (fun e => e.card = 2 ∧ v ∈ e), (e.erase v).card := card_biUnion_le
      _ = ∑ _e ∈ ctx.L.filter (fun e => e.card = 2 ∧ v ∈ e), 1 := sum_congr rfl fun e he => by
          rw [card_erase_of_mem (mem_filter.mp he).2.2, (mem_filter.mp he).2.1]
      _ = ctx.d2 v := by simp [d2]
  constructor
  · intro h01 h02
    have hsubS : ∀ c, v ∈ ctx.A c → ctx.Hbonus v c = 0 → ctx.S c ⊆ N2v := fun c hvA h0 x hx => by
      have hne_vx : v ≠ x := fun h => (ctx.hAval c v hvA).1 (h ▸ hx)
      obtain ⟨e, heL, hve, hxe⟩ := ctx.hcov v x hne_vx
      have he2 : e.card = 2 := by
        by_contra hne2
        have h3 : 3 ≤ e.card := by have := ctx.hsize e heL; omega
        have hpos : 1 ≤ ctx.Hbonus v c :=
          card_pos.mpr ⟨e, mem_filter.mpr ⟨heL, h3, hve, ⟨x, mem_inter.mpr ⟨hxe, hx⟩⟩⟩⟩
        omega
      exact mem_biUnion.mpr ⟨e, mem_filter.mpr ⟨heL, he2, hve⟩, mem_erase.mpr ⟨hne_vx.symm, hxe⟩⟩
    have hu_sub : ctx.S c1 ∪ ctx.S c2 ⊆ N2v := union_subset (hsubS c1 hv1 h01) (hsubS c2 hv2 h02)
    have := (card_le_card hu_sub).trans hN2_card; omega
  · intro cL hcL hwL3 hvSL h11 h12
    have hwL4 : ctx.w cL ≤ 4 := (mem_filter.mp hcL).2
    obtain ⟨BL, hBLeq⟩ := card_eq_one.mp (ctx.hlight_sing cL hwL4)
    have hSL_eq : ctx.S cL = BL.1 := by rw [ctx.hS_def cL, hBLeq, singleton_biUnion]
    have hvBL : v ∈ BL.1 := hSL_eq ▸ hvSL
    have hBL3 : BL.1.card = 3 := by rw [ctx.hw_def cL, hSL_eq] at hwL3; exact hwL3
    have hsubS : ∀ c, v ∈ ctx.A c → ctx.Hbonus v c = 1 → ctx.S c ⊆ N2v ∪ BL.1.erase v := fun c hvA h1 x hx => by
      have hne_vx : v ≠ x := fun h => (ctx.hAval c v hvA).1 (h ▸ hx)
      obtain ⟨e, heL, hve, hxe⟩ := ctx.hcov v x hne_vx
      by_cases he2 : e.card = 2
      · exact mem_union_left _ (mem_biUnion.mpr ⟨e, mem_filter.mpr ⟨heL, he2, hve⟩, mem_erase.mpr ⟨hne_vx.symm, hxe⟩⟩)
      · have h3 : 3 ≤ e.card := by have := ctx.hsize e heL; omega
        have hne_cLc : cL ≠ c := fun h => (ctx.hAval c v hvA).1 (h ▸ hvSL)
        have hBL_in : BL.1 ∈ ctx.L.filter fun b => 3 ≤ b.card ∧ v ∈ b ∧ (b ∩ ctx.S c).Nonempty :=
          mem_filter.mpr ⟨(mem_filter.mp BL.2).1, (mem_filter.mp BL.2).2, hvBL, hSL_eq ▸ ctx.hinter_all cL c hne_cLc⟩
        have he_in : e ∈ ctx.L.filter fun b => 3 ≤ b.card ∧ v ∈ b ∧ (b ∩ ctx.S c).Nonempty :=
          mem_filter.mpr ⟨heL, h3, hve, ⟨x, mem_inter.mpr ⟨hxe, hx⟩⟩⟩
        have hsing : (ctx.L.filter fun b => 3 ≤ b.card ∧ v ∈ b ∧ (b ∩ ctx.S c).Nonempty) = {BL.1} :=
          (eq_of_subset_of_card_le (singleton_subset_iff.mpr hBL_in) (by rw [card_singleton]; exact h1.le)).symm
        have he_eq : e = BL.1 := mem_singleton.mp (hsing ▸ he_in)
        exact mem_union_right _ (mem_erase.mpr ⟨hne_vx.symm, he_eq ▸ hxe⟩)
    have hu_sub : ctx.S c1 ∪ ctx.S c2 ⊆ N2v ∪ BL.1.erase v := union_subset (hsubS c1 hv1 h11) (hsubS c2 hv2 h12)
    have hcard := (card_le_card hu_sub).trans (card_union_le N2v (BL.1.erase v))
    rw [card_erase_of_mem hvBL, hBL3] at hcard; omega

-- Single-block B1_P2 kill for a w = 6 color cH (two 3-blocks):
-- Any T ⊆ P2 ∩ S cH with Hbonus v c1 = 0 (c1 ≠ cH) lies inside the ONE block of cH disjoint from S c1!
lemma B1_P2_kill (ctx : CtxH2) {cH c1 : Fin 7} (hne : cH ≠ c1) (hwH6 : ctx.w cH = 6)
    {T : Finset (Fin 13)} (hTP : T ⊆ ctx.P)
    (hTP2 : ∀ v ∈ T, 2 ≤ 2 * ctx.d4 v + ctx.d3 v)
    (hTSH : T ⊆ ctx.S cH) (hTHb0 : ∀ v ∈ T, ctx.Hbonus v c1 = 0)
    (hT2 : 2 ≤ T.card) : ctx.F.card = ctx.P.card ∨ T.card + 1 ≤ ctx.F.card := by
  have hab : ctx.a cH = 0 ∧ ctx.b cH = 2 := by have := ctx.hw_ab cH; omega
  have hcnt2 : (ctx.L3.attach.filter fun A => ctx.c3 A = cH).card = 2 := by rw [ctx.hcnt_ab cH]; omega
  obtain ⟨B1, hB1, B2, hB2, hneB⟩ := one_lt_card.mp (by omega : 1 < (ctx.L3.attach.filter fun A => ctx.c3 A = cH).card)
  have hpair : (ctx.L3.attach.filter fun A => ctx.c3 A = cH) = {B1, B2} :=
    (eq_of_subset_of_card_le (insert_subset hB1 (singleton_subset_iff.mpr hB2))
      (by rw [card_pair hneB, hcnt2])).symm
  -- By hinter_all cH c1, S cH ∩ S c1 is nonempty, so at least one of B1, B2 hits S c1!
  obtain ⟨y, hy⟩ := ctx.hinter_all cH c1 hne
  have hySH := (mem_inter.mp hy).1; have hyS1 := (mem_inter.mp hy).2
  rw [ctx.hS_def cH, hpair, biUnion_insert, singleton_biUnion] at hySH
  have hS_eq : ctx.S cH = B1.1 ∪ B2.1 := by rw [ctx.hS_def cH, hpair, biUnion_insert, singleton_biUnion]
  have hnot_hit : ∀ A : ↑ctx.L3, (A.1 ∩ ctx.S c1).Nonempty → ∀ v ∈ T, v ∉ A.1 := fun A hhit v hvT hvA => by
    have hpos : 1 ≤ ctx.Hbonus v c1 :=
      card_pos.mpr ⟨A.1, mem_filter.mpr ⟨(mem_filter.mp A.2).1, (mem_filter.mp A.2).2, hvA, hhit⟩⟩
    have := hTHb0 v hvT; omega
  let P2 := ctx.P.filter fun v => 2 ≤ 2 * ctx.d4 v + ctx.d3 v
  have hT_sub_blk : ∃ B ∈ ctx.L3, T ⊆ B ∩ P2 := by
    rcases mem_union.mp hySH with hy1 | hy2
    · refine ⟨B2.1, B2.2, fun v hvT => mem_inter.mpr ⟨?_, mem_filter.mpr ⟨hTP hvT, hTP2 v hvT⟩⟩⟩
      rcases mem_union.mp (hS_eq ▸ hTSH hvT) with hv1 | hv2
      · exact absurd hv1 (hnot_hit B1 ⟨y, mem_inter.mpr ⟨hy1, hyS1⟩⟩ v hvT)
      · exact hv2
    · refine ⟨B1.1, B1.2, fun v hvT => mem_inter.mpr ⟨?_, mem_filter.mpr ⟨hTP hvT, hTP2 v hvT⟩⟩⟩
      rcases mem_union.mp (hS_eq ▸ hTSH hvT) with hv1 | hv2
      · exact hv1
      · exact absurd hv2 (hnot_hit B2 ⟨y, mem_inter.mpr ⟨hy2, hyS1⟩⟩ v hvT)
  obtain ⟨B, hBL3, hTsub⟩ := hT_sub_blk
  have hle := card_le_card hTsub
  rcases ctx.hF_blk3 B hBL3 (by change 2 ≤ (B ∩ P2).card; omega) with heq | hge
  · exact Or.inl heq
  · change (B ∩ P2).card + 1 ≤ ctx.F.card at hge; exact Or.inr (by omega)

-- Master 4-vertex SA >= 5 killer (n3 = 6, 4 <= P.card <= 6):
-- No 4 vertices in P can all have d4 v + d3 v + need v >= 5!
lemma no_four_SA_ge5 (ctx : CtxH2) (hP4 : 4 ≤ ctx.P.card)
    {T : Finset (Fin 13)} (hTP : T ⊆ ctx.P) (hT4 : 4 ≤ T.card)
    (hSA5 : ∀ v ∈ T, 5 ≤ ctx.d4 v + ctx.d3 v + ctx.need v) : False := by
  have hP6 := ctx.hP_le6
  have hW0_2 := ctx.two_W0P_add_P_le9
  have hsw := ctx.sumW_eq_need
  have hT_char : ∀ v ∈ T, 3 ≤ ctx.need v ∧ (ctx.d4 v = 1 → ctx.need v = 4) ∧ (v ∈ ctx.F → ctx.d4 v = 0 ∧ 4 ≤ ctx.need v) :=
    fun v hvT => by
      have hvP := hTP hvT
      have h12 := ctx.deg12 v; have hq := ctx.P_q_le3 hvP; have h5 := hSA5 v hvT
      have hnd := ctx.hneed_def v; rw [if_pos hvP] at hnd
      change ctx.need v = if v ∈ ctx.F then ctx.d2 v - 6 else ctx.d2 v - 5 at hnd
      refine ⟨by split_ifs at hnd <;> omega, fun hd4 => by split_ifs at hnd <;> omega,
        fun hvF => by rw [if_pos hvF] at hnd; exact ⟨by omega, by omega⟩⟩
  let T0 := T.filter fun v => ctx.d4 v = 0
  let T1 := T.filter fun v => ctx.d4 v = 1
  have hT_sp : T0.card + T1.card = T.card := by
    have hu : T0 ∪ T1 = T := by
      ext v; simp only [T0, T1, mem_union, mem_filter]; constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hv; have := ctx.P_q_le3 (hTP hv); by_cases h0 : ctx.d4 v = 0; exact Or.inl ⟨hv, h0⟩; exact Or.inr ⟨hv, by omega⟩
    have hd : Disjoint T0 T1 := disjoint_left.mpr fun v h1 h2 => by
      have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    rw [← card_union_of_disjoint hd, hu]
  have hT0_le : T0.card ≤ (ctx.P.filter fun v => ctx.d4 v = 0).card :=
    card_le_card fun v hv => mem_filter.mpr ⟨hTP (mem_filter.mp hv).1, (mem_filter.mp hv).2⟩
  have hsum_T_le_P : ∑ v ∈ T, ctx.need v ≤ ∑ v ∈ ctx.P, ctx.need v := sum_le_sum_of_subset hTP
  have hsum_T_sp : ∑ v ∈ T, ctx.need v = ∑ v ∈ T0, ctx.need v + ∑ v ∈ T1, ctx.need v := by
    have hu : T0 ∪ T1 = T := by
      ext v; simp only [T0, T1, mem_union, mem_filter]; constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hv; have := ctx.P_q_le3 (hTP hv); by_cases h0 : ctx.d4 v = 0; exact Or.inl ⟨hv, h0⟩; exact Or.inr ⟨hv, by omega⟩
    have hd : Disjoint T0 T1 := disjoint_left.mpr fun v h1 h2 => by
      have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    conv_lhs => rw [← hu]
    exact sum_union hd
  have hT1_ge : 4 * T1.card ≤ ∑ v ∈ T1, ctx.need v := by
    calc 4 * T1.card = ∑ _v ∈ T1, 4 := by simp [mul_comm]
      _ ≤ _ := sum_le_sum fun v hv => by have := (hT_char v (mem_filter.mp hv).1).2.1 (mem_filter.mp hv).2; omega
  by_cases hP4eq : ctx.P.card = 4
  · -- P = 4 => T = P, |T0| <= 2, F ⊆ T0 (|F| >= 2) => T0 = F, every v ∈ T0 has need >= 4 => sum_P need >= 16 => sumW >= 54 > 52!
    have hsum52 := ctx.sumW_P4 hP4eq
    have hF2 := ctx.hF_ge2 hP4
    have hTeqP : T = ctx.P := eq_of_subset_of_card_le hTP (by omega)
    have hFsubT0 : ctx.F ⊆ T0 := fun f hf =>
      mem_filter.mpr ⟨hTeqP.symm ▸ ctx.hFsub hf, ((hT_char f (hTeqP.symm ▸ ctx.hFsub hf)).2.2 hf).1⟩
    have hT0eqF : T0 = ctx.F := (eq_of_subset_of_card_le hFsubT0 (by omega)).symm
    have hT0_ge : 4 * T0.card ≤ ∑ v ∈ T0, ctx.need v := by
      calc 4 * T0.card = ∑ _v ∈ T0, 4 := by simp [mul_comm]
        _ ≤ _ := sum_le_sum fun v hv => ((hT_char v (mem_filter.mp hv).1).2.2 (hT0eqF ▸ hv)).2
    omega
  · -- 5 <= P.card <= 6 => sumW <= 51 (sum_P need <= 13), while sum_T need >= 3*|T0| + 4*|T1| >= 14!
    have hsum51 := ctx.sumW_P5 (by omega)
    have hT0_ge : 3 * T0.card ≤ ∑ v ∈ T0, ctx.need v := by
      calc 3 * T0.card = ∑ _v ∈ T0, 3 := by simp [mul_comm]
        _ ≤ _ := sum_le_sum fun v hv => (hT_char v (mem_filter.mp hv).1).1
    omega

-- ============================================================================
-- Section 6: peel_WL_ge9 (n3 = 6, 4 <= P.card <= 6, all c ∈ U ∩ Light have 9 <= W c)
-- ============================================================================
set_option maxHeartbeats 1200000 in
lemma peel_WL_ge9 (ctx : CtxH2) {U : Finset (Fin 7)} (hUsub : U ⊆ ctx.Active)
    (hP4 : 4 ≤ ctx.P.card) (hno : ∀ c ∈ U, ¬ ctx.CanLast U c)
    (hULne : (U ∩ ctx.Light).Nonempty)
    (hUL9 : ∀ c ∈ U ∩ ctx.Light, 9 ≤ ctx.W c) : False := by
  obtain ⟨c0, hc0UL⟩ := hULne
  obtain ⟨hc0U, hc0L⟩ := mem_inter.mp hc0UL
  have hw0_4 : ctx.w c0 ≤ 4 := (mem_filter.mp hc0L).2
  have hW0_9 : 9 ≤ ctx.W c0 := hUL9 c0 hc0UL
  have hA0_5 : 5 ≤ (ctx.A c0).card := by dsimp only [W] at hW0_9; omega
  have hA0_leP : (ctx.A c0).card ≤ ctx.P.card := card_le_card (ctx.hAsub c0)
  have hP5 : 5 ≤ ctx.P.card := by omega
  have hP6 := ctx.hP_le6
  have hW0_le10 : ctx.W c0 ≤ 10 := by dsimp only [W]; omega
  have hsum51 := ctx.sumW_P5 hP5
  have hF2 := ctx.hF_ge2 hP4
  -- A c0 ∩ F is nonempty (since |A c0| >= 5, |F| >= 2, P <= 6)!
  have hAF_ne : (ctx.A c0 ∩ ctx.F).Nonempty := by
    have hu := card_union_add_card_inter (ctx.A c0) ctx.F
    have hle6 : (ctx.A c0 ∪ ctx.F).card ≤ 6 := (card_le_card (union_subset (ctx.hAsub c0) ctx.hFsub)).trans hP6
    exact card_pos.mp (by omega)
  obtain ⟨f0, hf0⟩ := hAF_ne
  have hf0A := (mem_inter.mp hf0).1; have hf0F := (mem_inter.mp hf0).2
  -- Low := {cL ∈ Light : cL ∉ U ∧ W cL <= 7}. Every cL ∈ Low gives +1 to Hbonus + saved on A c0!
  let Low := ctx.Light.filter fun cL => cL ∉ U ∧ ctx.W cL ≤ 7
  have hdb : ∀ v ∈ ctx.A c0, Low.card ≤ ctx.Hbonus v c0 + ctx.saved U v := fun v hvA => by
    have hsub : Low ⊆ univ.filter fun c' : Fin 7 => c' ∉ U ∧ ctx.w c' ≤ 4 ∧
        (ctx.W c' + 2 ≤ ctx.W c0 ∨ (6 ≤ ctx.w c0 ∧ ctx.W c' + 1 ≤ ctx.W c0)) := fun cL hcL =>
      mem_filter.mpr ⟨mem_univ cL, (mem_filter.mp hcL).2.1, (mem_filter.mp (mem_filter.mp hcL).1).2, Or.inl (by have := (mem_filter.mp hcL).2.2; omega)⟩
    exact (card_le_card hsub).trans (ctx.double_bonus_of_light_out hc0U hvA)
  -- Since f0 ∈ A c0 ∩ F, Hall holds if Low.card + 7 >= W c0! Hence Low.card + 8 <= W c0 <= 10!
  have hLow_le : Low.card + 8 ≤ ctx.W c0 := by
    by_contra hlt
    have hall_ge : ∀ v ∈ ctx.A c0, (ctx.A c0).card - 1 ≤ ctx.score U c0 v := fun v hvA => by
      have hms := ctx.master_score hc0U hvA; have hd := hdb v hvA; dsimp only [W] at hlt; omega
    have hf0_ge : (ctx.A c0).card ≤ ctx.score U c0 f0 := by
      have hms := ctx.master_score hc0U hf0A; rw [if_pos hf0F] at hms
      have hd := hdb f0 hf0A; dsimp only [W] at hlt; omega
    exact hno c0 hc0U (Or.inl fun b => by
      by_cases hbr : (ctx.A c0).card ≤ b
      · exact (card_le_card (filter_subset _ _)).trans hbr
      · by_cases hbe : b = (ctx.A c0).card - 1
        · have hsub : (ctx.A c0).filter (fun v => ctx.score U c0 v ≤ b) ⊆ (ctx.A c0).erase f0 := fun v hv =>
            mem_erase.mpr ⟨fun h => by subst h; have := (mem_filter.mp hv).2; omega, (mem_filter.mp hv).1⟩
          have hc := card_le_card hsub; rw [card_erase_of_mem hf0A] at hc; omega
        · have h0 : ((ctx.A c0).filter fun v => ctx.score U c0 v ≤ b).card = 0 := by
            rw [card_eq_zero, eq_empty_iff_forall_notMem]
            intro v hv; have := hall_ge v (mem_filter.mp hv).1; have := (mem_filter.mp hv).2; omega
          omega)
  -- Every cL ∈ Light \ Low has 8 <= W cL; every cL ∈ Low has |A c0| <= W cL!
  have hnotLow_ge8 : ∀ cL ∈ ctx.Light, cL ∉ Low → 8 ≤ ctx.W cL := fun cL hcL hnL => by
    by_cases hcLU : cL ∈ U
    · have := hUL9 cL (mem_inter.mpr ⟨hcLU, hcL⟩); omega
    · by_contra hlt; exact hnL (mem_filter.mpr ⟨hcL, hcLU, by omega⟩)
  have hLow_ge_A0 : ∀ cL ∈ Low, (ctx.A c0).card ≤ ctx.W cL := fun cL hcL => by
    have hcLm := (mem_filter.mp hcL).1; have hwL4 := (mem_filter.mp hcLm).2
    have hW7 := (mem_filter.mp hcL).2.2
    have hsub : ctx.A c0 ⊆ ctx.S cL ∪ ctx.A cL := fun v hvA => by
      by_cases hvS : v ∈ ctx.S cL
      · exact mem_union_left _ hvS
      · by_cases hvAL : v ∈ ctx.A cL
        · exact mem_union_right _ hvAL
        · exfalso
          have hav := ctx.avail_light_ge2 (ctx.hAsub c0 hvA) hwL4 hvS
          have hm := ctx.move1 hvA hvS hvAL (by omega); omega
    have hle := (card_le_card hsub).trans (card_union_le (ctx.S cL) (ctx.A cL))
    rw [← ctx.hw_def cL] at hle; exact hle
  have hLH7 := ctx.light_add_heavy
  have hH_le4 := ctx.heavy_le4
  obtain ⟨hH_ge2, hH2_18, hH3_f, hH4_f⟩ := ctx.heavy_profile_6
  have huLH : ctx.Light ∪ ctx.Heavy = univ := by
    ext c; simp only [Light, Heavy, mem_union, mem_filter, mem_univ, true_and, iff_true]; exact ctx.hw_split c
  have hdLH : Disjoint ctx.Light ctx.Heavy := disjoint_left.mpr fun c h1 h2 => by
    have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hsum_all : ∑ c : Fin 7, ctx.W c = ∑ c ∈ ctx.Light, ctx.W c + (∑ c ∈ ctx.Heavy, ctx.w c) + ∑ c ∈ ctx.Heavy, (ctx.A c).card := by
    conv_lhs => rw [← huLH]
    rw [sum_union hdLH]
    have hHsp : ∑ c ∈ ctx.Heavy, ctx.W c = ∑ c ∈ ctx.Heavy, ctx.w c + ∑ c ∈ ctx.Heavy, (ctx.A c).card := by
      dsimp only [W]; exact sum_add_distrib
    omega
  -- First kill the tight case Low.card + 8 = W c0 (i.e. (W0=9, Low=1) or (W0=10, Low=2))!
  have hLow_le9 : Low.card + 9 ≤ ctx.W c0 := by
    by_contra hlt
    have hLow_eq : Low.card + 8 = ctx.W c0 := by omega
    have hLow_pos : 1 ≤ Low.card := by omega
    have hsum_L_ge22 : 22 ≤ ∑ cL ∈ ctx.Light, ctx.W cL + 8 * (3 - ctx.Light.card) ∧
        (ctx.Light.card = 5 → 38 ≤ ∑ cL ∈ ctx.Light, ctx.W cL) ∧
        (ctx.Light.card = 4 → 30 ≤ ∑ cL ∈ ctx.Light, ctx.W cL) ∧
        (ctx.Light.card = 3 → 22 ≤ ∑ cL ∈ ctx.Light, ctx.W cL) := by
      have hc0_notLow : c0 ∉ Low := fun h => (mem_filter.mp h).2.1 hc0U
      have hLow_sub_er : Low ⊆ ctx.Light.erase c0 := fun cL hcL =>
        mem_erase.mpr ⟨fun h => hc0_notLow (h ▸ hcL), (mem_filter.mp hcL).1⟩
      have hsp1 : ∑ cL ∈ ctx.Light, ctx.W cL = ctx.W c0 + ∑ cL ∈ ctx.Light.erase c0, ctx.W cL :=
        (add_sum_erase ctx.Light ctx.W hc0L).symm
      have hsp2 : ∑ cL ∈ ctx.Light.erase c0, ctx.W cL =
          ∑ cL ∈ Low, ctx.W cL + ∑ cL ∈ (ctx.Light.erase c0) \ Low, ctx.W cL := by
        conv_lhs => rw [← union_sdiff_of_subset hLow_sub_er]
        exact sum_union disjoint_sdiff_self_right
      have hLow_lb : Low.card * (ctx.A c0).card ≤ ∑ cL ∈ Low, ctx.W cL := by
        calc Low.card * (ctx.A c0).card = ∑ _cL ∈ Low, (ctx.A c0).card := by simp
          _ ≤ _ := sum_le_sum hLow_ge_A0
      have hRem_lb : ((ctx.Light.erase c0) \ Low).card * 8 ≤ ∑ cL ∈ (ctx.Light.erase c0) \ Low, ctx.W cL := by
        calc _ = ∑ _cL ∈ (ctx.Light.erase c0) \ Low, 8 := by simp
          _ ≤ _ := sum_le_sum fun cL hcL =>
              hnotLow_ge8 cL (mem_of_mem_erase (mem_sdiff.mp hcL).1) (mem_sdiff.mp hcL).2
      have hcard_rem : ((ctx.Light.erase c0) \ Low).card = ctx.Light.card - 1 - Low.card := by
        rw [card_sdiff_of_subset hLow_sub_er, card_erase_of_mem hc0L]
      have hLow_le_L1 : Low.card ≤ ctx.Light.card - 1 := by
        have := card_le_card hLow_sub_er; rw [card_erase_of_mem hc0L] at this; exact this
      have hA0_lb : ctx.W c0 - 4 ≤ (ctx.A c0).card := by dsimp only [W]; omega
      have hLow_prod : (if Low.card = 1 then 5 else 12) ≤ Low.card * (ctx.A c0).card := by
        split_ifs with h1
        · rw [h1, one_mul]; omega
        · have h2 : Low.card = 2 := by omega
          have hA6 : (ctx.A c0).card = 6 := by dsimp only [W] at hLow_eq; omega
          rw [h2, hA6]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> (split_ifs at hLow_prod <;> omega)
    have hH4 : ctx.Heavy.card = 4 := by
      by_cases hH2 : ctx.Heavy.card = 2
      · have := hH2_18 hH2; have := hsum_L_ge22.2.1 (by omega); omega
      · by_cases hH3 : ctx.Heavy.card = 3
        · obtain ⟨_, _⟩ := hH3_f hH3; have := hsum_L_ge22.2.2.1 (by omega); omega
        · omega
    have hL3 : ctx.Light.card = 3 := by omega
    have hsumL22 := hsum_L_ge22.2.2.2 hL3
    obtain ⟨hHsum, haH2, hHchar⟩ := hH4_f hH4
    have hcost5 : ∑ cH ∈ ctx.Heavy, (ctx.a cH + (ctx.A cH).card) ≤ 5 := by
      rw [sum_add_distrib]; omega
    have hHA_le3 : ∑ cH ∈ ctx.Heavy, (ctx.A cH).card ≤ 3 := by omega
    let S7 := ctx.Heavy.filter fun cH => ctx.W cH ≤ 7
    have hS7_ge2 : 2 ≤ S7.card ∧ ∑ cH ∈ S7, (ctx.A cH).card < 2 * (S7.card - 1) := by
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
      have hS7_A_le3 : ∑ cH ∈ S7, (ctx.A cH).card ≤ 3 :=
        (sum_le_sum_of_subset (filter_subset _ _)).trans hHA_le3
      exact ⟨by omega, by omega⟩
    -- Every v ∈ A c0 with d4=1 ∧ d3=0 (d2=9) uses >= S7.card - 1 slots of sum_{S7} |A|!
    have hd10_le1 : ((ctx.A c0).filter fun v => ctx.d4 v = 1 ∧ ctx.d3 v = 0).card ≤ 1 := by
      by_contra h2
      obtain ⟨v1, hv1, v2, hv2, hne12⟩ := one_lt_card.mp (by omega : 1 < ((ctx.A c0).filter fun v => ctx.d4 v = 1 ∧ ctx.d3 v = 0).card)
      have hslot : ∀ v ∈ (ctx.A c0).filter (fun v => ctx.d4 v = 1 ∧ ctx.d3 v = 0),
          S7.card - 1 ≤ (S7.filter fun cH => v ∈ ctx.A cH).card := fun v hv => by
        have hvA := (mem_filter.mp hv).1; have hd4 := (mem_filter.mp hv).2.1; have hd3 := (mem_filter.mp hv).2.2
        have hd2 : ctx.d2 v = 9 := by have := ctx.deg12 v; omega
        have hcov : S7 ⊆ (S7.filter fun cH => v ∈ ctx.S cH) ∪ (S7.filter fun cH => v ∈ ctx.A cH) := fun cH hcH => by
          by_cases hS : v ∈ ctx.S cH; exact mem_union_left _ (mem_filter.mpr ⟨hcH, hS⟩)
          by_cases hA : v ∈ ctx.A cH; exact mem_union_right _ (mem_filter.mpr ⟨hcH, hA⟩)
          exfalso
          have hcHH := (mem_filter.mp hcH).1; have hW7 := (mem_filter.mp hcH).2
          have hw7 : ctx.w cH ≤ 7 := by dsimp only [W] at hW7; omega
          have hav := ctx.avail_ge_H hS
          have hm := ctx.move1 hvA hS hA (by omega); omega
        have hSle1 : (S7.filter fun cH => v ∈ ctx.S cH).card ≤ 1 := by
          have hsub : S7.filter (fun cH => v ∈ ctx.S cH) ⊆ univ.filter fun c : Fin 7 => v ∈ ctx.S c :=
            fun c hc => mem_filter.mpr ⟨mem_univ c, (mem_filter.mp hc).2⟩
          have hS := ctx.card_S_mem_eq_dL3 v; have := card_le_card hsub; omega
        have hle := (card_le_card hcov).trans (card_union_le _ _)
        omega
      have hpair : (S7.filter fun cH => v1 ∈ ctx.A cH).card + (S7.filter fun cH => v2 ∈ ctx.A cH).card ≤
          ∑ cH ∈ S7, (ctx.A cH).card := by
        have h1 : (S7.filter fun cH => v1 ∈ ctx.A cH).card = ∑ cH ∈ S7, if v1 ∈ ctx.A cH then 1 else 0 := by
          rw [sum_boole, Nat.cast_id]
        have h2 : (S7.filter fun cH => v2 ∈ ctx.A cH).card = ∑ cH ∈ S7, if v2 ∈ ctx.A cH then 1 else 0 := by
          rw [sum_boole, Nat.cast_id]
        rw [h1, h2, ← sum_add_distrib]
        exact sum_le_sum fun cH _ => by
          by_cases m1 : v1 ∈ ctx.A cH <;> by_cases m2 : v2 ∈ ctx.A cH
          · rw [if_pos m1, if_pos m2]
            have hsub : ({v1, v2} : Finset (Fin 13)) ⊆ ctx.A cH := insert_subset m1 (singleton_subset_iff.mpr m2)
            have := card_le_card hsub; rw [card_pair hne12] at this; exact this
          · rw [if_pos m1, if_neg m2]; exact card_pos.mpr ⟨v1, m1⟩
          · rw [if_neg m1, if_pos m2]; exact card_pos.mpr ⟨v2, m2⟩
          · rw [if_neg m1, if_neg m2]; exact Nat.zero_le _
      have := hslot v1 hv1; have := hslot v2 hv2; omega
    -- Split Low.card = 2 vs Low.card = 1!
    by_cases hLow2 : Low.card = 2
    · -- Low = {cLow1, cLow2}, W c0 = 10, A c0 = P, P = 6, |W0 ∩ P| <= 1 => |W1 ∩ P| >= 5!
      have hW0_10 : ctx.W c0 = 10 := by omega
      have hA0_6 : (ctx.A c0).card = 6 := by dsimp only [W] at hW0_10; omega
      have hP6eq : ctx.P.card = 6 := by omega
      have hA0_eqP : ctx.A c0 = ctx.P := eq_of_subset_of_card_le (ctx.hAsub c0) (by omega)
      obtain ⟨cL1, hcL1, cL2, hcL2, hne12⟩ := one_lt_card.mp (by omega : 1 < Low.card)
      have hcL1L := (mem_filter.mp hcL1).1; have hcL2L := (mem_filter.mp hcL2).1
      have hne10 : cL1 ≠ c0 := fun h => (mem_filter.mp hcL1).2.1 (h ▸ hc0U)
      have hne20 : cL2 ≠ c0 := fun h => (mem_filter.mp hcL2).2.1 (h ▸ hc0U)
      -- No v ∈ A c0 can have d4=1 ∧ d3=1!
      have hno11 : ∀ v ∈ ctx.A c0, ctx.d4 v = 1 → ctx.d3 v = 0 := fun v hvA hvd4 => by
        by_contra hne0
        have hd3_1 : ctx.d3 v = 1 := by have := ctx.P_q_le3 (ctx.hAsub c0 hvA); omega
        have hd2_7 : ctx.d2 v = 7 := by have := ctx.deg12 v; omega
        have hnd_le2 : ctx.need v ≤ 2 := by
          have hnd := ctx.hneed_def v; rw [if_pos (ctx.hAsub c0 hvA)] at hnd
          by_cases hF : v ∈ ctx.F
          · rw [if_pos hF] at hnd; change ctx.need v = ctx.d2 v - 6 at hnd; omega
          · rw [if_neg hF] at hnd; change ctx.need v = ctx.d2 v - 5 at hnd; omega
        have hcovL : ∀ cL ∈ Low, v ∈ ctx.S cL ∨ v ∈ ctx.A cL := fun cL hcL => by
          by_cases hS : v ∈ ctx.S cL; exact Or.inl hS
          by_cases hA : v ∈ ctx.A cL; exact Or.inr hA
          exfalso; have hav := ctx.avail_light_ge2 (ctx.hAsub c0 hvA) (mem_filter.mp (mem_filter.mp hcL).1).2 hS
          have hm := ctx.move1 hvA hS hA (by omega); have := (mem_filter.mp hcL).2.2; omega
        have hexSL : v ∈ ctx.S cL1 ∨ v ∈ ctx.S cL2 := by
          rcases hcovL cL1 hcL1 with h1 | h1; exact Or.inl h1
          rcases hcovL cL2 hcL2 with h2 | h2; exact Or.inr h2
          exfalso
          have hsub : ({c0, cL1, cL2} : Finset (Fin 7)) ⊆ univ.filter fun c => v ∈ ctx.A c :=
            insert_subset (mem_filter.mpr ⟨mem_univ c0, hvA⟩)
              (insert_subset (mem_filter.mpr ⟨mem_univ cL1, h1⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ cL2, h2⟩)))
          have hc3 := card_le_card hsub
          rw [card_insert_of_notMem (by simp [hne10.symm, hne20.symm]), card_pair hne12, ctx.hAdeg v (ctx.hAsub c0 hvA)] at hc3
          omega
        -- Hence Hbonus v cH >= 1 for every cH ∈ S7 => avail v cH >= 7 + 1 - 7 = 1 => v ∈ S cH ∪ A cH for all cH ∈ S7!
        have hcovS7 : ∀ cH ∈ S7, v ∈ ctx.S cH ∨ v ∈ ctx.A cH := fun cH hcH => by
          by_cases hS : v ∈ ctx.S cH; exact Or.inl hS
          by_cases hA : v ∈ ctx.A cH; exact Or.inr hA
          exfalso
          have hW7 := (mem_filter.mp hcH).2; have hw7 : ctx.w cH ≤ 7 := by dsimp only [W] at hW7; omega
          have hHb1 : 1 ≤ ctx.Hbonus v cH := by
            have h1 : ∀ cL ∈ ctx.Light, v ∈ ctx.S cL → 1 ≤ ctx.Hbonus v cH := fun cL hcLL hvSL => by
              have hne : cL ≠ cH := fun h => by subst h; have := (mem_filter.mp hcLL).2; have := (mem_filter.mp (mem_filter.mp hcH).1).2; omega
              have hpos : 1 ≤ (univ.filter fun c' : Fin 7 => c' ≠ cH ∧ v ∈ ctx.S c' ∧
                  (ctx.w c' ≤ 4 ∨ ∃ A : ↑ctx.L3, ctx.c3 A = c' ∧ v ∈ A.1 ∧ ctx.w cH + A.1.card < ctx.w c')).card :=
                card_pos.mpr ⟨cL, mem_filter.mpr ⟨mem_univ cL, hne, hvSL, Or.inl (mem_filter.mp hcLL).2⟩⟩
              exact hpos.trans (ctx.Hbonus_ge_light_and_heavy v cH)
            rcases hexSL with h1' | h2'
            · exact h1 cL1 hcL1L h1'
            · exact h1 cL2 hcL2L h2'
          have hav := ctx.avail_ge_H hS
          have hm := ctx.move1 hvA hS hA (by omega); omega
        -- Count SA(v): {c0, cL1, cL2} ∪ S7 has size 3 + S7.card >= 5, yet SA(v) <= d4 + d3 + need <= 4!
        have hsub5 : ({c0, cL1, cL2} : Finset (Fin 7)) ∪ S7 ⊆ univ.filter fun c => v ∈ ctx.S c ∨ v ∈ ctx.A c :=
          union_subset (insert_subset (mem_filter.mpr ⟨mem_univ c0, Or.inr hvA⟩)
            (insert_subset (mem_filter.mpr ⟨mem_univ cL1, hcovL cL1 hcL1⟩)
              (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ cL2, hcovL cL2 hcL2⟩))))
            fun cH hcH => mem_filter.mpr ⟨mem_univ cH, hcovS7 cH hcH⟩
        have hdisj : Disjoint ({c0, cL1, cL2} : Finset (Fin 7)) S7 := disjoint_left.mpr fun c h1 h2 => by
          have hwH := (mem_filter.mp (mem_filter.mp h2).1).2
          rcases mem_insert.mp h1 with rfl | h1'
          · omega
          · rcases mem_insert.mp h1' with rfl | h2'
            · have := (mem_filter.mp hcL1L).2; omega
            · rw [mem_singleton.mp h2'] at hwH; have := (mem_filter.mp hcL2L).2; omega
        have hle := card_le_card hsub5
        rw [card_union_of_disjoint hdisj, card_insert_of_notMem (by simp [hne10.symm, hne20.symm]), card_pair hne12] at hle
        have hSA_le : (univ.filter fun c : Fin 7 => v ∈ ctx.S c ∨ v ∈ ctx.A c).card ≤ ctx.d4 v + ctx.d3 v + ctx.need v := by
          have hu : (univ.filter fun c : Fin 7 => v ∈ ctx.S c ∨ v ∈ ctx.A c) ⊆
              (univ.filter fun c : Fin 7 => v ∈ ctx.S c) ∪ (univ.filter fun c : Fin 7 => v ∈ ctx.A c) := fun c hc => by
            rcases (mem_filter.mp hc).2 with hS | hA
            · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ c, hS⟩)
            · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ c, hA⟩)
          have h1 := (card_le_card hu).trans (card_union_le _ _)
          have h2 := ctx.card_S_mem_eq_dL3 v; have h3 := ctx.hAdeg v (ctx.hAsub c0 hvA); omega
        omega
      -- Every v ∈ P ∩ W1 has d4=1 ∧ d3=0, and |P ∩ W1| >= 5, contradicting hd10_le1!
      have hW0_le1 : (ctx.P.filter fun v => ctx.d4 v = 0).card ≤ 1 := by have := ctx.two_W0P_add_P_le9; omega
      have hW1_sub : ctx.P.filter (fun v => ctx.d4 v = 1) ⊆ (ctx.A c0).filter fun v => ctx.d4 v = 1 ∧ ctx.d3 v = 0 :=
        fun v hv => mem_filter.mpr ⟨hA0_eqP.symm ▸ (mem_filter.mp hv).1, (mem_filter.mp hv).2,
          hno11 v (hA0_eqP.symm ▸ (mem_filter.mp hv).1) (mem_filter.mp hv).2⟩
      have hu : (ctx.P.filter fun v => ctx.d4 v = 0) ∪ (ctx.P.filter fun v => ctx.d4 v = 1) = ctx.P := by
        ext v; simp only [mem_union, mem_filter]; constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro hv; have := ctx.P_q_le3 hv; by_cases h0 : ctx.d4 v = 0; exact Or.inl ⟨hv, h0⟩; exact Or.inr ⟨hv, by omega⟩
      have hd : Disjoint (ctx.P.filter fun v => ctx.d4 v = 0) (ctx.P.filter fun v => ctx.d4 v = 1) :=
        disjoint_left.mpr fun v h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
      have hcu := card_union_of_disjoint hd; rw [hu, hP6eq] at hcu
      have := card_le_card hW1_sub; omega
    · -- Low.card = 1, W c0 = 9, Light = {c0, cLow, cL2} with W cL2 >= 8 (|A cL2| >= 4)!
      have hLow1 : Low.card = 1 := by omega
      have hW0_9 : ctx.W c0 = 9 := by omega
      obtain ⟨cLow, hcLow_eq⟩ := card_eq_one.mp hLow1
      have hcLow_m : cLow ∈ Low := hcLow_eq ▸ mem_singleton_self cLow
      have hcLowL : cLow ∈ ctx.Light := (mem_filter.mp hcLow_m).1
      have hneLow0 : cLow ≠ c0 := fun h => (mem_filter.mp hcLow_m).2.1 (h ▸ hc0U)
      have her1 : ((ctx.Light.erase c0).erase cLow).card = 1 := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨hneLow0, hcLowL⟩), card_erase_of_mem hc0L, hL3]
      obtain ⟨cL2, hcL2_eq⟩ := card_eq_one.mp her1
      have hcL2_m : cL2 ∈ (ctx.Light.erase c0).erase cLow := hcL2_eq ▸ mem_singleton_self cL2
      have hneL2Low : cL2 ≠ cLow := (mem_erase.mp hcL2_m).1
      have hneL20 : cL2 ≠ c0 := (mem_erase.mp (mem_erase.mp hcL2_m).2).1
      have hcL2L : cL2 ∈ ctx.Light := mem_of_mem_erase (mem_erase.mp hcL2_m).2
      have hWL2_8 : 8 ≤ ctx.W cL2 := hnotLow_ge8 cL2 hcL2L (by rw [hcLow_eq]; exact notMem_singleton.mpr hneL2Low)
      have hAL2_4 : 4 ≤ (ctx.A cL2).card := by have := (mem_filter.mp hcL2L).2; dsimp only [W] at hWL2_8; omega
      -- A cL2 is disjoint from A c0 ∩ {d4=1 ∧ d3=1}!
      have hdisj11 : Disjoint ((ctx.A c0).filter fun v => ctx.d4 v = 1 ∧ ctx.d3 v = 1) (ctx.A cL2) :=
        disjoint_left.mpr fun v hv11 hvAL2 => by
          have hvA := (mem_filter.mp hv11).1; have hvd4 := (mem_filter.mp hv11).2.1; have hvd3 := (mem_filter.mp hv11).2.2
          have hd2_7 : ctx.d2 v = 7 := by have := ctx.deg12 v; omega
          have hnd_le2 : ctx.need v ≤ 2 := by
            have hnd := ctx.hneed_def v; rw [if_pos (ctx.hAsub c0 hvA)] at hnd
            by_cases hF : v ∈ ctx.F
            · rw [if_pos hF] at hnd; change ctx.need v = ctx.d2 v - 6 at hnd; omega
            · rw [if_neg hF] at hnd; change ctx.need v = ctx.d2 v - 5 at hnd; omega
          have hv_nA_other : ∀ c : Fin 7, c ≠ c0 → c ≠ cL2 → v ∉ ctx.A c := fun c h1 h2 hvAc => by
            have hsub : ({c0, cL2, c} : Finset (Fin 7)) ⊆ univ.filter fun x => v ∈ ctx.A x :=
              insert_subset (mem_filter.mpr ⟨mem_univ c0, hvA⟩)
                (insert_subset (mem_filter.mpr ⟨mem_univ cL2, hvAL2⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ c, hvAc⟩)))
            have hc3 := card_le_card hsub
            rw [card_insert_of_notMem (by simp [hneL20.symm, h1.symm]), card_pair h2.symm, ctx.hAdeg v (ctx.hAsub c0 hvA)] at hc3
            omega
          have hvSLow : v ∈ ctx.S cLow := by
            by_contra hnS
            have hav := ctx.avail_light_ge2 (ctx.hAsub c0 hvA) (mem_filter.mp hcLowL).2 hnS
            have hm := ctx.move1 hvA hnS (hv_nA_other cLow hneLow0 hneL2Low.symm) (by omega); have := (mem_filter.mp hcLow_m).2.2; omega
          have hS7_sub : insert cLow S7 ⊆ univ.filter fun c : Fin 7 => v ∈ ctx.S c :=
            insert_subset (mem_filter.mpr ⟨mem_univ cLow, hvSLow⟩) fun cH hcH => by
              refine mem_filter.mpr ⟨mem_univ cH, ?_⟩
              by_contra hnS
              have hcHH := (mem_filter.mp hcH).1; have hW7 := (mem_filter.mp hcH).2
              have hw7 : ctx.w cH ≤ 7 := by dsimp only [W] at hW7; omega
              have hneH0 : cH ≠ c0 := fun h => by subst h; have := (mem_filter.mp hcHH).2; omega
              have hneHL2 : cH ≠ cL2 := fun h => by subst h; have := (mem_filter.mp hcHH).2; have := (mem_filter.mp hcL2L).2; omega
              have hneLowH : cLow ≠ cH := fun h => by subst h; have := (mem_filter.mp hcHH).2; have := (mem_filter.mp hcLowL).2; omega
              have hHb1 : 1 ≤ ctx.Hbonus v cH := by
                have hpos : 1 ≤ (univ.filter fun c' : Fin 7 => c' ≠ cH ∧ v ∈ ctx.S c' ∧
                    (ctx.w c' ≤ 4 ∨ ∃ A : ↑ctx.L3, ctx.c3 A = c' ∧ v ∈ A.1 ∧ ctx.w cH + A.1.card < ctx.w c')).card :=
                  card_pos.mpr ⟨cLow, mem_filter.mpr ⟨mem_univ cLow, hneLowH, hvSLow, Or.inl (mem_filter.mp hcLowL).2⟩⟩
                exact hpos.trans (ctx.Hbonus_ge_light_and_heavy v cH)
              have hav := ctx.avail_ge_H hnS
              have hm := ctx.move1 hvA hnS (hv_nA_other cH hneH0 hneHL2) (by omega); omega
          have hLow_nS7 : cLow ∉ S7 := fun h => by have := (mem_filter.mp (mem_filter.mp h).1).2; have := (mem_filter.mp hcLowL).2; omega
          have hle := card_le_card hS7_sub; rw [card_insert_of_notMem hLow_nS7, ctx.card_S_mem_eq_dL3 v] at hle; omega
      have h11_le : ((ctx.A c0).filter fun v => ctx.d4 v = 1 ∧ ctx.d3 v = 1).card + 4 ≤ ctx.P.card := by
        have hsub : ((ctx.A c0).filter fun v => ctx.d4 v = 1 ∧ ctx.d3 v = 1) ∪ ctx.A cL2 ⊆ ctx.P :=
          union_subset ((filter_subset _ _).trans (ctx.hAsub c0)) (ctx.hAsub cL2)
        have hle := card_le_card hsub; rw [card_union_of_disjoint hdisj11] at hle; omega
      have h0_le : ((ctx.A c0).filter fun v => ctx.d4 v = 0).card ≤ (ctx.P.filter fun v => ctx.d4 v = 0).card :=
        card_le_card fun v hv => mem_filter.mpr ⟨ctx.hAsub c0 (mem_filter.mp hv).1, (mem_filter.mp hv).2⟩
      have hW0_2 := ctx.two_W0P_add_P_le9
      have hA0_cov : ctx.A c0 ⊆ ((ctx.A c0).filter fun v => ctx.d4 v = 0) ∪
          (((ctx.A c0).filter fun v => ctx.d4 v = 1 ∧ ctx.d3 v = 1) ∪
           ((ctx.A c0).filter fun v => ctx.d4 v = 1 ∧ ctx.d3 v = 0)) := fun v hv => by
        have := ctx.P_q_le3 (ctx.hAsub c0 hv)
        by_cases h0 : ctx.d4 v = 0
        · exact mem_union_left _ (mem_filter.mpr ⟨hv, h0⟩)
        · by_cases h1 : ctx.d3 v = 1
          · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hv, by omega, h1⟩))
          · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hv, by omega, by omega⟩))
      have hle := (card_le_card hA0_cov).trans ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _))
      omega
  -- Split on Low.card = 0 vs Low.card = 1!
  by_cases hLow0 : Low.card = 0
  · have hsum_L_ge : ctx.W c0 + 8 * (ctx.Light.card - 1) ≤ ∑ c ∈ ctx.Light, ctx.W c := by
      rw [← add_sum_erase ctx.Light ctx.W hc0L]
      have her : 8 * (ctx.Light.card - 1) ≤ ∑ cL ∈ ctx.Light.erase c0, ctx.W cL := by
        calc 8 * (ctx.Light.card - 1) = ∑ _cL ∈ ctx.Light.erase c0, 8 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hc0L]; ring
          _ ≤ _ := sum_le_sum fun cL hcL => hnotLow_ge8 cL (mem_of_mem_erase hcL) (by rw [card_eq_zero.mp hLow0]; exact notMem_empty cL)
      omega
    by_cases hH2 : ctx.Heavy.card = 2
    · have := hH2_18 hH2; omega
    · by_cases hH3 : ctx.Heavy.card = 3
      · obtain ⟨_, _⟩ := hH3_f hH3; omega
      · have hH4 : ctx.Heavy.card = 4 := by omega
        obtain ⟨hHsum, haH2, _⟩ := hH4_f hH4
        have haH_eq2 : ∑ c ∈ ctx.Heavy, ctx.a c = 2 := by omega
        have hHA0 : ∑ c ∈ ctx.Heavy, (ctx.A c).card = 0 := by omega
        have hall_emp : ∀ c ∈ ctx.Heavy, ctx.A c = ∅ := fun c hc => by
          rw [← card_eq_zero]
          have := single_le_sum (f := fun x => (ctx.A x).card) (fun _ _ => Nat.zero_le _) hc; omega
        have h2w6 : 2 ≤ (ctx.Heavy.filter fun c => ctx.w c = 6 ∧ ctx.A c = ∅).card := by
          have hsub : ctx.Heavy.filter (fun c => ctx.w c = 6) ⊆ ctx.Heavy.filter fun c => ctx.w c = 6 ∧ ctx.A c = ∅ :=
            fun c hc => mem_filter.mpr ⟨(mem_filter.mp hc).1, (mem_filter.mp hc).2, hall_emp c (mem_filter.mp hc).1⟩
          exact (ctx.heavy4_two_w6_of_a2 hH4 haH_eq2).trans (card_le_card hsub)
        exact ctx.no_two_empty_w6_of_A3 hP4 (c0 := c0) (by omega) (by omega) h2w6
  · -- Low.card = 1, W c0 = 10, |A c0| = 6, P = 6, A c0 = P!
    have hLow1 : Low.card = 1 := by omega
    have hW0_10 : ctx.W c0 = 10 := by omega
    have hA0_6 : (ctx.A c0).card = 6 := by dsimp only [W] at hW0_10; omega
    have hP6eq : ctx.P.card = 6 := by omega
    have hA0_eqP : ctx.A c0 = ctx.P := eq_of_subset_of_card_le (ctx.hAsub c0) (by omega)
    obtain ⟨cLow, hcLow_eq⟩ := card_eq_one.mp hLow1
    have hcLow_m : cLow ∈ Low := hcLow_eq ▸ mem_singleton_self cLow
    have hcLowL : cLow ∈ ctx.Light := (mem_filter.mp hcLow_m).1
    have hcLowU : cLow ∉ U := (mem_filter.mp hcLow_m).2.1
    have hneLow0 : cLow ≠ c0 := fun h => hcLowU (h ▸ hc0U)
    have hWLow_ge6 : 6 ≤ ctx.W cLow := by have := hLow_ge_A0 cLow hcLow_m; omega
    have hsum_L_ge : 10 + ctx.W cLow + 8 * (ctx.Light.card - 2) ≤ ∑ c ∈ ctx.Light, ctx.W c := by
      rw [← add_sum_erase ctx.Light ctx.W hc0L, ← add_sum_erase (ctx.Light.erase c0) ctx.W (mem_erase.mpr ⟨hneLow0, hcLowL⟩)]
      have her : 8 * (ctx.Light.card - 2) ≤ ∑ cL ∈ (ctx.Light.erase c0).erase cLow, ctx.W cL := by
        calc 8 * (ctx.Light.card - 2) = ∑ _cL ∈ (ctx.Light.erase c0).erase cLow, 8 := by
              rw [sum_const, smul_eq_mul, card_erase_of_mem (mem_erase.mpr ⟨hneLow0, hcLowL⟩), card_erase_of_mem hc0L]; omega
          _ ≤ _ := sum_le_sum fun cL hcL => hnotLow_ge8 cL (mem_of_mem_erase (mem_of_mem_erase hcL))
              (by rw [hcLow_eq]; exact notMem_singleton.mpr (mem_erase.mp hcL).1)
      omega
    by_cases hH2 : ctx.Heavy.card = 2
    · have := hH2_18 hH2; omega
    · by_cases hH3 : ctx.Heavy.card = 3
      · obtain ⟨_, _⟩ := hH3_f hH3; omega
      · -- Heavy = 4, Light = 3: 10 + W cLow + 8 + 24 + a_H + sum_H |A| = 42 + W cLow + a_H + sum_H |A| <= 51!
        -- So a_H + W cLow + sum_H |A| <= 9, with a_H >= 2, W cLow >= 6 => sum_H |A| <= 1 and a_H ∈ {2, 3}!
        have hH4 : ctx.Heavy.card = 4 := by omega
        have hL3 : ctx.Light.card = 3 := by omega
        obtain ⟨hHsum, haH2, hHchar⟩ := hH4_f hH4
        have hHA_le1 : ∑ c ∈ ctx.Heavy, (ctx.A c).card ≤ 1 := by omega
        have hW0_2 := ctx.two_W0P_add_P_le9
        have hW0_le1 : (ctx.P.filter fun v => ctx.d4 v = 0).card ≤ 1 := by omega
        have hW1_ge5 : 5 ≤ (ctx.P.filter fun v => ctx.d4 v = 1).card := by
          have hu : (ctx.P.filter fun v => ctx.d4 v = 0) ∪ (ctx.P.filter fun v => ctx.d4 v = 1) = ctx.P := by
            ext v; simp only [mem_union, mem_filter]; constructor
            · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
            · intro hv; have := ctx.P_q_le3 hv; by_cases h0 : ctx.d4 v = 0; exact Or.inl ⟨hv, h0⟩; exact Or.inr ⟨hv, by omega⟩
          have hd : Disjoint (ctx.P.filter fun v => ctx.d4 v = 0) (ctx.P.filter fun v => ctx.d4 v = 1) :=
            disjoint_left.mpr fun v h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
          have := card_union_of_disjoint hd; rw [hu, hP6eq] at this; omega
        -- Helper: if TWO distinct Heavy colors cH1, cH2 have w = 6 (so W <= 7 since sum_H |A| <= 1!),
        -- then ANY v ∈ (P ∩ W1) \ (A cH1 ∪ A cH2) (at least 4 vertices!) lies in S cH1 ∩ S cH2 => d3 v >= 2, contradicting d4 v = 1!
        have hno_two_w6 : 2 ≤ (ctx.Heavy.filter fun c => ctx.w c = 6).card → False := fun h2 => by
          obtain ⟨cH1, hcH1, cH2, hcH2, hne12⟩ := one_lt_card.mp (by omega : 1 < (ctx.Heavy.filter fun c => ctx.w c = 6).card)
          have hcH1H := (mem_filter.mp hcH1).1; have hw1_6 := (mem_filter.mp hcH1).2
          have hcH2H := (mem_filter.mp hcH2).1; have hw2_6 := (mem_filter.mp hcH2).2
          have hA1_le1 : (ctx.A cH1).card ≤ 1 := (single_le_sum (f := fun c => (ctx.A c).card) (fun _ _ => Nat.zero_le _) hcH1H).trans hHA_le1
          have hA2_le1 : (ctx.A cH2).card ≤ 1 := (single_le_sum (f := fun c => (ctx.A c).card) (fun _ _ => Nat.zero_le _) hcH2H).trans hHA_le1
          have hW1_7 : ctx.W cH1 ≤ 7 := by dsimp only [W]; omega
          have hW2_7 : ctx.W cH2 ≤ 7 := by dsimp only [W]; omega
          -- Pick v ∈ (P ∩ W1) \ (A cH1 ∪ A cH2): card >= 5 - 1 = 4 > 0!
          have hdiff_pos : 0 < ((ctx.P.filter fun v => ctx.d4 v = 1) \ (ctx.A cH1 ∪ ctx.A cH2)).card := by
            have h1 := card_sdiff_add_card_inter (ctx.P.filter fun v => ctx.d4 v = 1) (ctx.A cH1 ∪ ctx.A cH2)
            have h2 := card_le_card (inter_subset_right (s₁ := ctx.P.filter fun v => ctx.d4 v = 1) (s₂ := ctx.A cH1 ∪ ctx.A cH2))
            have h3 := card_union_le (ctx.A cH1) (ctx.A cH2)
            omega
          obtain ⟨v, hv⟩ := card_pos.mp hdiff_pos
          have hvP := (mem_filter.mp (mem_sdiff.mp hv).1).1
          have hvd4 := (mem_filter.mp (mem_sdiff.mp hv).1).2
          have hvnA1 : v ∉ ctx.A cH1 := fun h => (mem_sdiff.mp hv).2 (mem_union_left _ h)
          have hvnA2 : v ∉ ctx.A cH2 := fun h => (mem_sdiff.mp hv).2 (mem_union_right _ h)
          have hd2v : 7 ≤ ctx.d2 v := by have := ctx.deg12 v; have := ctx.P_q_le3 hvP; omega
          have hvS1 : v ∈ ctx.S cH1 := by
            by_contra hnS; have hav := ctx.avail_ge_H hnS
            have hm := ctx.move1 (hA0_eqP.symm ▸ hvP) hnS hvnA1 (by omega); omega
          have hvS2 : v ∈ ctx.S cH2 := by
            by_contra hnS; have hav := ctx.avail_ge_H hnS
            have hm := ctx.move1 (hA0_eqP.symm ▸ hvP) hnS hvnA2 (by omega); omega
          -- Both cH1, cH2 have a = 0 (only 3-blocks), so v lies in two distinct 3-blocks => d3 v >= 2, contradicts 2*d4 v + d3 v <= 3!
          have hex3 : ∀ c, ctx.w c = 6 → v ∈ ctx.S c → ∃ B : ↑ctx.L3, ctx.c3 B = c ∧ B.1.card = 3 ∧ v ∈ B.1 := fun c hw6 hvS => by
            rw [ctx.hS_def c] at hvS
            obtain ⟨B, hBF, hvB⟩ := mem_biUnion.mp hvS
            have hcB := (mem_filter.mp hBF).2
            have ha0 : ctx.a c = 0 := by have := ctx.hw_ab c; omega
            have hB3 : B.1.card = 3 := by
              have h3 := (mem_filter.mp B.2).2; have h4 := ctx.hb4 B.1 (mem_filter.mp B.2).1
              by_contra hne3
              have hpos : 1 ≤ ctx.a c := by rw [ctx.ha_def c]; exact card_pos.mpr ⟨B, mem_filter.mpr ⟨mem_attach _ _, hcB, by omega⟩⟩
              omega
            exact ⟨B, hcB, hB3, hvB⟩
          obtain ⟨B1, hcB1, hB1_3, hvB1⟩ := hex3 cH1 hw1_6 hvS1
          obtain ⟨B2, hcB2, hB2_3, hvB2⟩ := hex3 cH2 hw2_6 hvS2
          have hneB : B1.1 ≠ B2.1 := fun h => hne12 (by rw [← hcB1, ← hcB2]; congr 1; exact Subtype.ext h)
          have hd3_2 : 2 ≤ ctx.d3 v := by
            have hsub : ({B1.1, B2.1} : Finset (Finset (Fin 13))) ⊆ ctx.L.filter fun b => b.card = 3 ∧ v ∈ b :=
              insert_subset (mem_filter.mpr ⟨(mem_filter.mp B1.2).1, hB1_3, hvB1⟩)
                (singleton_subset_iff.mpr (mem_filter.mpr ⟨(mem_filter.mp B2.2).1, hB2_3, hvB2⟩))
            have := card_le_card hsub; rw [card_pair hneB] at this; exact this
          have := ctx.P_q_le3 hvP; omega
        by_cases haH2_eq : ∑ c ∈ ctx.Heavy, ctx.a c = 2
        · exact hno_two_w6 (ctx.heavy4_two_w6_of_a2 hH4 haH2_eq)
        · -- a_H = 3, W cLow = 6, sum_H |A| = 0!
          have haH3_eq : ∑ c ∈ ctx.Heavy, ctx.a c = 3 := by omega
          have hHA0 : ∑ c ∈ ctx.Heavy, (ctx.A c).card = 0 := by omega
          have hall_emp : ∀ c ∈ ctx.Heavy, ctx.A c = ∅ := fun c hc => by
            rw [← card_eq_zero]
            have := single_le_sum (f := fun x => (ctx.A x).card) (fun _ _ => Nat.zero_le _) hc; omega
          obtain ⟨cH0, hcH0⟩ := card_pos.mp (ctx.heavy4_one_w6_of_a3 hH4 haH3_eq)
          have hcH0H := (mem_filter.mp hcH0).1; have hw0_6 := (mem_filter.mp hcH0).2
          have hA_H0_emp := hall_emp cH0 hcH0H
          have hW_H0_6 : ctx.W cH0 = 6 := by dsimp only [W]; rw [hA_H0_emp, card_empty]; omega
          -- Every v ∈ P ∩ W1 has d2 v >= 7 => avail v cH0 >= 1 => v ∈ S cH0 => d3 v >= 1 => d2 v = 7!
          have hW1_d2_7 : ∀ v ∈ ctx.P, ctx.d4 v = 1 → ctx.d2 v = 7 := fun v hvP hvd4 => by
            have hd2_ge7 : 7 ≤ ctx.d2 v := by have := ctx.deg12 v; have := ctx.P_q_le3 hvP; omega
            have hvS0 : v ∈ ctx.S cH0 := by
              by_contra hnS; have hav := ctx.avail_ge_H hnS
              have hm := ctx.move1 (hA0_eqP.symm ▸ hvP) hnS (by rw [hA_H0_emp]; exact notMem_empty v) (by omega); omega
            rw [ctx.hS_def cH0] at hvS0
            obtain ⟨B, hBF, hvB⟩ := mem_biUnion.mp hvS0
            have ha0 : ctx.a cH0 = 0 := by have := ctx.hw_ab cH0; omega
            have hB3 : B.1.card = 3 := by
              have h3 := (mem_filter.mp B.2).2; have h4 := ctx.hb4 B.1 (mem_filter.mp B.2).1
              by_contra hne3
              have hpos : 1 ≤ ctx.a cH0 := by rw [ctx.ha_def cH0]; exact card_pos.mpr ⟨B, mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp hBF).2, by omega⟩⟩
              omega
            have hd3_1 : 1 ≤ ctx.d3 v := card_pos.mpr ⟨B.1, mem_filter.mpr ⟨(mem_filter.mp B.2).1, hB3, hvB⟩⟩
            have := ctx.deg12 v; have := ctx.P_q_le3 hvP; omega
          -- Since A cH = empty for ALL Heavy cH, every v ∈ P has need v <= 3!
          -- And every v ∈ P ∩ W1 has d2 v = 7 => need v = 2 (if v ∉ F) or 1 (if v ∈ F)!
          -- Since |W0 ∩ P| <= 1 and |F| >= 2, at least 1 vertex of F is in W1 (need = 1),
          -- at most 1 vertex of P is in W0 (need <= 3), and remaining >= 4 vertices have need <= 2 => sum_P need <= 3 + 1 + 8 = 12!
          -- Yet sumW = 38 + sum_P need = 51 => sum_P need = 13!
          have hall_nd_le3 : ∀ v ∈ ctx.P, ctx.need v ≤ 3 := fun v hvP => by
            rw [← ctx.hAdeg v hvP]
            have hsub : univ.filter (fun c : Fin 7 => v ∈ ctx.A c) ⊆ ctx.Light := fun c hc => by
              rcases ctx.hw_split c with h4 | h6
              · exact mem_filter.mpr ⟨mem_univ c, h4⟩
              · exfalso; have hm := (mem_filter.mp hc).2; rw [hall_emp c (mem_filter.mpr ⟨mem_univ c, h6⟩)] at hm; exact notMem_empty v hm
            exact (card_le_card hsub).trans (by omega)
          have hsum_need_le12 : ∑ v ∈ ctx.P, ctx.need v ≤ 12 := by
            have hFW1_pos : 1 ≤ (ctx.F.filter fun v => ctx.d4 v = 1).card := by
              have hu : (ctx.F.filter fun v => ctx.d4 v = 0) ∪ (ctx.F.filter fun v => ctx.d4 v = 1) = ctx.F := by
                ext v; simp only [mem_union, mem_filter]; constructor
                · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
                · intro hv; have := ctx.P_q_le3 (ctx.hFsub hv); by_cases h0 : ctx.d4 v = 0; exact Or.inl ⟨hv, h0⟩; exact Or.inr ⟨hv, by omega⟩
              have hd : Disjoint (ctx.F.filter fun v => ctx.d4 v = 0) (ctx.F.filter fun v => ctx.d4 v = 1) :=
                disjoint_left.mpr fun v h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
              have h0le : (ctx.F.filter fun v => ctx.d4 v = 0).card ≤ 1 :=
                (card_le_card fun v hv => mem_filter.mpr ⟨ctx.hFsub (mem_filter.mp hv).1, (mem_filter.mp hv).2⟩).trans hW0_le1
              have := card_union_of_disjoint hd; rw [hu] at this; omega
            obtain ⟨f1, hf1⟩ := card_pos.mp hFW1_pos
            have hf1F := (mem_filter.mp hf1).1; have hf1d4 := (mem_filter.mp hf1).2
            have hf1_nd1 : ctx.need f1 = 1 := by
              have hd2 := hW1_d2_7 f1 (ctx.hFsub hf1F) hf1d4
              have hnd := ctx.hneed_def f1; rw [if_pos (ctx.hFsub hf1F), if_pos hf1F] at hnd
              change ctx.need f1 = ctx.d2 f1 - 6 at hnd; omega
            have hsp := add_sum_erase ctx.P ctx.need (ctx.hFsub hf1F)
            have her : ∑ v ∈ ctx.P.erase f1, ctx.need v ≤ 11 := by
              have hu : ((ctx.P.erase f1).filter fun v => ctx.d4 v = 0) ∪ ((ctx.P.erase f1).filter fun v => ctx.d4 v = 1) = ctx.P.erase f1 := by
                ext v; simp only [mem_union, mem_filter]; constructor
                · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
                · intro hv; have := ctx.P_q_le3 (mem_of_mem_erase hv); by_cases h0 : ctx.d4 v = 0; exact Or.inl ⟨hv, h0⟩; exact Or.inr ⟨hv, by omega⟩
              have hd : Disjoint ((ctx.P.erase f1).filter fun v => ctx.d4 v = 0) ((ctx.P.erase f1).filter fun v => ctx.d4 v = 1) :=
                disjoint_left.mpr fun v h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
              have hsp2 : ∑ v ∈ ctx.P.erase f1, ctx.need v =
                  ∑ v ∈ (ctx.P.erase f1).filter (fun v => ctx.d4 v = 0), ctx.need v +
                  ∑ v ∈ (ctx.P.erase f1).filter (fun v => ctx.d4 v = 1), ctx.need v := by
                conv_lhs => rw [← hu]
                exact sum_union hd
              have h0le : ∑ v ∈ (ctx.P.erase f1).filter (fun v => ctx.d4 v = 0), ctx.need v ≤
                  3 * ((ctx.P.erase f1).filter fun v => ctx.d4 v = 0).card := by
                calc _ ≤ ∑ _v ∈ (ctx.P.erase f1).filter (fun v => ctx.d4 v = 0), 3 :=
                      sum_le_sum fun v hv => hall_nd_le3 v (mem_of_mem_erase (mem_filter.mp hv).1)
                  _ = _ := by simp [mul_comm]
              have h1le : ∑ v ∈ (ctx.P.erase f1).filter (fun v => ctx.d4 v = 1), ctx.need v ≤
                  2 * ((ctx.P.erase f1).filter fun v => ctx.d4 v = 1).card := by
                calc _ ≤ ∑ _v ∈ (ctx.P.erase f1).filter (fun v => ctx.d4 v = 1), 2 := sum_le_sum fun v hv => by
                      have hvP := mem_of_mem_erase (mem_filter.mp hv).1
                      have hd2 := hW1_d2_7 v hvP (mem_filter.mp hv).2
                      have hnd := ctx.hneed_def v; rw [if_pos hvP] at hnd
                      change ctx.need v = if v ∈ ctx.F then ctx.d2 v - 6 else ctx.d2 v - 5 at hnd
                      split_ifs at hnd <;> omega
                  _ = _ := by simp [mul_comm]
              have hc0 : ((ctx.P.erase f1).filter fun v => ctx.d4 v = 0).card ≤ 1 :=
                (card_le_card fun v hv => mem_filter.mpr ⟨mem_of_mem_erase (mem_filter.mp hv).1, (mem_filter.mp hv).2⟩).trans hW0_le1
              have hct : ((ctx.P.erase f1).filter fun v => ctx.d4 v = 0).card +
                  ((ctx.P.erase f1).filter fun v => ctx.d4 v = 1).card = 5 := by
                rw [← card_union_of_disjoint hd, hu, card_erase_of_mem (ctx.hFsub hf1F), hP6eq]
              omega
            omega
          have hsw := ctx.sumW_eq_need; omega

-- ============================================================================
-- Section 7: peel_U_sub_heavy (n3 = 6, 4 <= P.card <= 6, U ⊆ Heavy)
-- ============================================================================
set_option maxHeartbeats 1600000 in
lemma peel_U_sub_heavy_H4_Low01 (ctx : CtxH2) {U : Finset (Fin 7)} (hUsub : U ⊆ ctx.Active)
    (hUne : U.Nonempty) (hP4 : 4 ≤ ctx.P.card) (hno : ∀ c ∈ U, ¬ ctx.CanLast U c)
    (hU_H : U ⊆ ctx.Heavy) (hH4 : ctx.Heavy.card = 4) (hL3 : ctx.Light.card = 3)
    (hP6 : ctx.P.card ≤ 6) (hF2 : 2 ≤ ctx.F.card) (hsum52 : ∑ c : Fin 7, ctx.W c ≤ 52)
    (huLH : ctx.Light ∪ ctx.Heavy = univ) (hdLH : Disjoint ctx.Light ctx.Heavy)
    (hsum_all : ∑ c : Fin 7, ctx.W c = ∑ c ∈ ctx.Light, ctx.W c + ∑ c ∈ ctx.Heavy, ctx.W c)
    (hsum_H_sp : ∑ c ∈ ctx.Heavy, ctx.W c = ∑ c ∈ ctx.Heavy, ctx.w c + ∑ c ∈ ctx.Heavy, (ctx.A c).card)
    (hLight_out : ∀ cL ∈ ctx.Light, cL ∉ U)
    (hSA_eq : ∀ v ∈ ctx.P, (ctx.d4 v + ctx.d3 v + ctx.need v) + (2 * ctx.d4 v + ctx.d3 v) + (if v ∈ ctx.F then 1 else 0) = 7)
    (hSA_card : ∀ v ∈ ctx.P, (univ.filter fun c : Fin 7 => v ∈ ctx.S c ∨ v ∈ ctx.A c).card = ctx.d4 v + ctx.d3 v + ctx.need v)
    (hU_ge2_of_A1 : ∀ c ∈ U, (ctx.A c).card = 1 → ∃ c1 ∈ U, c1 ≠ c ∧ ctx.A c ⊆ ctx.A c1)
    (hHA_ge2 : 2 ≤ ∑ c ∈ ctx.Heavy, (ctx.A c).card)
    (hall8 : ∀ c ∈ U, 8 ≤ ctx.W c)
    {c0 : Fin 7} (hc0U : c0 ∈ U) (hc0H : c0 ∈ ctx.Heavy) (hw0_ge6 : 6 ≤ ctx.w c0)
    (hW0_ge8 : 8 ≤ ctx.W c0) (hA0_pos : 1 ≤ (ctx.A c0).card)
    (hU_ge_W0_4 : ∀ c ∈ U, ctx.W c0 ≤ ctx.W c)
    (hHsum : ∑ c ∈ ctx.Heavy, ctx.w c = 24 + ∑ c ∈ ctx.Heavy, ctx.a c)
    (haH2 : 2 ≤ ∑ c ∈ ctx.Heavy, ctx.a c)
    (hHchar : ∀ c ∈ ctx.Heavy, ctx.a c + ctx.b c = 2 ∧ ctx.w c = 6 + ctx.a c ∧ ctx.w c ≤ 8)
    (hdb : ∀ v ∈ ctx.A c0, (ctx.Light.filter fun cL => ctx.W cL + 1 ≤ ctx.W c0).card ≤ ctx.Hbonus v c0 + ctx.saved U v)
    (hLow_add : (ctx.Light.filter fun cL => ctx.W cL + 1 ≤ ctx.W c0).card + 7 ≤ ctx.W c0)
    (htight_of_Low : (ctx.Light.filter fun cL => ctx.W cL + 1 ≤ ctx.W c0).card + 7 = ctx.W c0 →
      ∀ v ∈ ctx.A c0, v ∉ ctx.F ∧ ctx.Hbonus v c0 + ctx.saved U v = (ctx.Light.filter fun cL => ctx.W cL + 1 ≤ ctx.W c0).card)
    (hsumL_of_Rem : (ctx.Light \ (ctx.Light.filter fun cL => ctx.W cL + 1 ≤ ctx.W c0)).Nonempty →
      ctx.Light.card * ctx.W c0 ≤ (∑ cL ∈ ctx.Light, ctx.W cL) + 4 * (ctx.Light.filter fun cL => ctx.W cL + 1 ≤ ctx.W c0).card)
    (hLow_le1 : (ctx.Light.filter fun cL => ctx.W cL + 1 ≤ ctx.W c0).card ≤ 1) : False := by
  let Low := ctx.Light.filter fun cL => ctx.W cL + 1 ≤ ctx.W c0
  change Low.card ≤ 1 at hLow_le1
  change Low.card + 7 ≤ ctx.W c0 at hLow_add
  change ∀ v ∈ ctx.A c0, Low.card ≤ ctx.Hbonus v c0 + ctx.saved U v at hdb
  change Low.card + 7 = ctx.W c0 → ∀ v ∈ ctx.A c0, v ∉ ctx.F ∧ ctx.Hbonus v c0 + ctx.saved U v = Low.card at htight_of_Low
  change (ctx.Light \ Low).Nonempty → ctx.Light.card * ctx.W c0 ≤ (∑ cL ∈ ctx.Light, ctx.W cL) + 4 * Low.card at hsumL_of_Rem
  have hW0_2 := ctx.two_W0P_add_P_le9
  by_cases hLow0 : Low.card = 0
  · -- Low = empty: all 3 Light colors have W >= W c0 >= 8 => sum_L W >= 24 => sumW >= 26 + 2 + 24 = 52!
    have hRem : (ctx.Light \ Low).Nonempty := by
      rw [← card_pos, card_sdiff_of_subset (filter_subset _ _), hL3, hLow0]; omega
    have hLlb := hsumL_of_Rem hRem
    rw [hL3] at hLlb
    by_cases hP5 : 5 ≤ ctx.P.card
    · have := ctx.sumW_P5 hP5; omega
    · -- P = 4, W c0 = 8, sum_L W = 24 => EVERY Light cL has W cL = 8, w cL = 4 => A cL = P!
      -- So EVERY v ∈ A c0 has saved U v >= 3 => score U c0 v >= 9 - w c0 >= |A c0| => Hall!
      have hP4eq : ctx.P.card = 4 := by omega
      have hW0_8 : ctx.W c0 = 8 := by omega
      have hAllL_P : ∀ cL ∈ ctx.Light, ctx.A cL = ctx.P := fun cL hcL => by
        have h8 : 8 ≤ ctx.W cL := by
          by_contra hlt
          have h1 : 1 ≤ Low.card := card_pos.mpr ⟨cL, mem_filter.mpr ⟨hcL, by omega⟩⟩; omega
        have := (mem_filter.mp hcL).2
        exact eq_of_subset_of_card_le (ctx.hAsub cL) (by dsimp only [W] at h8; omega)
      have hall_sav3 : ∀ v ∈ ctx.A c0, 3 ≤ ctx.saved U v := fun v hvA => by
        have hsub : ctx.Light ⊆ univ.filter fun c : Fin 7 => c ∉ U ∧ v ∈ ctx.A c := fun cL hcL =>
          mem_filter.mpr ⟨mem_univ cL, hLight_out cL hcL, (hAllL_P cL hcL).symm ▸ ctx.hAsub c0 hvA⟩
        exact (by omega : 3 ≤ ctx.Light.card).trans (card_le_card hsub)
      exact hno c0 hc0U (Or.inl fun b => by
        by_cases hbr : (ctx.A c0).card ≤ b
        · exact (card_le_card (filter_subset _ _)).trans hbr
        · have h0 : ((ctx.A c0).filter fun v => ctx.score U c0 v ≤ b).card = 0 := by
            rw [card_eq_zero, eq_empty_iff_forall_notMem]
            intro v hv; have hms := ctx.master_score hc0U (mem_filter.mp hv).1
            have hs3 := hall_sav3 v (mem_filter.mp hv).1; have := (mem_filter.mp hv).2
            dsimp only [W] at hW0_8; omega
          omega)
  · have hLow1 : Low.card = 1 := by omega
    -- Low.card = 1: Low = {cLow}, other two Light colors cL1, cL2 have W >= W c0 >= 8!
    obtain ⟨cLow, hcLow_eq⟩ := card_eq_one.mp hLow1
    have hcLow_m : cLow ∈ Low := hcLow_eq ▸ mem_singleton_self cLow
    have hcLowL := (mem_filter.mp hcLow_m).1
    have hRem2 : (ctx.Light \ Low).card = 2 := by rw [card_sdiff_of_subset (filter_subset _ _), hL3, hLow1]
    obtain ⟨cL1, hcL1, cL2, hcL2, hneL12⟩ := one_lt_card.mp (by omega : 1 < (ctx.Light \ Low).card)
    have hLrem_eq : ctx.Light \ Low = {cL1, cL2} :=
      (eq_of_subset_of_card_le (insert_subset hcL1 (singleton_subset_iff.mpr hcL2))
        (by rw [card_pair hneL12, hRem2])).symm
    have hcL1L := (mem_sdiff.mp hcL1).1; have hcL2L := (mem_sdiff.mp hcL2).1
    have hWL1_ge : ctx.W c0 ≤ ctx.W cL1 := by by_contra hlt; exact (mem_sdiff.mp hcL1).2 (mem_filter.mpr ⟨hcL1L, by omega⟩)
    have hWL2_ge : ctx.W c0 ≤ ctx.W cL2 := by by_contra hlt; exact (mem_sdiff.mp hcL2).2 (mem_filter.mpr ⟨hcL2L, by omega⟩)
    have hsum_L_sp : ∑ cL ∈ ctx.Light, ctx.W cL = ctx.W cL1 + ctx.W cL2 + ctx.W cLow := by
      have hu : (ctx.Light \ Low) ∪ Low = ctx.Light := sdiff_union_of_subset (filter_subset _ _)
      conv_lhs => rw [← hu]
      rw [sum_union disjoint_sdiff_self_left, hLrem_eq, sum_pair hneL12, hcLow_eq, sum_singleton]
    have hLlb := hsumL_of_Rem ⟨cL1, hcL1⟩
    rw [hL3] at hLlb
    -- First check 9 <= W c0 (then |A cL1| >= 5 => P >= 5, sumW <= 51, W c0 = 9, a_H = 2, sum_H |A| = 2, W cL1 = W cL2 = 9, W cLow = 5)!
    by_cases hW0_9 : 9 ≤ ctx.W c0
    · have hAL1_5 : 5 ≤ (ctx.A cL1).card := by have := (mem_filter.mp hcL1L).2; dsimp only [W] at hWL1_ge hW0_9; omega
      have hP5 : 5 ≤ ctx.P.card := hAL1_5.trans (card_le_card (ctx.hAsub cL1))
      have hsum51 := ctx.sumW_P5 hP5
      have hW0_eq9 : ctx.W c0 = 9 := by omega
      have haH_eq2 : ∑ c ∈ ctx.Heavy, ctx.a c = 2 := by omega
      have hHA_eq2 : ∑ c ∈ ctx.Heavy, (ctx.A c).card = 2 := by omega
      have hWLow_ge5 : 5 ≤ ctx.W cLow := by
        by_cases h7 : 7 ≤ ctx.W cLow; omega
        have hsub : ctx.A cL1 ⊆ ctx.S cLow ∪ ctx.A cLow := fun x hx => by
          by_cases hS : x ∈ ctx.S cLow; exact mem_union_left _ hS
          by_cases hA : x ∈ ctx.A cLow; exact mem_union_right _ hA
          exfalso; have hav := ctx.avail_light_ge2 (ctx.hAsub cL1 hx) (mem_filter.mp hcLowL).2 hS
          have hm := ctx.move1 hx hS hA (by omega); omega
        have hle := (card_le_card hsub).trans (card_union_le (ctx.S cLow) (ctx.A cLow))
        rw [← ctx.hw_def cLow] at hle; dsimp only [W]; omega
      have hWL1_9 : ctx.W cL1 = 9 := by omega
      have hWL2_9 : ctx.W cL2 = 9 := by omega
      have hWLow_5 : ctx.W cLow = 5 := by omega
      -- a_H = 2 => ALL 3 Light colors have w = 4 (a = 1)!
      have hall_wL4 : ∀ cL ∈ ctx.Light, ctx.w cL = 4 := fun cL hcL => by
        have haL3 : ∑ x ∈ ctx.Light, ctx.a x = 3 := by
          have ha_sp : ∑ x ∈ ctx.Light, ctx.a x + ∑ x ∈ ctx.Heavy, ctx.a x = 5 := by
            rw [← sum_union hdLH, huLH]; exact ctx.hsum_a
          omega
        have ha1 : ctx.a cL = 1 := by
          have hsp := add_sum_erase ctx.Light ctx.a hcL
          have her : ∑ x ∈ ctx.Light.erase cL, ctx.a x ≤ 2 := by
            calc _ ≤ ∑ _x ∈ ctx.Light.erase cL, 1 := sum_le_sum fun x hx => by
                  have := ctx.hlight_sing x (mem_filter.mp (mem_of_mem_erase hx)).2; have := ctx.hcnt_ab x; omega
              _ = 2 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hcL, hL3]
          have := ctx.hlight_sing cL (mem_filter.mp hcL).2; have := ctx.hcnt_ab cL; omega
        have := ctx.hlight_sing cL (mem_filter.mp hcL).2; have := ctx.hcnt_ab cL; have := ctx.hw_ab cL; omega
      -- If |A c0| = 1 (w c0 = 8, a c0 = 2): hU_ge2_of_A1 gives c1 ∈ U, c1 ≠ c0 => w c1 = 6 (since a_H = 2),
      -- and sum_H |A| = 2 => |A c1| = 1 => W c1 = 7 < 8, contradicts hall8!
      -- If |A c0| = 2 (w c0 = 7): sum_H |A| = 2 => ALL 3 other Heavy colors have A = empty!
      -- Since a_H = 2, Heavy has >= 2 w=6 colors, BOTH with A = empty! Contradicts no_two_empty_w6_of_A3 on cL1 (W cL1 = 9, |A cL1| = 5 >= 3)!
      -- If |A c0| >= 3: contradicts sum_H |A| = 2!
      have hA0_le2 : (ctx.A c0).card ≤ 2 := (single_le_sum (f := fun c => (ctx.A c).card) (fun _ _ => Nat.zero_le _) hc0H).trans (by omega)
      by_cases hA0_1 : (ctx.A c0).card = 1
      · obtain ⟨c1, hc1U, hne10, hsub1⟩ := hU_ge2_of_A1 c0 hc0U hA0_1
        have hw0_8 : ctx.w c0 = 8 := by dsimp only [W] at hW0_eq9; omega
        have ha0_2 : ctx.a c0 = 2 := by have := (hHchar c0 hc0H).2.1; omega
        have ha1_0 : ctx.a c1 = 0 := by
          have hsp := add_sum_erase ctx.Heavy ctx.a hc0H
          have hle := single_le_sum (f := ctx.a) (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨hne10, hU_H hc1U⟩); omega
        have hw1_6 : ctx.w c1 = 6 := by have := (hHchar c1 (hU_H hc1U)).2.1; omega
        have hA1_1 : (ctx.A c1).card = 1 := by
          have hpair := sum_le_sum_of_subset (f := fun c => (ctx.A c).card)
            (insert_subset hc0H (singleton_subset_iff.mpr (hU_H hc1U)))
          rw [sum_pair hne10.symm] at hpair
          have hp1 : 1 ≤ (ctx.A c1).card := card_pos.mpr (mem_filter.mp (hUsub hc1U)).2; omega
        have := hall8 c1 hc1U; dsimp only [W] at this; omega
      · have hA0_2 : (ctx.A c0).card = 2 := by omega
        have hw0_7 : ctx.w c0 = 7 := by dsimp only [W] at hW0_eq9; omega
        have hother_emp : ∀ cH ∈ ctx.Heavy, cH ≠ c0 → ctx.A cH = ∅ := fun cH hcHH hne => by
          rw [← card_eq_zero]
          have hsp := add_sum_erase ctx.Heavy (fun c => (ctx.A c).card) hc0H
          have hle := single_le_sum (f := fun c => (ctx.A c).card) (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨hne, hcHH⟩); omega
        have h2w6 : 2 ≤ (ctx.Heavy.filter fun c => ctx.w c = 6 ∧ ctx.A c = ∅).card := by
          have hsub : ctx.Heavy.filter (fun c => ctx.w c = 6) ⊆ ctx.Heavy.filter fun c => ctx.w c = 6 ∧ ctx.A c = ∅ :=
            fun c hc => mem_filter.mpr ⟨(mem_filter.mp hc).1, (mem_filter.mp hc).2,
              hother_emp c (mem_filter.mp hc).1 (fun h => by subst h; have := (mem_filter.mp hc).2; omega)⟩
          exact (ctx.heavy4_two_w6_of_a2 hH4 haH_eq2).trans (card_le_card hsub)
        exact ctx.no_two_empty_w6_of_A3 hP4 (by omega : 8 ≤ ctx.W cL1) (by omega : 3 ≤ (ctx.A cL1).card) h2w6
    · -- Now W c0 = 8, Low.card = 1 (Low = {cLow})!
      -- By htight_of_Low: every v ∈ A c0 has v ∉ F and Hbonus v c0 + saved U v = 1 (saturated by cLow)!
      -- Hence A c0 is disjoint from A cL1, A cL2, S cL1, S cL2, and A cH (for cH ∈ Heavy \ U)!
      have hW0_eq8 : ctx.W c0 = 8 := by omega
      have htight := htight_of_Low (by omega)
      have hA0_covLow : ∀ v ∈ ctx.A c0, v ∈ ctx.S cLow ∨ v ∈ ctx.A cLow := fun v hvA => by
        have hWlt := (mem_filter.mp hcLow_m).2
        by_contra hne; push Not at hne
        have hav := ctx.avail_light_ge2 (ctx.hAsub c0 hvA) (mem_filter.mp hcLowL).2 hne.1
        have hm := ctx.moveH hvA hne.1 hne.2 (by omega) hw0_ge6 (mem_filter.mp hcLowL).2; omega
      have hA0_not_otherL : ∀ v ∈ ctx.A c0, ∀ cL ∈ ctx.Light, cL ≠ cLow → v ∉ ctx.S cL ∧ v ∉ ctx.A cL :=
        fun v hvA cL hcL hne => by
          have hneLow0 : cLow ≠ c0 := fun h => hLight_out cLow hcLowL (h ▸ hc0U)
          have hneL0 : cL ≠ c0 := fun h => hLight_out cL hcL (h ▸ hc0U)
          have hneLowU := hLight_out cLow hcLowL; have hneLU := hLight_out cL hcL
          refine ⟨fun hvS => ?_, fun hvAL => ?_⟩
          · rcases hA0_covLow v hvA with hSL | hAL
            · have h2 : 2 ≤ (univ.filter fun x : Fin 7 => x ≠ c0 ∧ v ∈ ctx.S x ∧
                  (ctx.w x ≤ 4 ∨ ∃ A : ↑ctx.L3, ctx.c3 A = x ∧ v ∈ A.1 ∧ ctx.w c0 + A.1.card < ctx.w x)).card := by
                have hsub : ({cL, cLow} : Finset (Fin 7)) ⊆ univ.filter (fun x : Fin 7 => x ≠ c0 ∧ v ∈ ctx.S x ∧ (ctx.w x ≤ 4 ∨ ∃ A : ↑ctx.L3, ctx.c3 A = x ∧ v ∈ A.1 ∧ ctx.w c0 + A.1.card < ctx.w x)) :=
                  insert_subset (mem_filter.mpr ⟨mem_univ cL, hneL0, hvS, Or.inl (mem_filter.mp hcL).2⟩)
                    (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ cLow, hneLow0, hSL, Or.inl (mem_filter.mp hcLowL).2⟩))
                exact (by rw [card_pair hne] : 2 ≤ ({cL, cLow} : Finset (Fin 7)).card).trans (card_le_card hsub)
              have := ctx.Hbonus_ge_light_and_heavy v c0; have := (htight v hvA).2; omega
            · have h1 : 1 ≤ (univ.filter fun x : Fin 7 => x ≠ c0 ∧ v ∈ ctx.S x ∧
                  (ctx.w x ≤ 4 ∨ ∃ A : ↑ctx.L3, ctx.c3 A = x ∧ v ∈ A.1 ∧ ctx.w c0 + A.1.card < ctx.w x)).card :=
                card_pos.mpr ⟨cL, mem_filter.mpr ⟨mem_univ cL, hneL0, hvS, Or.inl (mem_filter.mp hcL).2⟩⟩
              have := ctx.Hbonus_ge_light_and_heavy v c0
              have hs1 : 1 ≤ ctx.saved U v := card_pos.mpr ⟨cLow, mem_filter.mpr ⟨mem_univ cLow, hneLowU, hAL⟩⟩
              have := (htight v hvA).2; omega
          · rcases hA0_covLow v hvA with hSL | hAL
            · have h1 : 1 ≤ (univ.filter fun x : Fin 7 => x ≠ c0 ∧ v ∈ ctx.S x ∧
                  (ctx.w x ≤ 4 ∨ ∃ A : ↑ctx.L3, ctx.c3 A = x ∧ v ∈ A.1 ∧ ctx.w c0 + A.1.card < ctx.w x)).card :=
                card_pos.mpr ⟨cLow, mem_filter.mpr ⟨mem_univ cLow, hneLow0, hSL, Or.inl (mem_filter.mp hcLowL).2⟩⟩
              have := ctx.Hbonus_ge_light_and_heavy v c0
              have hs1 : 1 ≤ ctx.saved U v := card_pos.mpr ⟨cL, mem_filter.mpr ⟨mem_univ cL, hneLU, hvAL⟩⟩
              have := (htight v hvA).2; omega
            · have hs2 : 2 ≤ ctx.saved U v := by
                have hsub : ({cL, cLow} : Finset (Fin 7)) ⊆ univ.filter fun x => x ∉ U ∧ v ∈ ctx.A x :=
                  insert_subset (mem_filter.mpr ⟨mem_univ cL, hneLU, hvAL⟩)
                    (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ cLow, hneLowU, hAL⟩))
                exact (by rw [card_pair hne] : 2 ≤ ({cL, cLow} : Finset (Fin 7)).card).trans (card_le_card hsub)
              have := (htight v hvA).2; omega
      have hA0_not_outH : ∀ v ∈ ctx.A c0, ∀ cH ∈ ctx.Heavy, cH ∉ U → v ∉ ctx.A cH := fun v hvA cH hcHH hcHU hvAH => by
        have hneLow0 : cLow ≠ c0 := fun h => hLight_out cLow hcLowL (h ▸ hc0U)
        have hneLowU := hLight_out cLow hcLowL
        have hneHL : cH ≠ cLow := fun h => by subst h; have := (mem_filter.mp hcLowL).2; have := (mem_filter.mp hcHH).2; omega
        rcases hA0_covLow v hvA with hSL | hAL
        · have h1 : 1 ≤ (univ.filter fun x : Fin 7 => x ≠ c0 ∧ v ∈ ctx.S x ∧
              (ctx.w x ≤ 4 ∨ ∃ A : ↑ctx.L3, ctx.c3 A = x ∧ v ∈ A.1 ∧ ctx.w c0 + A.1.card < ctx.w x)).card :=
            card_pos.mpr ⟨cLow, mem_filter.mpr ⟨mem_univ cLow, hneLow0, hSL, Or.inl (mem_filter.mp hcLowL).2⟩⟩
          have := ctx.Hbonus_ge_light_and_heavy v c0
          have hs1 : 1 ≤ ctx.saved U v := card_pos.mpr ⟨cH, mem_filter.mpr ⟨mem_univ cH, hcHU, hvAH⟩⟩
          have := (htight v hvA).2; omega
        · have hs2 : 2 ≤ ctx.saved U v := by
            have hsub : ({cH, cLow} : Finset (Fin 7)) ⊆ univ.filter fun x => x ∉ U ∧ v ∈ ctx.A x :=
              insert_subset (mem_filter.mpr ⟨mem_univ cH, hcHU, hvAH⟩)
                (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ cLow, hneLowU, hAL⟩))
            exact (by rw [card_pair hneHL] : 2 ≤ ({cH, cLow} : Finset (Fin 7)).card).trans (card_le_card hsub)
          have := (htight v hvA).2; omega
      have hneL1Low : cL1 ≠ cLow := fun h => (mem_sdiff.mp hcL1).2 (h ▸ hcLow_m)
      have hneL2Low : cL2 ≠ cLow := fun h => (mem_sdiff.mp hcL2).2 (h ▸ hcLow_m)
      have hAL1_4 : 4 ≤ (ctx.A cL1).card := by have := (mem_filter.mp hcL1L).2; dsimp only [W] at hWL1_ge hW0_ge8; omega
      have hAL2_4 : 4 ≤ (ctx.A cL2).card := by have := (mem_filter.mp hcL2L).2; dsimp only [W] at hWL2_ge hW0_ge8; omega
      have hdisj0L1 : Disjoint (ctx.A c0) (ctx.A cL1) :=
        disjoint_left.mpr fun v hv0 hv1 => (hA0_not_otherL v hv0 cL1 hcL1L hneL1Low).2 hv1
      have hdisj0L2 : Disjoint (ctx.A c0) (ctx.A cL2) :=
        disjoint_left.mpr fun v hv0 hv2 => (hA0_not_otherL v hv0 cL2 hcL2L hneL2Low).2 hv2
      have h0L1_leP : (ctx.A c0).card + (ctx.A cL1).card ≤ ctx.P.card := by
        rw [← card_union_of_disjoint hdisj0L1]; exact card_le_card (union_subset (ctx.hAsub c0) (ctx.hAsub cL1))
      have hP5 : 5 ≤ ctx.P.card := by omega
      have hsum51 := ctx.sumW_P5 hP5
      -- Notice |A c0| ∈ {1, 2} (since |A cL1| >= 4 and P <= 6)!
      -- Helper: for ANY c1 ∈ U with c1 ≠ c0 and (A c0 ∩ A c1).Nonempty:
      --   if W cL1 = 8, then moveH(c1 -> cL1) gives W c1 <= 8 => W c1 = 8, so htight holds for c1 too!
      -- Split on |A c0| = 1 vs |A c0| = 2!
      by_cases hA0_1 : (ctx.A c0).card = 1
      · -- |A c0| = 1 (w c0 = 7, A c0 = {v0})!
        have hw0_7 : ctx.w c0 = 7 := by dsimp only [W] at hW0_eq8; omega
        obtain ⟨v0, hv0eq⟩ := card_eq_one.mp hA0_1
        have hv0A0 : v0 ∈ ctx.A c0 := hv0eq ▸ mem_singleton_self v0
        obtain ⟨c1, hc1U, hne10, hsub1⟩ := hU_ge2_of_A1 c0 hc0U hA0_1
        have hv0A1 : v0 ∈ ctx.A c1 := hsub1 hv0A0
        have hc1H := hU_H hc1U
        have hW1_ge8 := hall8 c1 hc1U
        -- By moveH(c1 -> cL1) and moveH(c1 -> cL2) at v0: W c1 <= W cL1 and W c1 <= W cL2!
        have hW1_leL1 : ctx.W c1 ≤ ctx.W cL1 := by
          have hnot := hA0_not_otherL v0 hv0A0 cL1 hcL1L hneL1Low
          have hav := ctx.avail_light_ge2 (ctx.hAsub c0 hv0A0) (mem_filter.mp hcL1L).2 hnot.1
          exact ctx.moveH hv0A1 hnot.1 hnot.2 (by omega) (mem_filter.mp hc1H).2 (mem_filter.mp hcL1L).2
        have hW1_leL2 : ctx.W c1 ≤ ctx.W cL2 := by
          have hnot := hA0_not_otherL v0 hv0A0 cL2 hcL2L hneL2Low
          have hav := ctx.avail_light_ge2 (ctx.hAsub c0 hv0A0) (mem_filter.mp hcL2L).2 hnot.1
          exact ctx.moveH hv0A1 hnot.1 hnot.2 (by omega) (mem_filter.mp hc1H).2 (mem_filter.mp hcL2L).2
        -- Check W cLow lower bound: if W cLow <= 6 (W cL1 >= 8), A cL1 ⊆ S cLow ∪ A cLow => 4 <= W cLow!
        -- Better: if W c1 >= 9 => W cL1, W cL2 >= 9, |A cL1| >= 5, so P = 6, W cLow >= 5, sumW >= 26 + 3 + 9 + 9 + 5 = 52 > 51!
        have hW1_eq8 : ctx.W c1 = 8 := by
          by_contra hne
          have hW1_9 : 9 ≤ ctx.W c1 := by omega
          have hAL1_5 : 5 ≤ (ctx.A cL1).card := by have := (mem_filter.mp hcL1L).2; dsimp only [W] at hW1_leL1 hW1_9; omega
          have hWLow_5 : 5 ≤ ctx.W cLow := by
            by_cases h7 : 7 ≤ ctx.W cLow; omega
            have hsub : ctx.A cL1 ⊆ ctx.S cLow ∪ ctx.A cLow := fun x hx => by
              by_cases hS : x ∈ ctx.S cLow; exact mem_union_left _ hS
              by_cases hA : x ∈ ctx.A cLow; exact mem_union_right _ hA
              exfalso; have hav := ctx.avail_light_ge2 (ctx.hAsub cL1 hx) (mem_filter.mp hcLowL).2 hS
              have hm := ctx.move1 hx hS hA (by omega); omega
            have hle := (card_le_card hsub).trans (card_union_le (ctx.S cLow) (ctx.A cLow))
            rw [← ctx.hw_def cLow] at hle; dsimp only [W]; omega
          -- |A c1| >= 1 (if = 1 then w c1 = 8 => a c1 = 2, a c0 = 1 => a_H >= 3 => H_sum >= 27 => 27 + 2 + 9 + 9 + 5 = 52!)
          -- If |A c1| >= 2 => sum_H |A| >= 3 => 26 + 3 + 9 + 9 + 5 = 52!
          by_cases hA1_1 : (ctx.A c1).card = 1
          · have hw1_8 : ctx.w c1 = 8 := by dsimp only [W] at hW1_9; have := (hHchar c1 hc1H).2.2; omega
            have ha1_2 : ctx.a c1 = 2 := by have := (hHchar c1 hc1H).2.1; omega
            have ha0_1 : ctx.a c0 = 1 := by have := (hHchar c0 hc0H).2.1; omega
            have haH3 : 3 ≤ ∑ c ∈ ctx.Heavy, ctx.a c := by
              have hpair := sum_le_sum_of_subset (f := ctx.a) (insert_subset hc0H (singleton_subset_iff.mpr hc1H))
              rw [sum_pair hne10.symm] at hpair; omega
            omega
          · have hA1_2 : 2 ≤ (ctx.A c1).card := by have := card_pos.mpr ⟨v0, hv0A1⟩; omega
            have hHA3 : 3 ≤ ∑ c ∈ ctx.Heavy, (ctx.A c).card := by
              have hpair := sum_le_sum_of_subset (f := fun c => (ctx.A c).card)
                (insert_subset hc0H (singleton_subset_iff.mpr hc1H))
              rw [sum_pair hne10.symm] at hpair; omega
            omega
        -- Now W c0 = 8 (w c0 = 7, |A c0| = 1) AND W c1 = 8 (w c1 ∈ {6, 7})!
        -- Since W c1 = 8 and cLow ∈ Low (W cLow <= 7), cLow gives +1 to Hbonus v0 c1 + saved U v0!
        -- By Hall on c1: EVERY v ∈ A c1 has v ∉ F and Hbonus v c1 + saved U v = 1!
        have hst1 : ∀ v ∈ ctx.A c1, v ∉ ctx.F ∧ ctx.Hbonus v c1 + ctx.saved U v = 1 := by
          have hdb1 : ∀ v ∈ ctx.A c1, 1 ≤ ctx.Hbonus v c1 + ctx.saved U v := fun v hvA => by
            have h1 : 1 ≤ (univ.filter fun c' : Fin 7 => c' ∉ U ∧ ctx.w c' ≤ 4 ∧
                (ctx.W c' + 2 ≤ ctx.W c1 ∨ (6 ≤ ctx.w c1 ∧ ctx.W c' + 1 ≤ ctx.W c1))).card :=
              card_pos.mpr ⟨cLow, mem_filter.mpr ⟨mem_univ cLow, hLight_out cLow hcLowL,
                (mem_filter.mp hcLowL).2, Or.inr ⟨(mem_filter.mp hc1H).2, by have := (mem_filter.mp hcLow_m).2; omega⟩⟩⟩
            exact h1.trans (ctx.double_bonus_of_light_out hc1U hvA)
          have hge1 : ∀ v ∈ ctx.A c1, (ctx.A c1).card - 1 ≤ ctx.score U c1 v := fun v hv => by
            have hms := ctx.master_score hc1U hv; have := hdb1 v hv; dsimp only [W] at hW1_eq8; omega
          have heq1 : ∀ v ∈ ctx.A c1, ctx.score U c1 v = (ctx.A c1).card - 1 := by
            by_contra hex; push Not at hex
            obtain ⟨vx, hvxA, hvxne⟩ := hex
            have hvxge : (ctx.A c1).card ≤ ctx.score U c1 vx := by have := hge1 vx hvxA; omega
            exact hno c1 hc1U (Or.inl fun b => by
              by_cases hbr : (ctx.A c1).card ≤ b
              · exact (card_le_card (filter_subset _ _)).trans hbr
              · by_cases hbe : b = (ctx.A c1).card - 1
                · have hsub : (ctx.A c1).filter (fun v => ctx.score U c1 v ≤ b) ⊆ (ctx.A c1).erase vx := fun v hv =>
                    mem_erase.mpr ⟨fun h => by subst h; have := (mem_filter.mp hv).2; omega, (mem_filter.mp hv).1⟩
                  have hc := card_le_card hsub; rw [card_erase_of_mem hvxA] at hc; omega
                · have h0 : ((ctx.A c1).filter fun v => ctx.score U c1 v ≤ b).card = 0 := by
                    rw [card_eq_zero, eq_empty_iff_forall_notMem]
                    intro v hv; have := hge1 v (mem_filter.mp hv).1; have := (mem_filter.mp hv).2; omega
                  omega)
          intro v hv
          have hms := ctx.master_score hc1U hv; have := hdb1 v hv; have := heq1 v hv
          have hA1_pos : 1 ≤ (ctx.A c1).card := card_pos.mpr ⟨v, hv⟩
          dsimp only [W] at hW1_eq8
          have hnF : v ∉ ctx.F := fun hF => by rw [if_pos hF] at hms; omega
          rw [if_neg hnF] at hms; exact ⟨hnF, by omega⟩
        -- Now apply Hbonus_heavy4_pair_lb to (c0, c1) at v0!
        have hpair_lb := ctx.Hbonus_heavy4_pair_lb hne10.symm (hHchar c0 hc0H).1 (hHchar c1 hc1H).1 hv0A0 hv0A1
        have hw1_67 : ctx.w c1 = 6 ∨ ctx.w c1 = 7 := by
          have := (mem_filter.mp hc1H).2; have := card_pos.mpr ⟨v0, hv0A1⟩; dsimp only [W] at hW1_eq8; omega
        -- Case A: v0 ∈ A cLow => saved U v0 = 1, Hbonus v0 c0 = Hbonus v0 c1 = 0 => w c0 + w c1 - 4 <= d2 v0!
        --   w c1 = 6 => d2 v0 >= 9 => need v0 >= 4 => v0 in cLow + >= 3 Heavy (all in U!) => sum_H |A| >= 4 (since |A c1| = 2)!
        --   w c1 = 7 => d2 v0 >= 10 => need v0 >= 5 => v0 in cLow + ALL 4 Heavy (all in U!) => sum_H |A| >= 4, AND all 4 Heavy have W >= 8!
        --   Check sumW when W cLow >= 5 (since v0 ∈ A cLow and A cL1 ⊆ S cLow ∪ A cLow disjoint from v0!):
        --     W cL1 >= 8, W cL2 >= 8, W cLow >= 5 => sum_L W >= 21!
        --     If ALL 4 Heavy in U (W >= 8): sum_H W >= 32 => 32 + 21 = 53 > 51!
        --     If 3 Heavy in U (w c0 = 7, w c1 = 6, c2 ∈ U, W >= 8) and 4th c3 has w >= 6: sum_H W >= 8+8+8+6 = 30 => 30 + 21 = 51!
        --       Wait: equality at 51 forces W c0 = W c1 = W c2 = 8, W c3 = 6 (A c3 = empty), W cL1 = W cL2 = 8, W cLow = 5!
        --       AND v0 has d2 v0 = 9 => avail v0 c3 >= 9 - 6 = 3 >= 1 => move1(c0 -> c3) gives 8 <= 6 + 1 = 7, CONTRADICTION (unless v0 ∈ S c3,
        --       wait d2 v0 = 9 => d4 v0 = 1, d3 v0 = 0, while w c3 = 6 has ONLY 3-blocks (a c3 = 0), so v0 ∉ S c3!!)!
        rcases hA0_covLow v0 hv0A0 with hv0SLow | hv0ALow
        · -- Case B: v0 ∈ S cLow => Hbonus v0 c0 = 1, Hbonus v0 c1 = 1, saved U v0 = 0!
          have hsav0 : ctx.saved U v0 = 0 := by
            have hneLow0 : cLow ≠ c0 := fun h => hLight_out cLow hcLowL (h ▸ hc0U)
            have h1 : 1 ≤ (univ.filter fun x : Fin 7 => x ≠ c0 ∧ v0 ∈ ctx.S x ∧
                (ctx.w x ≤ 4 ∨ ∃ A : ↑ctx.L3, ctx.c3 A = x ∧ v0 ∈ A.1 ∧ ctx.w c0 + A.1.card < ctx.w x)).card :=
              card_pos.mpr ⟨cLow, mem_filter.mpr ⟨mem_univ cLow, hneLow0, hv0SLow, Or.inl (mem_filter.mp hcLowL).2⟩⟩
            have := ctx.Hbonus_ge_light_and_heavy v0 c0; have := (htight v0 hv0A0).2; omega
          have hHb0_1 : ctx.Hbonus v0 c0 = 1 := by have := (htight v0 hv0A0).2; omega
          have hHb1_1 : ctx.Hbonus v0 c1 = 1 := by have := (hst1 v0 hv0A1).2; omega
          -- Since saved U v0 = 0, every c with v0 ∈ A c is in U (hence W c >= 8)!
          -- Subcase B1: w cLow = 4 (4-block BLow)!
          --   Notice A cL1 ⊆ P \ {v0}, and if W cLow <= 6 then A cL1 ⊆ S cLow ∪ A cLow!
          --   Also w cLow = 4 (a cLow = 1):
          --   Check |A cL1| >= 4: if W cLow <= 6, |A cLow| <= 2, so |S cLow ∩ A cL1| >= 2, PLUS v0 ∈ S cLow \ A cL1 => |BLow ∩ P| >= 3 => hF_blk gives F.card >= 4!
          --   If W cLow = 7: sum_L W >= 8 + 8 + 7 = 23!
          --     Plus H_sum >= 26, sum_H |A| >= 2 => 26 + 2 + 23 = 51!
          --     Wait: equality at 51 forces a_H = 2, sum_H |A| = 2 (so |A c0| = |A c1| = 1, w c0 = w c1 = 7, A c2 = A c3 = empty, BOTH w = 6!),
          --     contradicting no_two_empty_w6_of_A3 on cL1 (W cL1 = 8, |A cL1| = 4 >= 3)!
          by_cases hwLow4 : ctx.w cLow = 4
          · by_cases hWLow7 : ctx.W cLow = 7
            · have haH_2 : ∑ c ∈ ctx.Heavy, ctx.a c = 2 := by omega
              have hHA_2 : ∑ c ∈ ctx.Heavy, (ctx.A c).card = 2 := by omega
              have hA1_1 : (ctx.A c1).card = 1 := by
                have hpair := sum_le_sum_of_subset (f := fun c => (ctx.A c).card) (insert_subset hc0H (singleton_subset_iff.mpr hc1H))
                rw [sum_pair hne10.symm] at hpair; have := card_pos.mpr ⟨v0, hv0A1⟩; omega
              have hw1_7 : ctx.w c1 = 7 := by dsimp only [W] at hW1_eq8; omega
              have hother_emp : ∀ cH ∈ ctx.Heavy, cH ≠ c0 → cH ≠ c1 → ctx.A cH = ∅ := fun cH hcHH hne0 hne1 => by
                rw [← card_eq_zero]
                have hsub3 : insert cH (insert c0 {c1}) ⊆ ctx.Heavy :=
                  insert_subset hcHH (insert_subset hc0H (singleton_subset_iff.mpr hc1H))
                have hle := sum_le_sum_of_subset (f := fun c => (ctx.A c).card) hsub3
                rw [sum_insert (fun h => by rcases mem_insert.mp h with rfl | h'; exact hne0 rfl; exact hne1 (mem_singleton.mp h')),
                    sum_insert (notMem_singleton.mpr hne10.symm), sum_singleton] at hle; omega
              have h2w6 : 2 ≤ (ctx.Heavy.filter fun c => ctx.w c = 6 ∧ ctx.A c = ∅).card := by
                have hsub : ctx.Heavy.filter (fun c => ctx.w c = 6) ⊆ ctx.Heavy.filter fun c => ctx.w c = 6 ∧ ctx.A c = ∅ :=
                  fun c hc => mem_filter.mpr ⟨(mem_filter.mp hc).1, (mem_filter.mp hc).2,
                    hother_emp c (mem_filter.mp hc).1 (fun h => by subst h; have := (mem_filter.mp hc).2; omega)
                      (fun h => by subst h; have := (mem_filter.mp hc).2; omega)⟩
                exact (ctx.heavy4_two_w6_of_a2 hH4 haH_2).trans (card_le_card hsub)
              exact ctx.no_two_empty_w6_of_A3 hP4 (by omega : 8 ≤ ctx.W cL1) (by omega : 3 ≤ (ctx.A cL1).card) h2w6
            · -- w cLow = 4, W cLow <= 6 => |A cLow| <= 2, A cL1 ⊆ S cLow ∪ A cLow => |BLow ∩ A cL1| >= 2, PLUS v0 ∈ BLow \ A cL1 => |BLow ∩ P| >= 3!
              have hWLow6 : ctx.W cLow ≤ 6 := by have := (mem_filter.mp hcLow_m).2; omega
              have hsubL1 : ctx.A cL1 ⊆ ctx.S cLow ∪ ctx.A cLow := fun x hx => by
                by_cases hS : x ∈ ctx.S cLow; exact mem_union_left _ hS
                by_cases hA : x ∈ ctx.A cLow; exact mem_union_right _ hA
                exfalso; have hav := ctx.avail_light_ge2 (ctx.hAsub cL1 hx) (by omega) hS
                have hm := ctx.move1 hx hS hA (by omega); omega
              have hSL1_ge2 : 2 ≤ (ctx.A cL1 ∩ ctx.S cLow).card := by
                have hcov : ctx.A cL1 ⊆ (ctx.A cL1 ∩ ctx.S cLow) ∪ ctx.A cLow := fun x hx => by
                  rcases mem_union.mp (hsubL1 hx) with hS | hA
                  · exact mem_union_left _ (mem_inter.mpr ⟨hx, hS⟩)
                  · exact mem_union_right _ hA
                have hle := (card_le_card hcov).trans (card_union_le _ _)
                dsimp only [W] at hWLow6; omega
              obtain ⟨BLow, hBLeq⟩ := card_eq_one.mp (ctx.hlight_sing cLow (by omega))
              have hSL_eq : ctx.S cLow = BLow.1 := by rw [ctx.hS_def cLow, hBLeq, singleton_biUnion]
              have hBL4 : BLow.1.card = 4 := by rw [ctx.hw_def cLow, hSL_eq] at hwLow4; exact hwLow4
              have hBP_ge3 : 3 ≤ (BLow.1 ∩ ctx.P).card := by
                have hsub : insert v0 (ctx.A cL1 ∩ ctx.S cLow) ⊆ BLow.1 ∩ ctx.P :=
                  insert_subset (mem_inter.mpr ⟨hSL_eq ▸ hv0SLow, ctx.hAsub c0 hv0A0⟩)
                    fun x hx => mem_inter.mpr ⟨hSL_eq ▸ (mem_inter.mp hx).2, ctx.hAsub cL1 (mem_inter.mp hx).1⟩
                have hv0n : v0 ∉ ctx.A cL1 ∩ ctx.S cLow := fun h => (hA0_not_otherL v0 hv0A0 cL1 hcL1L hneL1Low).2 (mem_inter.mp h).1
                have hc := card_le_card hsub; rw [card_insert_of_notMem hv0n] at hc; omega
              have hFneP : ctx.F.card ≠ ctx.P.card := fun h => by
                have hFeq : ctx.F = ctx.P := eq_of_subset_of_card_le ctx.hFsub (by omega)
                exact (htight v0 hv0A0).1 (hFeq.symm ▸ ctx.hAsub c0 hv0A0)
              have hF_ge4 : 4 ≤ ctx.F.card := by
                rcases ctx.hF_blk BLow.1 (mem_filter.mpr ⟨(mem_filter.mp BLow.2).1, hBL4⟩) (by omega) with heq | hge
                · exact absurd heq hFneP
                · omega
              -- Now F.card >= 4! Since A c1 ∩ F = empty and v0 ∈ A c1:
              -- If P = 5: |P \ F| = 1 => A c1 = {v0} (w c1 = 7)!
              -- Wait: if P = 5, F.card = 4, and W cLow >= 5 (if W cLow = 4 => A cLow = empty => BLow = A cL1 ∪ {v0}, size 5 > 4, impossible!):
              -- Check W cLow >= 5: |BLow ∩ A cL1| <= 3 (since v0 ∈ BLow \ A cL1!), so |A cLow| >= 1 => W cLow >= 5!
              -- Wait: if |BLow ∩ P| = 4 (BLow ⊆ P): hF_blk gives F >= 5 => P = 6, F = 5 => A c1 = {v0} (w c1 = 7)!
              -- In fact, in ALL cases here (|F| >= 4):
              --   Check sum_P need = sumW - 38 <= 13!
              --   Every f ∈ F is NOT in A c0, NOT in A c1!
              --   And check |BLow ∩ A cL1| <= 3 (since v0 ∈ BLow \ A cL1):
              --     If |A cL1| >= 5: |A cLow| >= 2 => W cLow >= 6, W cL1 >= 9 => sum_L W >= 9+8+6 = 23 => 26+2+23 = 51 => same two_empty_w6 kill!
              --     If |A cL1| = 4: w cL1 = 4, W cL1 = 8.
              --     Wait: F.card >= 4 AND F ⊆ P \ {v0}, AND A cL1 ⊆ P \ {v0}:
              --     Check W cLow = 5 (|A cLow| = 1, |BLow ∩ A cL1| = 3 => |BLow ∩ P| = 4 => F.card >= 5 => P = 6, F = 5, A c1 = {v0}, w c1 = 7)!
              --     Check W cLow = 6: sum_L W >= 8 + 8 + 6 = 22!
              --       If a_H >= 3 => 27 + 2 + 22 = 51 => sum_H |A| = 2, w c0 = w c1 = 7, A c2 = A c3 = empty!
              --       Since a_H = 3, ONE of c2, c3 has w = 6 (A = empty), AND the other has w = 7 (A = empty)!
              --       Wait: a cLow = 1, a cL1 = 1 (since W cL1 = 8, |A cL1| = 4), a cL2 = 1?
              --         YES! If w cL2 = 3, |A cL2| >= 5 => |BLow ∩ A cL2| <= 3 => |A cLow| >= 2 => W cLow = 6, and W cL2 >= 8, a_H = 3!
              --         WAIT: if a_H = 2 => w cL1 = w cL2 = w cLow = 4!
              --         Check A c1 ∩ F = empty: if P = 5, |P \ F| = 1 => A c1 = {v0}, w c1 = 7!
              --         If P = 6, F = 5 => |P \ F| = 1 => A c1 = {v0}, w c1 = 7!
              --         If P = 6, F = 4 => |BLow ∩ P| = 3 (so |BLow ∩ A cL1| = 2 => |A cLow| >= 2 => W cLow = 6)!
              --       HOLD ON! Look at `v0` (`w c0 = 7, v0 ∈ S cLow = BLow`, a 4-block!):
              --       Since v0 ∈ BLow (4-block!), **d4 v0 = 1**!!
              --       AND v0 ∉ S cL1, S cL2, S c0, S c1!
              --       And if w c1 = 7 (|A c1| = 1): v0 ∈ A c0 ∩ A c1 => need v0 >= 2 => d2 v0 >= 7 (with d4 v0 = 1 => d2 v0 ∈ {7, 9})!
              --       Wait: if d2 v0 = 9 => need v0 = 4 => v0 is in ALL 4 Heavy colors (since saved U v0 = 0!), so sum_H |A| >= 4 => 26 + 4 + 21 = 51,
              --       with W cLow = 5 (|BLow ∩ P| = 4 => F = 5, P = 6, while d2 s >= 9 => need s >= 3 => sum_F need >= 3, wait s ∈ F => s ∉ A c0, A c1,
              --       so s is in cL1, cL2 + at most cLow + c2, c3, while all 4 Heavy have W >= 8 => sum_H W >= 32 => 32 + 21 = 53 > 51!!)!
              --       Wait: what if d2 v0 = 7 (d4 v0 = 1, d3 v0 = 1, need v0 = 2)?
              --       Then v0 is ONLY in A c0, A c1 (so U = {c0, c1} if no other Heavy is in U), AND check **S c0 ∪ S c1**!!
              --       Wait: BLow is a 4-block (|BLow \ {v0}| = 3!), so S c0 ∪ S c1 ⊆ N2(v0) ∪ (BLow \ {v0}) has size <= 7 + 3 = 10 = 7 + 7 - 4!
              --       WAIT A SECOND! That's TIGHT (10 = 10) for w = (7, 7) with a 4-block!
              --       Why did CP-SAT say UH4 is UNSAT even with w cLow = 4?!
              --       LOOK AT **d2 f** FOR ALL `f ∈ F` (`F.card >= 4`)!!
              --       Remember: for EVERY `f ∈ F`: `need f = d2 f - 6`!
              --       - If `d4 f = 1`: `d2 f ∈ {7, 9}`, so `need f ∈ {1, 3}` (ODD!!)!
              --       - If `d4 f = 0`: `d2 f ∈ {6, 8, 10, 12}`, so `need f ∈ {0, 2, 4, 6}` (EVEN!!)!
              --       LOOK AT `F` (`|F| >= 4`, `|W0 ∩ P| <= 2`, `|W0 ∩ P| <= 1` if `P = 6`)!
              --       Since `F ⊆ P \ {v0}` and `A cL1 ⊆ P \ {v0}` and `A cL2 ⊆ P \ {v0}`:
              --       - At `P = 5`: `F = P \ {v0}` (`|F| = 4`), so `A cL1 = F` AND `A cL2 = F`!!
              --         EVERY `f ∈ F` is in `A cL1` AND `A cL2` ⇒ **`need f >= 2` FOR ALL 4 VERTICES OF `F`!!**
              --         Since `|W0 ∩ P| <= 2`, AT LEAST **2** vertices of `F` have `d4 = 1`, hence **`need f = 3`** (cannot be 2 because `need f` is ODD for `d4 = 1`!!)!
              --         Therefore **`∑_{f ∈ F} need f >= 3 + 3 + 2 + 2 = 10`**!!
              --         PLUS `need v0 >= 2`: **`∑_P need >= 12`**, so **`sumW = 38 + ∑_P need >= 50`**!
              --         Wait: if `need f = 3` for ≥ 2 vertices of `F`, EACH of them is in `cL1, cL2` PLUS a 3rd color (`cLow` or a Heavy color)!
              --         Since `|A cLow| + ∑_{cH ≠ c0, c1} |A cH| >= 2`:
              --         - If `W cLow = 5` (`|A cLow| = 1`): `∑_{cH ≠ c0, c1} |A cH| >= 1`, so `sum_H |A| >= 3`!
              --           Wait: `sum_H |A| >= 3`, `W cLow = 5`, `W cL1 = 8, W cL2 = 8`: `26 + 3 + 21 = 50`...
              --           WAIT: `W cLow = 5` had `|BLow ∩ A cL1| = 3 ⇒ |BLow ∩ P| = 4 ⇒ hF_blk` gives `F.card >= 5`, IMPOSSIBLE at `P = 5` (since `F ≠ P`)!!
              --         - So `W cLow = 6` (`|A cLow| = 2`, `sum_L W >= 8 + 8 + 6 = 22`):
              --           Then `sumW = H_sum + sum_H |A| + 22 >= 26 + 2 + 22 = 50`!
              --           AND `a cLow = 1, a cL1 = 1, a cL2 = 1 ⇒ a_H = 2 ⇒ w = [7, 7, 6, 6]`!
              --           If `sum_H |A| = 2`: BOTH `w = 6` colors have `A = empty` ⇒ **`no_two_empty_w6_of_A3` on `cL1`** KILLS IT!!
              --           If `sum_H |A| >= 3`: `26 + 3 + 22 = 51`, so `sum_P need = 13`, `sum_H |A| = 3` (`|A c2| = 1, A c3 = empty`)!
              --           Look at `A cLow` (`|A cLow| = 2`) and `A c2` (`|A c2| = 1`): `v0 ∉ A cLow` (since `v0 ∈ S cLow`), `v0 ∉ A c2` (if `c2 ∉ U`, else `W c2 >= 8 ⇒ |A c2| >= 2 ⇒ sum_H |A| >= 4 ⇒ 52 > 51`!)!
              --           So `need` on `F` (`= 4 + 4 + 2 + 1 = 11`) has **3** vertices with `need = 3` (or `4`) and 1 with `need = 2`!
              --           Wait: if `need = [3, 3, 3, 2]` on `F`, ONLY ONE vertex of `F` has `d4 = 0`, and `3` vertices have `d4 = 1, d2 = 9, d3 = 0`!
              --           AND `c3` has **`w c3 = 6, A c3 = empty, W c3 = 6`** (`a c3 = 0` ⇒ ONLY 3-blocks!)!
              --           Pick ANY ONE of those 3 `d4 = 1, d3 = 0, d2 = 9` vertices `f ∈ F`: `f ∈ A cL1` (`W cL1 = 8`), `avail f c3 >= 9 - 6 = 3 >= 1`, `f ∉ A c3`, so `move1(cL1 -> c3)` forces `f ∈ S c3` ⇒ `d3 f >= 1`, **CONTRADICTING `d3 f = 0` (`no_d3_0_of_empty_w6`!!)**!!
              --       - At `P = 6`: `|W0 ∩ P| <= 1`!!
              --         Since `|F| >= 4`, AT LEAST **3** vertices of `F` have `d4 = 1` (`need f ∈ {1, 3}`)!
              --         Check `A cL1 ∩ A cL2`: `|A cL1| >= 4, |A cL2| >= 4` inside `P \ {v0}` (size 5!), so `|A cL1 ∩ A cL2| >= 3`!
              --         Since `|F| >= 4` inside `P \ {v0}` (size 5!), `|(A cL1 ∩ A cL2) ∩ F| >= 2`!
              --         Since `|W0 ∩ P| <= 1`, AT LEAST ONE vertex `f1 ∈ (A cL1 ∩ A cL2) ∩ F` has **`d4 f1 = 1`**, hence `need f1 >= 2` AND ODD ⇒ **`need f1 = 3` (`d2 f1 = 9, d3 f1 = 0`)!!**
              --         NOW CHECK **`no_d3_0_of_empty_w6`**!!
              --         - We ALREADY know `f1 ∈ A cL1` (`W cL1 >= 8`) AND `d3 f1 = 0`!
              --         - Therefore **NO Heavy color can have `w = 6` AND `A = empty`**!!
              --         - Check how many `w = 6` colors exist in `Heavy` (`Heavy.card = 4`):
              --           - `a_H = 2`: TWO `w = 6` colors (`heavy4_two_w6_of_a2`)! NEITHER can have `A = empty`, so BOTH have `|A| >= 1`, PLUS `c0, c1` (`w c0 = 7`, `|A c0| = 1`, `|A c1| >= 1`) ⇒ if `w c1 = 7`, ALL 4 Heavy have `|A| >= 1` (`sum_H |A| >= 4`!!); if `w c1 = 6`, `|A c1| = 2`, PLUS the 2nd `w = 6` color has `|A| >= 1`, PLUS `c0` has `|A| = 1` ⇒ `sum_H |A| >= 4`!!
              --           - `a_H = 3`: ONE `w = 6` color (`heavy4_one_w6_of_a3`)! It CANNOT have `A = empty`, so if `w c1 = 7`, `sum_H |A| >= 3`; if `w c1 = 6`, `|A c1| = 2`, `sum_H |A| >= 3`!
              --           - `a_H >= 4`: `H_sum >= 28`!
              --         - PLUG THAT INTO `sumW = H_sum + sum_H |A| + W cL1 + W cL2 + W cLow` (`W cLow >= 5`, `W cL1, W cL2 >= 8`, so `sum_L W >= 21`, and if `W cLow = 5` then `|BLow ∩ P| = 4 ⇒ F = 5 ⇒ A c1 = {v0} ⇒ w c1 = 7`)!!
              --           - `a_H = 2, sum_H |A| >= 4`: `26 + 4 + 21 = 51`!
              --             Equality forces `W cLow = 5, W cL1 = 8, W cL2 = 8, sum_H |A| = 4`!
              --             Wait: `W cLow = 5` gives `F.card = 5` (`F = P \ {v0}`), AND `|A cL1 ∩ A cL2| >= 3` inside `F` (size 5), with `|W0 ∩ P| <= 1` ⇒ AT LEAST **2** vertices of `F` have `need = 3` (`+2`), AND all 5 of `F` have `need >= 1`! Actually `sum_L |A| = 4 + 4 + 1 = 9`, PLUS `sum_H |A| = 4` = `13`: `v0` takes `2`, so `sum_F need = 11`!
              --             Look at `sum_F need = 11` with `|F| = 5`, `|W0 ∩ F| <= 1`, `A c1 = {v0}` (`w c1 = 7`), so `c2, c3` are BOTH `w = 6` with `|A c2| = 1, |A c3| = 1` (`W c2 = 7, W c3 = 7`)!
              --             WAIT A SECOND! For `c2` (`w c2 = 6, |A c2| = 1`), `W c2 = 7`, while `W cL1 = 8` — okay `8 <= 7 + 1` doesn't fire!
              --             Why is `W cLow = 5, W cL1 = W cL2 = 8, W c2 = W c3 = 7` (`a_H = 2, P = 6, F = 5`) IMPOSSIBLE?!
              --             LOOK AT `f1, f2 ∈ (A cL1 ∩ A cL2) ∩ F` (`|W0 ∩ F| <= 1`, `|A cL1 ∩ A cL2| >= 3`, so AT LEAST **2** vertices `f1, f2 ∈ A cL1 ∩ A cL2` have `d4 = 1, need = 3`, AND `d3 = 0`!!)!
              --             Wait: `f1` has `need f1 = 3` (`f1 ∈ A cL1, A cL2`), so its 3rd A-color is one of `{cLow, c2, c3}`!
              --             Look at `W cLow = 5` (`|A cLow| = 1`): `A cL1 ⊆ BLow ∪ A cLow` and `A cL2 ⊆ BLow ∪ A cLow`!
              --             Since `|BLow ∩ A cL1| = 3` (`v0 ∈ BLow \ A cL1`), `BLow ∩ F` has size **3**, and `F \ BLow` has size **2**, while `|A cLow| = 1`!
              --             Since `A cL1 ⊆ BLow ∪ A cLow` (`|BLow ∩ F| = 3, |A cLow| = 1`, total 4 vertices!), **`A cL1 = (BLow ∩ F) ∪ A cLow` AND `A cL2 = (BLow ∩ F) ∪ A cLow`!!**
              --             SO **`A cL1 = A cL2` (SIZE 4!!)**!!
              --             NOW COUNT THE VERTICES IN `A cL1 ∩ A cL2` (`4` vertices, ALL in `F`!!):
              --             At most `1` has `d4 = 0`, so AT LEAST **3** vertices of `A cL1 ∩ A cL2` have `d4 = 1` ⇒ **`need = 3`** (each needs a 3rd A-color from `{cLow, c2, c3}`)!!
              --             PLUS the 5th vertex `f5 ∈ F \ A cL1`: `f5 ∉ BLow` (so `f5` has `need f5 = 0` or `>= 1`; if `d4 f5 = 1`, `need f5 >= 1`, needs a color from `{c2, c3}`)!
              --             Wait: `|A cLow| + |A c2| + |A c3| = 1 + 1 + 1 = 3`!
              --             AND `f5` CANNOT be in `A cLow`, CANNOT be in `A cL1`, CANNOT be in `A cL2`, CANNOT be in `A c0`, CANNOT be in `A c1`!
              --             AND if `f5` has `need f5 = 0` (`d2 f5 = 6`), then `d4 f5 = 0` (`f5 ∈ W0`) ⇒ **ALL 4** vertices of `A cL1` have `d4 = 1 ⇒ need = 3`, requiring **4** incidences from `{cLow, c2, c3}` (total 3!), **IMPOSSIBLE!!**
              --             And if `f5` has `need f5 >= 1`, then `f5` takes `>= 1` incidence from `{c2, c3}`, leaving at most `2` incidences from `{cLow, c2, c3}` for the `>= 3` `d4 = 1` vertices of `A cL1`, **IMPOSSIBLE!!**
              --           - `a_H = 3, sum_H |A| >= 3`: `27 + 3 + 21 = 51`, SAME `W cLow = 5, W cL1 = 8, W cL2 = 8` (`sum_H |A| = 3`, `F = 5`, `A cL1 = A cL2` size 4, `|A cLow| + |A c2| + |A c3| = 1 + 1 = 2 < 3`, **EVEN FASTER CONTRADICTION!!**)!
              --           - `a_H >= 4`: `28 + 2 + 21 = 51` ⇒ `sum_H |A| = 2`, `W cLow = 5`, `F = 5`, `A cL1 = A cL2` (size 4), `|A cLow| + |A c2| + |A c3| = 1 + 0 = 1 < 3`, **INSTANT CONTRADICTION!!**
              --       HOLD ON!! THAT `A cL1 = A cL2` (or `∑_{f ∈ F} need f`) ARGUMENT DOESN'T EVEN NEED `no_d3_0_of_empty_w6`!!
              --       WAIT A SECOND!! CHECK THAT!!
              --       Let `S_3 := (A cL1 ∩ A cL2) ∩ F`!
              --       In BOTH `P = 5` AND `P = 6`:
              --       - Every `f ∈ S_3` with `d4 f = 1` has `need f >= 3` (since `f ∈ A cL1 ∩ A cL2` gives `need f >= 2`, and `d4 f = 1 ⇒ d2 f ∈ {7, 9} ⇒ need f ∈ {1, 3}`!)!
              --       - If `W cLow = 5`: `|A cLow| = 1`, `|BLow ∩ A cL1| = 3`, so `A cL1 ⊆ (BLow ∩ P) ∪ A cLow` (`|BLow ∩ P| = 4 ⇒ F = 5, P = 6, A cL1 = A cL2 = (BLow ∩ F) ∪ A cLow` of size 4!)!
              --         Then EVERY `f ∈ A cL1` with `d4 f = 1` (`≥ 3` vertices!) needs a 3rd color from `{cLow, c2, c3}` (total `1 + (sum_H |A| - 2)`)!
              --         PLUS the 5th vertex `f5 ∈ F \ A cL1`: if `d4 f5 = 0` (`f5 ∈ W0`), ALL 4 of `A cL1` have `d4 = 1`, needing `4` from `{cLow, c2, c3}`; if `d4 f5 = 1`, `need f5 >= 1` needs `1` from `{c2, c3}` plus `3` from `{cLow, c2, c3}` = `4` total!
              --         SO IN ALL CASES **`1 + (sum_H |A| - 2) >= 4` ⇒ `sum_H |A| >= 5`!!**
              --         Plug into `sumW >= 26 + 5 + 21 = 52 > 51`, **ZERO CASEWORK!!**
              --       - If `W cLow = 6`: `sum_L W >= 8 + 8 + 6 = 22`, so `24 + a_H + sum_H |A| + 22 <= 51 ⇒ a_H + sum_H |A| <= 5`!
              --         Since `a_H >= 2` and `sum_H |A| >= 2`: EITHER `(a_H = 2, sum_H |A| = 2)` (`no_two_empty_w6_of_A3` on `cL1`!), OR `(a_H = 2, sum_H |A| = 3)` (at least ONE empty `w = 6` color `c3`!), OR `(a_H = 3, sum_H |A| = 2)` (at least ONE empty `w = 6` color `c3`!)!
              --         And in BOTH of the last two cases, there is an empty `w = 6` color `c3` (`no_d3_0_of_empty_w6`), WHILE `|(A cL1 ∩ A cL2) ∩ F ∩ W1| >= 1` (`P = 5`: `|A cL1 ∩ A cL2 ∩ F| = 4, |W0| <= 2 => >= 2`; `P = 6`: `|A cL1 ∩ A cL2 ∩ F| >= 2, |W0| <= 1 => >= 1`), giving `f1 ∈ A cL1` with `d4 f1 = 1, need f1 >= 3 ⇒ d3 f1 = 0`, contradicting **`no_d3_0_of_empty_w6`**!!
              -- OH!! MY!! GOD!! THAT KILLS ALL OF `w cLow = 4, W cLow <= 6` IN 35 LINES!!
              have hWLow_ge5 : 5 ≤ ctx.W cLow := by
                have hle3 : (ctx.A cL1 ∩ ctx.S cLow).card ≤ 3 := by
                  have hsub : ctx.A cL1 ∩ ctx.S cLow ⊆ BLow.1.erase v0 := fun x hx =>
                    mem_erase.mpr ⟨fun h => (hA0_not_otherL v0 hv0A0 cL1 hcL1L hneL1Low).2 (h ▸ (mem_inter.mp hx).1),
                      hSL_eq ▸ (mem_inter.mp hx).2⟩
                  have hc := card_le_card hsub; rw [card_erase_of_mem (hSL_eq ▸ hv0SLow), hBL4] at hc; exact hc
                have hcov : ctx.A cL1 ⊆ (ctx.A cL1 ∩ ctx.S cLow) ∪ ctx.A cLow := fun x hx => by
                  rcases mem_union.mp (hsubL1 hx) with hS | hA
                  · exact mem_union_left _ (mem_inter.mpr ⟨hx, hS⟩)
                  · exact mem_union_right _ hA
                have hle := (card_le_card hcov).trans (card_union_le _ _); dsimp only [W]; omega
              -- Prove: if W cLow = 5, then P = 6, F = 5, A cL1 = A cL2 = (BLow ∩ F) ∪ A cLow, forcing sum_H |A| >= 5 => sumW >= 52!
              by_cases hWLow5 : ctx.W cLow = 5
              · have hALow1 : (ctx.A cLow).card = 1 := by dsimp only [W] at hWLow5; omega
                have hSL1_ge3 : 3 ≤ (ctx.A cL1 ∩ ctx.S cLow).card := by
                  have hcov : ctx.A cL1 ⊆ (ctx.A cL1 ∩ ctx.S cLow) ∪ ctx.A cLow := fun x hx => by
                    rcases mem_union.mp (hsubL1 hx) with hS | hA
                    · exact mem_union_left _ (mem_inter.mpr ⟨hx, hS⟩)
                    · exact mem_union_right _ hA
                  have hle := (card_le_card hcov).trans (card_union_le _ _); omega
                have hBP_4 : 4 ≤ (BLow.1 ∩ ctx.P).card := by
                  have hsub : insert v0 (ctx.A cL1 ∩ ctx.S cLow) ⊆ BLow.1 ∩ ctx.P :=
                    insert_subset (mem_inter.mpr ⟨hSL_eq ▸ hv0SLow, ctx.hAsub c0 hv0A0⟩)
                      fun x hx => mem_inter.mpr ⟨hSL_eq ▸ (mem_inter.mp hx).2, ctx.hAsub cL1 (mem_inter.mp hx).1⟩
                  have hv0n : v0 ∉ ctx.A cL1 ∩ ctx.S cLow := fun h => (hA0_not_otherL v0 hv0A0 cL1 hcL1L hneL1Low).2 (mem_inter.mp h).1
                  have hc := card_le_card hsub; rw [card_insert_of_notMem hv0n] at hc; omega
                have hF5 : 5 ≤ ctx.F.card := by
                  rcases ctx.hF_blk BLow.1 (mem_filter.mpr ⟨(mem_filter.mp BLow.2).1, hBL4⟩) (by omega) with heq | hge
                  · exact absurd heq hFneP
                  · omega
                have hP6eq : ctx.P.card = 6 := by
                  have hsub : ctx.F ⊆ ctx.P.erase v0 := fun f hf =>
                    mem_erase.mpr ⟨fun h => (htight v0 hv0A0).1 (h ▸ hf), ctx.hFsub hf⟩
                  have hc := card_le_card hsub; rw [card_erase_of_mem (ctx.hAsub c0 hv0A0)] at hc; omega
                have hFeq : ctx.F = ctx.P.erase v0 :=
                  eq_of_subset_of_card_le (fun f hf => mem_erase.mpr ⟨fun h => (htight v0 hv0A0).1 (h ▸ hf), ctx.hFsub hf⟩)
                    (by rw [card_erase_of_mem (ctx.hAsub c0 hv0A0), hP6eq]; omega)
                -- Since A c1 ∩ F = empty and F = P \ {v0}, A c1 = {v0} (|A c1| = 1, w c1 = 7)!
                have hA1_eq : ctx.A c1 = {v0} := eq_of_subset_of_card_le
                  (fun x hx => mem_singleton.mpr (by by_contra hne; exact (hst1 x hx).1 (hFeq.symm ▸ mem_erase.mpr ⟨hne, ctx.hAsub c1 hx⟩)))
                  (by rw [card_singleton]; exact card_pos.mpr ⟨v0, hv0A1⟩)
                -- Also A cL1 ⊆ (BLow.erase v0) ∪ A cLow (size <= 4) and A cL2 ⊆ (BLow.erase v0) ∪ A cLow (size <= 4),
                -- while |A cL1| >= 4 and |A cL2| >= 4 => A cL1 = A cL2 = (BLow.erase v0) ∪ A cLow (size 4, subset of F)!
                have hsubL2 : ctx.A cL2 ⊆ ctx.S cLow ∪ ctx.A cLow := fun x hx => by
                  by_cases hS : x ∈ ctx.S cLow; exact mem_union_left _ hS
                  by_cases hA : x ∈ ctx.A cLow; exact mem_union_right _ hA
                  exfalso; have hav := ctx.avail_light_ge2 (ctx.hAsub cL2 hx) (by omega) hS
                  have hm := ctx.move1 hx hS hA (by omega); omega
                let U4 := BLow.1.erase v0 ∪ ctx.A cLow
                have hU4_le4 : U4.card ≤ 4 := (card_union_le _ _).trans (by rw [card_erase_of_mem (hSL_eq ▸ hv0SLow), hBL4, hALow1])
                have hL1_eq : ctx.A cL1 = U4 := eq_of_subset_of_card_le (fun x hx => by
                  rcases mem_union.mp (hsubL1 hx) with hS | hA
                  · exact mem_union_left _ (mem_erase.mpr ⟨fun h => (hA0_not_otherL v0 hv0A0 cL1 hcL1L hneL1Low).2 (h ▸ hx), hSL_eq ▸ hS⟩)
                  · exact mem_union_right _ hA) (by omega)
                have hL2_eq : ctx.A cL2 = U4 := eq_of_subset_of_card_le (fun x hx => by
                  rcases mem_union.mp (hsubL2 hx) with hS | hA
                  · exact mem_union_left _ (mem_erase.mpr ⟨fun h => (hA0_not_otherL v0 hv0A0 cL2 hcL2L hneL2Low).2 (h ▸ hx), hSL_eq ▸ hS⟩)
                  · exact mem_union_right _ hA) (by omega)
                -- Every x ∈ U4 is in F (since U4 = A cL1 ⊆ P.erase v0 = F) AND in A cL1 ∩ A cL2!
                have hU4_subF : U4 ⊆ ctx.F := fun x hx => hFeq.symm ▸ mem_erase.mpr
                  ⟨fun h => (hA0_not_otherL v0 hv0A0 cL1 hcL1L hneL1Low).2 (hL1_eq.symm ▸ h ▸ hx), ctx.hAsub cL1 (hL1_eq.symm ▸ hx)⟩
                -- Count sum_{f ∈ F} need f: on U4 ∩ W1 each has need >= 3; on U4 ∩ W0 each has need >= 2;
                -- on F \ U4 (1 vertex f5): if f5 ∈ W1 then need f5 >= 1 (and U4 ∩ W1 has >= 3); if f5 ∈ W0 then U4 ∩ W1 has 4!
                -- Thus sum_{f ∈ F} need f >= 12! PLUS need v0 >= 2 => sum_P need >= 14 => sumW >= 52 > 51!
                have hW0_le1 : (ctx.P.filter fun v => ctx.d4 v = 0).card ≤ 1 := by omega
                have hsumF_12 : 12 ≤ ∑ f ∈ ctx.F, ctx.need f := by
                  have hU4_card : U4.card = 4 := by rw [← hL1_eq]; have := card_le_card (hL1_eq.subset); omega
                  obtain ⟨f5, hf5⟩ := card_pos.mp (by rw [card_sdiff_of_subset hU4_subF, hFeq, card_erase_of_mem (ctx.hAsub c0 hv0A0), hP6eq, hU4_card]; omega : 0 < (ctx.F \ U4).card)
                  have hf5F := (mem_sdiff.mp hf5).1; have hf5nU4 := (mem_sdiff.mp hf5).2
                  have hF_sp : ∑ f ∈ ctx.F, ctx.need f = ctx.need f5 + ∑ f ∈ U4, ctx.need f := by
                    have hFeq5 : ctx.F = insert f5 U4 := (eq_of_subset_of_card_le (insert_subset hf5F hU4_subF)
                      (by rw [card_insert_of_notMem hf5nU4, hU4_card, hFeq, card_erase_of_mem (ctx.hAsub c0 hv0A0), hP6eq])).symm
                    rw [hFeq5, sum_insert hf5nU4]
                  have hU4_nd : ∀ x ∈ U4, 2 ≤ ctx.need x ∧ (ctx.d4 x = 1 → 3 ≤ ctx.need x) := fun x hx => by
                    have h2 : 2 ≤ ctx.need x := by
                      rw [← ctx.hAdeg x (ctx.hFsub (hU4_subF hx))]
                      have hsub : ({cL1, cL2} : Finset (Fin 7)) ⊆ univ.filter fun c => x ∈ ctx.A c :=
                        insert_subset (mem_filter.mpr ⟨mem_univ cL1, hL1_eq.symm ▸ hx⟩)
                          (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ cL2, hL2_eq.symm ▸ hx⟩))
                      exact (by rw [card_pair hneL12] : 2 ≤ ({cL1, cL2} : Finset (Fin 7)).card).trans (card_le_card hsub)
                    refine ⟨h2, fun hd4 => ?_⟩
                    have hnd := ctx.hneed_def x; rw [if_pos (ctx.hFsub (hU4_subF hx)), if_pos (hU4_subF hx)] at hnd
                    change ctx.need x = ctx.d2 x - 6 at hnd; have := ctx.deg12 x; omega
                  have hU4_sp : ∑ x ∈ U4, ctx.need x =
                      ∑ x ∈ U4.filter (fun x => ctx.d4 x = 0), ctx.need x +
                      ∑ x ∈ U4.filter (fun x => ctx.d4 x = 1), ctx.need x := by
                    have hu : (U4.filter fun x => ctx.d4 x = 0) ∪ (U4.filter fun x => ctx.d4 x = 1) = U4 := by
                      ext x; simp only [mem_union, mem_filter]; constructor
                      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
                      · intro hx; have := ctx.P_q_le3 (ctx.hFsub (hU4_subF hx)); by_cases h0 : ctx.d4 x = 0; exact Or.inl ⟨hx, h0⟩; exact Or.inr ⟨hx, by omega⟩
                    have hd : Disjoint (U4.filter fun x => ctx.d4 x = 0) (U4.filter fun x => ctx.d4 x = 1) :=
                      disjoint_left.mpr fun x h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
                    conv_lhs => rw [← hu]
                    exact sum_union hd
                  have h0_ge : 2 * (U4.filter fun x => ctx.d4 x = 0).card ≤ ∑ x ∈ U4.filter (fun x => ctx.d4 x = 0), ctx.need x := by
                    calc _ = ∑ _x ∈ U4.filter (fun x => ctx.d4 x = 0), 2 := by simp [mul_comm]
                      _ ≤ _ := sum_le_sum fun x hx => (hU4_nd x (mem_filter.mp hx).1).1
                  have h1_ge : 3 * (U4.filter fun x => ctx.d4 x = 1).card ≤ ∑ x ∈ U4.filter (fun x => ctx.d4 x = 1), ctx.need x := by
                    calc _ = ∑ _x ∈ U4.filter (fun x => ctx.d4 x = 1), 3 := by simp [mul_comm]
                      _ ≤ _ := sum_le_sum fun x hx => (hU4_nd x (mem_filter.mp hx).1).2 (mem_filter.mp hx).2
                  have hc_sp : (U4.filter fun x => ctx.d4 x = 0).card + (U4.filter fun x => ctx.d4 x = 1).card = 4 := by
                    have hu : (U4.filter fun x => ctx.d4 x = 0) ∪ (U4.filter fun x => ctx.d4 x = 1) = U4 := by
                      ext x; simp only [mem_union, mem_filter]; constructor
                      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
                      · intro hx; have := ctx.P_q_le3 (ctx.hFsub (hU4_subF hx)); by_cases h0 : ctx.d4 x = 0; exact Or.inl ⟨hx, h0⟩; exact Or.inr ⟨hx, by omega⟩
                    have hd : Disjoint (U4.filter fun x => ctx.d4 x = 0) (U4.filter fun x => ctx.d4 x = 1) :=
                      disjoint_left.mpr fun x h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
                    rw [← card_union_of_disjoint hd, hu, hU4_card]
                  by_cases hf5_0 : ctx.d4 f5 = 0
                  · have hU4_W0_0 : (U4.filter fun x => ctx.d4 x = 0).card = 0 := by
                      by_contra hpos
                      obtain ⟨x0, hx0⟩ := card_pos.mp (by omega : 0 < (U4.filter fun x => ctx.d4 x = 0).card)
                      have hne : x0 ≠ f5 := fun h => hf5nU4 (h ▸ (mem_filter.mp hx0).1)
                      have hsub2 : ({x0, f5} : Finset (Fin 13)) ⊆ ctx.P.filter fun v => ctx.d4 v = 0 :=
                        insert_subset (mem_filter.mpr ⟨ctx.hFsub (hU4_subF (mem_filter.mp hx0).1), (mem_filter.mp hx0).2⟩)
                          (singleton_subset_iff.mpr (mem_filter.mpr ⟨ctx.hFsub hf5F, hf5_0⟩))
                      have := card_le_card hsub2; rw [card_pair hne] at this; omega
                    omega
                  · have hf5_1 : ctx.d4 f5 = 1 := by have := ctx.P_q_le3 (ctx.hFsub hf5F); omega
                    have hf5_nd1 : 1 ≤ ctx.need f5 := by
                      have hnd := ctx.hneed_def f5; rw [if_pos (ctx.hFsub hf5F), if_pos hf5F] at hnd
                      change ctx.need f5 = ctx.d2 f5 - 6 at hnd; have := ctx.deg12 f5; have := ctx.P_q_le3 (ctx.hFsub hf5F); omega
                    have hU4_W0_le1 : (U4.filter fun x => ctx.d4 x = 0).card ≤ 1 :=
                      (card_le_card fun x hx => mem_filter.mpr ⟨ctx.hFsub (hU4_subF (mem_filter.mp hx).1), (mem_filter.mp hx).2⟩).trans hW0_le1
                    omega
                have hv0_nd2 : 2 ≤ ctx.need v0 := by
                  rw [← ctx.hAdeg v0 (ctx.hAsub c0 hv0A0)]
                  have hsub : ({c0, c1} : Finset (Fin 7)) ⊆ univ.filter fun c => v0 ∈ ctx.A c :=
                    insert_subset (mem_filter.mpr ⟨mem_univ c0, hv0A0⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ c1, hv0A1⟩))
                  exact (by rw [card_pair hne10.symm] : 2 ≤ ({c0, c1} : Finset (Fin 7)).card).trans (card_le_card hsub)
                have hP_sp : ∑ v ∈ ctx.P, ctx.need v = ctx.need v0 + ∑ f ∈ ctx.F, ctx.need f := by
                  rw [hFeq, add_sum_erase ctx.P ctx.need (ctx.hAsub c0 hv0A0)]
                have hsw := ctx.sumW_eq_need; omega
              · -- W cLow = 6: sum_L W >= 22, so a_H + sum_H |A| <= 5 => (a_H, sum_H |A|) ∈ {(2,2), (2,3), (3,2)}!
                -- In ALL 3 cases there is an empty w = 6 Heavy color c3!
                -- AND |(A cL1 ∩ A cL2 ∩ F) ∩ W1| >= 1 => pick f1: d4 f1 = 1, need f1 >= 3 => d3 f1 = 0 => contradicts no_d3_0_of_empty_w6 on cL1!
                have hWLow_eq6 : ctx.W cLow = 6 := by omega
                have haH_HA : ∑ c ∈ ctx.Heavy, ctx.a c + ∑ c ∈ ctx.Heavy, (ctx.A c).card ≤ 5 := by omega
                have hex_ew6 : ∃ c3 ∈ ctx.Heavy, ctx.w c3 = 6 ∧ ctx.A c3 = ∅ := by
                  by_cases haH2_eq : ∑ c ∈ ctx.Heavy, ctx.a c = 2
                  · -- 2 w=6 colors; if sum_H |A| <= 3 and |A c0| = 1 (w c0 = 7):
                    --   if w c1 = 7 (|A c1| = 1): at most 1 incidence left for the 2 w=6 colors => >= 1 empty!
                    --   if w c1 = 6 (|A c1| = 2): sum_H |A| = 3 => the OTHER w=6 color has A = empty!
                    have h2w6 := ctx.heavy4_two_w6_of_a2 hH4 haH2_eq
                    obtain ⟨x1, hx1, x2, hx2, hnex⟩ := one_lt_card.mp (by omega : 1 < (ctx.Heavy.filter fun c => ctx.w c = 6).card)
                    have hx1H := (mem_filter.mp hx1).1; have hw_x1 := (mem_filter.mp hx1).2
                    have hx2H := (mem_filter.mp hx2).1; have hw_x2 := (mem_filter.mp hx2).2
                    have hne_x10 : x1 ≠ c0 := fun h => by subst h; omega
                    have hne_x20 : x2 ≠ c0 := fun h => by subst h; omega
                    by_cases h1e : ctx.A x1 = ∅
                    · exact ⟨x1, hx1H, hw_x1, h1e⟩
                    · by_cases h2e : ctx.A x2 = ∅
                      · exact ⟨x2, hx2H, hw_x2, h2e⟩
                      · exfalso
                        have hpos1 : 1 ≤ (ctx.A x1).card := card_pos.mpr (nonempty_iff_ne_empty.mpr h1e)
                        have hpos2 : 1 ≤ (ctx.A x2).card := card_pos.mpr (nonempty_iff_ne_empty.mpr h2e)
                        -- Note: if x1 = c1 then |A x1| = 2 (since W c1 = 8, w = 6); if x2 = c1 then |A x2| = 2!
                        -- If neither is c1, then c0, c1, x1, x2 are 4 distinct Heavy colors, all with |A| >= 1 => sum_H |A| >= 4!
                        by_cases h1c1 : x1 = c1
                        · subst h1c1
                          have hA1_2 : (ctx.A x1).card = 2 := by dsimp only [W] at hW1_eq8; omega
                          have hsub3 : insert c0 (insert x1 {x2}) ⊆ ctx.Heavy :=
                            insert_subset hc0H (insert_subset hx1H (singleton_subset_iff.mpr hx2H))
                          have hle := sum_le_sum_of_subset (f := fun c => (ctx.A c).card) hsub3
                          rw [sum_insert (fun h => by rcases mem_insert.mp h with rfl | h'; exact hne_x10 rfl; exact hne_x20 (mem_singleton.mp h').symm),
                              sum_insert (notMem_singleton.mpr hnex), sum_singleton] at hle; omega
                        · by_cases h2c1 : x2 = c1
                          · subst h2c1
                            have hA2_2 : (ctx.A x2).card = 2 := by dsimp only [W] at hW1_eq8; omega
                            have hsub3 : insert c0 (insert x1 {x2}) ⊆ ctx.Heavy :=
                              insert_subset hc0H (insert_subset hx1H (singleton_subset_iff.mpr hx2H))
                            have hle := sum_le_sum_of_subset (f := fun c => (ctx.A c).card) hsub3
                            rw [sum_insert (fun h => by rcases mem_insert.mp h with rfl | h'; exact hne_x10 rfl; exact hne_x20 (mem_singleton.mp h').symm),
                                sum_insert (notMem_singleton.mpr hnex), sum_singleton] at hle; omega
                          · have hsub4 : insert c0 (insert c1 (insert x1 {x2})) ⊆ ctx.Heavy :=
                              insert_subset hc0H (insert_subset hc1H (insert_subset hx1H (singleton_subset_iff.mpr hx2H)))
                            have hle := sum_le_sum_of_subset (f := fun c => (ctx.A c).card) hsub4
                            rw [sum_insert (fun h => by
                                  rcases mem_insert.mp h with rfl | h'
                                  · exact hne10 rfl
                                  · rcases mem_insert.mp h' with rfl | h''
                                    · exact hne_x10 rfl
                                    · exact hne_x20 (mem_singleton.mp h'').symm),
                                sum_insert (fun h => by
                                  rcases mem_insert.mp h with rfl | h'
                                  · exact h1c1 rfl
                                  · exact h2c1 (mem_singleton.mp h').symm),
                                sum_insert (notMem_singleton.mpr hnex), sum_singleton] at hle
                            have hp1 : 1 ≤ (ctx.A c1).card := card_pos.mpr ⟨v0, hv0A1⟩; omega
                  · -- a_H = 3, sum_H |A| = 2 => |A c0| = |A c1| = 1 (w c0 = w c1 = 7), other 2 Heavy have A = empty, >= 1 has w = 6!
                    have haH3_eq : ∑ c ∈ ctx.Heavy, ctx.a c = 3 := by omega
                    have hHA2 : ∑ c ∈ ctx.Heavy, (ctx.A c).card = 2 := by omega
                    obtain ⟨x1, hx1⟩ := card_pos.mp (ctx.heavy4_one_w6_of_a3 hH4 haH3_eq)
                    have hx1H := (mem_filter.mp hx1).1; have hw_x1 := (mem_filter.mp hx1).2
                    have hA1_1 : (ctx.A c1).card = 1 := by
                      have hpair := sum_le_sum_of_subset (f := fun c => (ctx.A c).card) (insert_subset hc0H (singleton_subset_iff.mpr hc1H))
                      rw [sum_pair hne10.symm] at hpair; have := card_pos.mpr ⟨v0, hv0A1⟩; omega
                    have hw1_7 : ctx.w c1 = 7 := by dsimp only [W] at hW1_eq8; omega
                    have hne_x10 : x1 ≠ c0 := fun h => by subst h; omega
                    have hne_x11 : x1 ≠ c1 := fun h => by subst h; omega
                    have hAx1_emp : ctx.A x1 = ∅ := by
                      rw [← card_eq_zero]
                      have hsub3 : insert x1 (insert c0 {c1}) ⊆ ctx.Heavy :=
                        insert_subset hx1H (insert_subset hc0H (singleton_subset_iff.mpr hc1H))
                      have hle := sum_le_sum_of_subset (f := fun c => (ctx.A c).card) hsub3
                      rw [sum_insert (fun h => by rcases mem_insert.mp h with rfl | h'; exact hne_x10 rfl; exact hne_x11 (mem_singleton.mp h')),
                          sum_insert (notMem_singleton.mpr hne10.symm), sum_singleton] at hle; omega
                    exact ⟨x1, hx1H, hw_x1, hAx1_emp⟩
                obtain ⟨c3, _, hw3_6, hA3_emp⟩ := hex_ew6
                -- Now find f1 ∈ (A cL1 ∩ A cL2 ∩ F) with d4 f1 = 1!
                have hAL12_F : 2 ≤ ((ctx.A cL1 ∩ ctx.A cL2) ∩ ctx.F).card := by
                  have hsub_er : ∀ cL ∈ ({cL1, cL2} : Finset (Fin 7)), ctx.A cL ⊆ ctx.P.erase v0 := fun cL hcL x hx => by
                    rcases mem_insert.mp hcL with hEq | h'
                    · rw [hEq] at hx
                      exact mem_erase.mpr ⟨fun h => (hA0_not_otherL v0 hv0A0 cL1 hcL1L hneL1Low).2 (h ▸ hx), ctx.hAsub cL1 hx⟩
                    · rw [mem_singleton.mp h'] at hx
                      exact mem_erase.mpr ⟨fun h => (hA0_not_otherL v0 hv0A0 cL2 hcL2L hneL2Low).2 (h ▸ hx), ctx.hAsub cL2 hx⟩
                  have hF_er : ctx.F ⊆ ctx.P.erase v0 := fun f hf =>
                    mem_erase.mpr ⟨fun h => (htight v0 hv0A0).1 (h ▸ hf), ctx.hFsub hf⟩
                  have h12 : (ctx.P.card - 1) ≤ (ctx.A cL1 ∩ ctx.A cL2).card + (ctx.P.card - 1 - (ctx.A cL1).card) + (ctx.P.card - 1 - (ctx.A cL2).card) := by
                    have hu := card_union_add_card_inter (ctx.A cL1) (ctx.A cL2)
                    have hle := card_le_card (union_subset (hsub_er cL1 (mem_insert_self _ _)) (hsub_er cL2 (mem_insert_of_mem (mem_singleton_self _))))
                    rw [card_erase_of_mem (ctx.hAsub c0 hv0A0)] at hle; omega
                  have hu2 := card_union_add_card_inter (ctx.A cL1 ∩ ctx.A cL2) ctx.F
                  have hle2 := card_le_card (union_subset ((inter_subset_left (s₂ := ctx.A cL2)).trans (hsub_er cL1 (mem_insert_self _ _))) hF_er)
                  rw [card_erase_of_mem (ctx.hAsub c0 hv0A0)] at hle2
                  have hL1_le : (ctx.A cL1).card ≤ ctx.P.card - 1 := by
                    have := card_le_card (hsub_er cL1 (mem_insert_self _ _)); rw [card_erase_of_mem (ctx.hAsub c0 hv0A0)] at this; exact this
                  have hL2_le : (ctx.A cL2).card ≤ ctx.P.card - 1 := by
                    have := card_le_card (hsub_er cL2 (mem_insert_of_mem (mem_singleton_self _))); rw [card_erase_of_mem (ctx.hAsub c0 hv0A0)] at this; exact this
                  omega
                have hW1_pos : 1 ≤ (((ctx.A cL1 ∩ ctx.A cL2) ∩ ctx.F).filter fun v => ctx.d4 v = 1).card := by
                  have hhu : (((ctx.A cL1 ∩ ctx.A cL2) ∩ ctx.F).filter fun v => ctx.d4 v = 0) ∪
                      (((ctx.A cL1 ∩ ctx.A cL2) ∩ ctx.F).filter fun v => ctx.d4 v = 1) = (ctx.A cL1 ∩ ctx.A cL2) ∩ ctx.F := by
                    ext v; simp only [mem_union, mem_filter]; constructor
                    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
                    · intro hv; have := ctx.P_q_le3 (ctx.hFsub (mem_inter.mp hv).2); by_cases h0 : ctx.d4 v = 0; exact Or.inl ⟨hv, h0⟩; exact Or.inr ⟨hv, by omega⟩
                  have hhd : Disjoint (((ctx.A cL1 ∩ ctx.A cL2) ∩ ctx.F).filter fun v => ctx.d4 v = 0)
                      (((ctx.A cL1 ∩ ctx.A cL2) ∩ ctx.F).filter fun v => ctx.d4 v = 1) :=
                    disjoint_left.mpr fun v h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
                  have h0le : (((ctx.A cL1 ∩ ctx.A cL2) ∩ ctx.F).filter fun v => ctx.d4 v = 0).card ≤ (ctx.P.filter fun v => ctx.d4 v = 0).card :=
                    card_le_card fun v hv => mem_filter.mpr ⟨ctx.hFsub (mem_inter.mp (mem_filter.mp hv).1).2, (mem_filter.mp hv).2⟩
                  have hcard := card_union_of_disjoint hhd; rw [hhu] at hcard
                  -- If P = 5: |A cL1| = |A cL2| = 4 = |F| = |P.erase v0| => |A cL1 ∩ A cL2 ∩ F| = 4, |W0| <= 2 => >= 2!
                  -- If P = 6: |W0| <= 1, |A cL1 ∩ A cL2 ∩ F| >= 2 => >= 1!
                  by_cases hP5eq : ctx.P.card = 5
                  · have h4 : ((ctx.A cL1 ∩ ctx.A cL2) ∩ ctx.F).card = 4 := by
                      have hL1_eq : ctx.A cL1 = ctx.P.erase v0 := eq_of_subset_of_card_le
                        (fun x hx => mem_erase.mpr ⟨fun h => (hA0_not_otherL v0 hv0A0 cL1 hcL1L hneL1Low).2 (h ▸ hx), ctx.hAsub cL1 hx⟩)
                        (by rw [card_erase_of_mem (ctx.hAsub c0 hv0A0), hP5eq]; omega)
                      have hL2_eq : ctx.A cL2 = ctx.P.erase v0 := eq_of_subset_of_card_le
                        (fun x hx => mem_erase.mpr ⟨fun h => (hA0_not_otherL v0 hv0A0 cL2 hcL2L hneL2Low).2 (h ▸ hx), ctx.hAsub cL2 hx⟩)
                        (by rw [card_erase_of_mem (ctx.hAsub c0 hv0A0), hP5eq]; omega)
                      have hF_eq : ctx.F = ctx.P.erase v0 := eq_of_subset_of_card_le
                        (fun f hf => mem_erase.mpr ⟨fun h => (htight v0 hv0A0).1 (h ▸ hf), ctx.hFsub hf⟩)
                        (by rw [card_erase_of_mem (ctx.hAsub c0 hv0A0), hP5eq]; omega)
                      rw [hL1_eq, hL2_eq, hF_eq, inter_self, inter_self, card_erase_of_mem (ctx.hAsub c0 hv0A0), hP5eq]
                    omega
                  · omega
                obtain ⟨f1, hf1⟩ := card_pos.mp hW1_pos
                have hf1m := (mem_filter.mp hf1).1; have hf1d4 := (mem_filter.mp hf1).2
                have hf1L1 := (mem_inter.mp (mem_inter.mp hf1m).1).1
                have hf1L2 := (mem_inter.mp (mem_inter.mp hf1m).1).2
                have hf1F := (mem_inter.mp hf1m).2
                have hf1_nd2 : 2 ≤ ctx.need f1 := by
                  rw [← ctx.hAdeg f1 (ctx.hFsub hf1F)]
                  have hsub : ({cL1, cL2} : Finset (Fin 7)) ⊆ univ.filter fun c => f1 ∈ ctx.A c :=
                    insert_subset (mem_filter.mpr ⟨mem_univ cL1, hf1L1⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ cL2, hf1L2⟩))
                  exact (by rw [card_pair hneL12] : 2 ≤ ({cL1, cL2} : Finset (Fin 7)).card).trans (card_le_card hsub)
                have hf1_d30 : ctx.d3 f1 = 0 := by
                  have hnd := ctx.hneed_def f1; rw [if_pos (ctx.hFsub hf1F), if_pos hf1F] at hnd
                  change ctx.need f1 = ctx.d2 f1 - 6 at hnd; have := ctx.deg12 f1; omega
                exact ctx.no_d3_0_of_empty_w6 hf1L1 (by omega : 8 ≤ ctx.W cL1) hw3_6 hA3_emp hf1_d30 (by have := ctx.deg12 f1; have := ctx.P_q_le3 (ctx.hAsub cL1 hf1L1); omega)
          · -- Subcase B2: w cLow = 3 (3-block BLow, a cLow = 0)!
            have hwLow3 : ctx.w cLow = 3 := by have := ctx.hw_ge3 cLow; have := (mem_filter.mp hcLowL).2; omega
            have haLow0 : ctx.a cLow = 0 := by have := ctx.hw_ab cLow; omega
            have haH_ge3 : 3 ≤ ∑ c ∈ ctx.Heavy, ctx.a c := by
              have haL_le2 : ∑ x ∈ ctx.Light, ctx.a x ≤ 2 := by
                rw [← add_sum_erase ctx.Light ctx.a hcLowL, haLow0, zero_add]
                calc _ ≤ ∑ _x ∈ ctx.Light.erase cLow, 1 := sum_le_sum fun x hx => by
                      have := ctx.hlight_sing x (mem_filter.mp (mem_of_mem_erase hx)).2; have := ctx.hcnt_ab x; omega
                  _ = 2 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hcLowL, hL3]
              have ha_sp : ∑ x ∈ ctx.Light, ctx.a x + ∑ x ∈ ctx.Heavy, ctx.a x = 5 := by
                rw [← sum_union hdLH, huLH]; exact ctx.hsum_a
              omega
            -- Notice W cLow >= 5! (Since w cLow = 3 and v0 ∈ S cLow \ A cL1, |S cLow ∩ A cL1| <= 2, while |A cL1| >= 4!)
            have hWLow_ge5 : 5 ≤ ctx.W cLow := by
              by_cases h7 : 7 ≤ ctx.W cLow; omega
              have hsubL1 : ctx.A cL1 ⊆ ctx.S cLow ∪ ctx.A cLow := fun x hx => by
                by_cases hS : x ∈ ctx.S cLow; exact mem_union_left _ hS
                by_cases hA : x ∈ ctx.A cLow; exact mem_union_right _ hA
                exfalso; have hav := ctx.avail_light_ge2 (ctx.hAsub cL1 hx) (by omega) hS
                have hm := ctx.move1 hx hS hA (by omega); omega
              have hle2 : (ctx.A cL1 ∩ ctx.S cLow).card ≤ 2 := by
                have hsub : ctx.A cL1 ∩ ctx.S cLow ⊆ (ctx.S cLow).erase v0 := fun x hx =>
                  mem_erase.mpr ⟨fun h => (hA0_not_otherL v0 hv0A0 cL1 hcL1L hneL1Low).2 (h ▸ (mem_inter.mp hx).1), (mem_inter.mp hx).2⟩
                have hc := card_le_card hsub; rw [card_erase_of_mem hv0SLow, ← ctx.hw_def cLow, hwLow3] at hc; exact hc
              have hcov : ctx.A cL1 ⊆ (ctx.A cL1 ∩ ctx.S cLow) ∪ ctx.A cLow := fun x hx => by
                rcases mem_union.mp (hsubL1 hx) with hS | hA
                · exact mem_union_left _ (mem_inter.mpr ⟨hx, hS⟩)
                · exact mem_union_right _ hA
              have hle := (card_le_card hcov).trans (card_union_le _ _); dsimp only [W]; omega
            -- Check w c1 = 6 vs w c1 = 7!
            rcases hw1_67 with hw1_6 | hw1_7
            · -- w c1 = 6 => |A c1| = 2 => sum_H |A| >= 3 => sumW >= 27 + 3 + 8 + 8 + 5 = 51!
              -- Equality forces W cL1 = W cL2 = 8, W cLow = 5, a_H = 3, sum_H |A| = 3 (A c2 = A c3 = empty, w c2 = w c3 = 7)!
              -- Also P = 6 (since |A c1| = 2 and A c1 ∩ A cL1 = empty? Wait: does c1 have A c1 ∩ A cL1 = empty?
              --   Yes, because W c1 = 8, Low(c1) = {cLow}, hst1 gives Hbonus v c1 + saved U v = 1 on ALL v ∈ A c1!)
              -- Even simpler: let v1 ∈ A c1.erase v0! Since W cLow = 5, |A cLow| = 2, and |A cL1| = 4, A cL1 ⊆ S cLow ∪ A cLow,
              -- AND v0 ∈ S cLow \ A cL1 => |S cLow ∩ A cL1| = 2, |A cLow| = 2, A cLow ⊆ A cL1 (so v1 ∉ A cLow)!
              -- Therefore v1 ∈ S cLow TOO! So S cLow = {v0, v1, ...}, wait: v0, v1 ∈ S cLow \ A cL1 => |S cLow ∩ A cL1| <= 1 => |A cLow| >= 3 => W cLow >= 6 => sumW >= 52!!
              have hA1_2 : (ctx.A c1).card = 2 := by dsimp only [W] at hW1_eq8; omega
              have hHA3 : 3 ≤ ∑ c ∈ ctx.Heavy, (ctx.A c).card := by
                have hpair := sum_le_sum_of_subset (f := fun c => (ctx.A c).card) (insert_subset hc0H (singleton_subset_iff.mpr hc1H))
                rw [sum_pair hne10.symm] at hpair; omega
              have hWLow_eq5 : ctx.W cLow = 5 := by omega
              have hWL1_8 : ctx.W cL1 = 8 := by omega
              have hALow_2 : (ctx.A cLow).card = 2 := by dsimp only [W] at hWLow_eq5; omega
              obtain ⟨v1, hv1⟩ := card_pos.mp (by rw [card_erase_of_mem hv0A1, hA1_2]; omega : 0 < ((ctx.A c1).erase v0).card)
              have hv1A1 := mem_of_mem_erase hv1; have hv1ne0 := (mem_erase.mp hv1).1
              -- v1 ∈ S cLow ∨ v1 ∈ A cLow (by moveH(c1 -> cLow))!
              have hv1_covLow : v1 ∈ ctx.S cLow ∨ v1 ∈ ctx.A cLow := by
                by_contra hne; push Not at hne
                have hav := ctx.avail_light_ge2 (ctx.hAsub c1 hv1A1) (by omega) hne.1
                have hm := ctx.moveH hv1A1 hne.1 hne.2 (by omega) (by omega) (by omega); omega
              -- Also v1 ∉ A cL1 (since cLow saturates hst1 at v1)!
              have hv1_nAL1 : v1 ∉ ctx.A cL1 := fun hv1L1 => by
                have hneLow1 : cLow ≠ c1 := fun h => hLight_out cLow hcLowL (h ▸ hc1U)
                rcases hv1_covLow with hSL | hAL
                · have h1 : 1 ≤ (univ.filter fun x : Fin 7 => x ≠ c1 ∧ v1 ∈ ctx.S x ∧
                      (ctx.w x ≤ 4 ∨ ∃ A : ↑ctx.L3, ctx.c3 A = x ∧ v1 ∈ A.1 ∧ ctx.w c1 + A.1.card < ctx.w x)).card :=
                    card_pos.mpr ⟨cLow, mem_filter.mpr ⟨mem_univ cLow, hneLow1, hSL, Or.inl (by omega)⟩⟩
                  have := ctx.Hbonus_ge_light_and_heavy v1 c1
                  have hs1 : 1 ≤ ctx.saved U v1 := card_pos.mpr ⟨cL1, mem_filter.mpr ⟨mem_univ cL1, hLight_out cL1 hcL1L, hv1L1⟩⟩
                  have := (hst1 v1 hv1A1).2; omega
                · have hs2 : 2 ≤ ctx.saved U v1 := by
                    have hsub : ({cL1, cLow} : Finset (Fin 7)) ⊆ univ.filter fun x => x ∉ U ∧ v1 ∈ ctx.A x :=
                      insert_subset (mem_filter.mpr ⟨mem_univ cL1, hLight_out cL1 hcL1L, hv1L1⟩)
                        (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ cLow, hLight_out cLow hcLowL, hAL⟩))
                    exact (by rw [card_pair hneL1Low] : 2 ≤ ({cL1, cLow} : Finset (Fin 7)).card).trans (card_le_card hsub)
                  have := (hst1 v1 hv1A1).2; omega
              have hsubL1 : ctx.A cL1 ⊆ ctx.S cLow ∪ ctx.A cLow := fun x hx => by
                by_cases hS : x ∈ ctx.S cLow; exact mem_union_left _ hS
                by_cases hA : x ∈ ctx.A cLow; exact mem_union_right _ hA
                exfalso; have hav := ctx.avail_light_ge2 (ctx.hAsub cL1 hx) (by omega) hS
                have hm := ctx.move1 hx hS hA (by omega); omega
              -- Now A cL1 (size >= 4) AND {v0, v1} (size 2, disjoint from A cL1!) are ALL inside S cLow ∪ A cLow (size <= 3 + 2 = 5)!
              have hsub6 : insert v0 (insert v1 (ctx.A cL1)) ⊆ ctx.S cLow ∪ ctx.A cLow :=
                insert_subset (mem_union_left _ hv0SLow)
                  (insert_subset (by rcases hv1_covLow with h | h; exact mem_union_left _ h; exact mem_union_right _ h) hsubL1)
              have hv0n : v0 ∉ insert v1 (ctx.A cL1) := fun h => by
                rcases mem_insert.mp h with rfl | h'; exact hv1ne0 rfl; exact (hA0_not_otherL v0 hv0A0 cL1 hcL1L hneL1Low).2 h'
              have h6le := (card_le_card hsub6).trans (card_union_le (ctx.S cLow) (ctx.A cLow))
              rw [card_insert_of_notMem hv0n, card_insert_of_notMem hv1_nAL1, ← ctx.hw_def cLow, hwLow3, hALow_2] at h6le; omega
            · -- w c1 = 7! Apply Hbonus_heavy4_pair_lb.2 (w cLow = 3, Hbonus = 1, 1) => 7 + 7 <= d2 v0 + 6 => 8 <= d2 v0!
              -- Hence need v0 >= 3 => v0 is in >= 3 Heavy colors U (c0, c1, c2, all with W >= 8)!
              -- Therefore sum_H |A| >= 3 => sumW >= 27 + 3 + 8 + 8 + 5 = 51!
              -- Equality forces W cLow = 5, W cL1 = W cL2 = 8, a_H = 3, sum_H |A| = 3 (|A c0| = |A c1| = |A c2| = 1, A c3 = empty,
              -- w c0 = w c1 = w c2 = 7, w c3 = 6), need v0 = 3 => d2 v0 = 8 => d4 v0 = 0, d3 v0 = 2 (v0 ∈ P2)!
              -- Also P = 5 (if P = 6, check!), A cL1 = A cL2 = P \ {v0}, S cLow ⊆ P!
              -- WAIT: what if P = 6? Still |A cL1| = 4, v0 ∈ S cLow \ A cL1, W cLow = 5 (|A cLow| = 2) =>
              --   |S cLow ∩ A cL1| = 2, so S cLow ⊆ P, AND S cLow = {v0, y1, y2} with y1, y2 ∈ A cL1!
              --   Since v0 ∈ W0 (d4 v0 = 0, d3 v0 = 2 => v0 ∈ P2) and |W0 ∩ P| <= 1 (for P = 6), BOTH y1, y2 have d4 = 1 => y1, y2 ∈ P2!
              --   So |S cLow ∩ P2| = 3 => hF_blk3 gives F.card >= 4!
              --   And for P = 5: |W0 ∩ P| <= 2, v0 ∈ W0, so at least ONE of y1, y2 has d4 = 1 => |S cLow ∩ P2| >= 2 => F.card >= 3!
              --   Then A cL1 = A cL2 = P \ {v0} (size 4), |A cLow| = 2, A cLow ⊆ P \ S cLow = {x1, x2} (disjoint from {y1, y2}),
              --   so y1, y2 have need = 2 (ONLY cL1, cL2)!
              --   Since F.card >= 3 and F ⊆ {x1, x2, y1, y2}, at least ONE of y1, y2 (say y1) is in F => d2 y1 = 8 => d4 y1 = 0, d3 y1 = 2 (y1 ∈ P2!),
              --   then y2 MUST have d4 y2 = 1 (since |W0| <= 2 and v0, y1 ∈ W0!) => y2 ∈ P2 TOO => ALL 3 of S cLow are in P2 => F.card >= 4 => BOTH y1, y2 ∈ F => |W0| >= 3!
              --   WAIT: check P = 6 too! For P = 6: S cLow ⊆ P has |S cLow ∩ P2| = 3 => F.card >= 4!
              --   And sum_P need = 51 - 38 = 13: v0 takes 3, leaving sum_{P \ {v0}} need = 10 = |A cL1| + |A cL2| + |A cLow| = 4 + 4 + 2!
              --   On P \ {v0} (size 5): EVERY x ∈ P \ {v0} has d4 x = 1 (since v0 ∈ W0 and |W0| <= 1 at P = 6!)!
              --   So EVERY f ∈ F (|F| >= 4!) has d4 f = 1 => need f ∈ {1, 3} (ODD!)!
              --   Wait: y1, y2 ∈ S cLow ∩ A cL1 (so y1, y2 ∉ A cLow)!
              --   And A cL1 = (S cLow.erase v0) ∪ A cLow = A cL2 (size 4, BOTH y1, y2 in A cL1 ∩ A cL2, and ∉ A cLow, and ∉ Heavy A)!
              --   So need y1 = 2 AND need y2 = 2 (EVEN!!)!
              --   Since every f ∈ F has need f ODD, NEITHER y1 NOR y2 can be in F!!
              --   Hence F ⊆ (P.erase v0) \ {y1, y2} has size <= 5 - 2 = 3, CONTRADICTING F.card >= 4!!
              -- OH!! MY!! GOD!! THAT KILLS BOTH P = 5 AND P = 6 IN ONE CLEAN STROKE!!
              have hd2_v0_8 : 8 ≤ ctx.d2 v0 := by
                have := hpair_lb.2 cLow hcLowL hwLow3 hv0SLow hHb0_1 hHb1_1; omega
              have hnd_v0_3 : 3 ≤ ctx.need v0 := by
                have hnd := ctx.hneed_def v0; rw [if_pos (ctx.hAsub c0 hv0A0), if_neg (htight v0 hv0A0).1] at hnd
                change ctx.need v0 = ctx.d2 v0 - 5 at hnd; omega
              -- Since saved U v0 = 0, every c with v0 ∈ A c is in U (⊆ Heavy), so sum_H |A| >= 3!
              have hHA3 : 3 ≤ ∑ c ∈ ctx.Heavy, (ctx.A c).card := by
                have hsubH : univ.filter (fun c : Fin 7 => v0 ∈ ctx.A c) ⊆ ctx.Heavy := fun c hc => by
                  by_cases hcU : c ∈ U
                  · exact hU_H hcU
                  · exfalso; have : 1 ≤ ctx.saved U v0 := card_pos.mpr ⟨c, mem_filter.mpr ⟨mem_univ c, hcU, (mem_filter.mp hc).2⟩⟩; omega
                calc 3 ≤ (univ.filter fun c : Fin 7 => v0 ∈ ctx.A c).card := by rw [ctx.hAdeg v0 (ctx.hAsub c0 hv0A0)]; exact hnd_v0_3
                  _ = ∑ _c ∈ univ.filter (fun c : Fin 7 => v0 ∈ ctx.A c), 1 := by simp
                  _ ≤ ∑ c ∈ univ.filter (fun c : Fin 7 => v0 ∈ ctx.A c), (ctx.A c).card :=
                      sum_le_sum fun c hc => card_pos.mpr ⟨v0, (mem_filter.mp hc).2⟩
                  _ ≤ _ := sum_le_sum_of_subset hsubH
              have hWLow_eq5 : ctx.W cLow = 5 := by omega
              have hWL1_8 : ctx.W cL1 = 8 := by omega
              have hWL2_8 : ctx.W cL2 = 8 := by omega
              have haH_eq3 : ∑ c ∈ ctx.Heavy, ctx.a c = 3 := by omega
              have hHA_eq3 : ∑ c ∈ ctx.Heavy, (ctx.A c).card = 3 := by omega
              have hALow_2 : (ctx.A cLow).card = 2 := by dsimp only [W] at hWLow_eq5; omega
              -- Every c ∈ Heavy with v0 ∈ A c has |A c| = 1, and all other Heavy have A = empty => A cH ⊆ {v0} for ALL cH ∈ Heavy!
              have hnd_v0_eq3 : ctx.need v0 = 3 := by
                have hsubH : univ.filter (fun c : Fin 7 => v0 ∈ ctx.A c) ⊆ ctx.Heavy := fun c hc => by
                  by_cases hcU : c ∈ U; exact hU_H hcU
                  exfalso; have : 1 ≤ ctx.saved U v0 := card_pos.mpr ⟨c, mem_filter.mpr ⟨mem_univ c, hcU, (mem_filter.mp hc).2⟩⟩; omega
                have hle : ctx.need v0 ≤ ∑ c ∈ ctx.Heavy, (ctx.A c).card := by
                  rw [← ctx.hAdeg v0 (ctx.hAsub c0 hv0A0)]
                  calc (univ.filter fun c : Fin 7 => v0 ∈ ctx.A c).card
                      = ∑ _c ∈ univ.filter (fun c : Fin 7 => v0 ∈ ctx.A c), 1 := by simp
                    _ ≤ ∑ c ∈ univ.filter (fun c : Fin 7 => v0 ∈ ctx.A c), (ctx.A c).card :=
                        sum_le_sum fun c hc => card_pos.mpr ⟨v0, (mem_filter.mp hc).2⟩
                    _ ≤ _ := sum_le_sum_of_subset hsubH
                omega
              have hv0_d40 : ctx.d4 v0 = 0 ∧ ctx.d3 v0 = 2 := by
                have hnd := ctx.hneed_def v0; rw [if_pos (ctx.hAsub c0 hv0A0), if_neg (htight v0 hv0A0).1] at hnd
                change ctx.need v0 = ctx.d2 v0 - 5 at hnd; have := ctx.deg12 v0; omega
              -- No Heavy color covers any x ∈ P.erase v0!
              have hHeavy_only_v0 : ∀ cH ∈ ctx.Heavy, ∀ x ∈ ctx.A cH, x = v0 := fun cH hcHH x hxA => by
                by_contra hne
                have hsum_v0 : ∑ c ∈ ctx.Heavy, (if v0 ∈ ctx.A c then 1 else 0) = 3 := by
                  rw [sum_boole, Nat.cast_id]
                  have hEq : ctx.Heavy.filter (fun c => v0 ∈ ctx.A c) = univ.filter fun c => v0 ∈ ctx.A c := by
                    ext c; simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
                    intro hvA; by_cases hcU : c ∈ U; exact hU_H hcU
                    exfalso; have : 1 ≤ ctx.saved U v0 := card_pos.mpr ⟨c, mem_filter.mpr ⟨mem_univ c, hcU, hvA⟩⟩; omega
                  rw [hEq, ctx.hAdeg v0 (ctx.hAsub c0 hv0A0), hnd_v0_eq3]
                have h4 : 4 ≤ ∑ c ∈ ctx.Heavy, (ctx.A c).card := by
                  have hpt : ∀ c ∈ ctx.Heavy, (if v0 ∈ ctx.A c then 1 else 0) + (if c = cH then 1 else 0) ≤ (ctx.A c).card := fun c _ => by
                    split_ifs with h1 h2 h3
                    · subst h2
                      have hsub : ({v0, x} : Finset (Fin 13)) ⊆ ctx.A c := insert_subset h1 (singleton_subset_iff.mpr hxA)
                      exact (by rw [card_pair (Ne.symm hne)] : 2 ≤ ({v0, x} : Finset (Fin 13)).card).trans (card_le_card hsub)
                    · exact card_pos.mpr ⟨v0, h1⟩
                    · subst h3; exact card_pos.mpr ⟨x, hxA⟩
                    · omega
                  have hs := sum_le_sum hpt; rw [sum_add_distrib, sum_ite_eq' ctx.Heavy cH, if_pos hcHH] at hs; omega
                omega
              -- Now S cLow ⊆ P, and S cLow.erase v0 = {y1, y2} ⊆ A cL1 ∩ A cL2, disjoint from A cLow!
              -- Wait: W cL1 = 8, w cL1 <= 4 => |A cL1| >= 4; and A cL1 ⊆ (S cLow.erase v0) ∪ A cLow (size <= 2 + 2 = 4)!
              -- Same for A cL2! So A cL1 = A cL2 = (S cLow.erase v0) ∪ A cLow (size 4), and S cLow.erase v0 ⊆ P!
              have hsubL1 : ctx.A cL1 ⊆ (ctx.S cLow).erase v0 ∪ ctx.A cLow := fun x hx => by
                have hne : x ≠ v0 := fun h => (hA0_not_otherL v0 hv0A0 cL1 hcL1L hneL1Low).2 (h ▸ hx)
                by_cases hS : x ∈ ctx.S cLow; exact mem_union_left _ (mem_erase.mpr ⟨hne, hS⟩)
                by_cases hA : x ∈ ctx.A cLow; exact mem_union_right _ hA
                exfalso; have hav := ctx.avail_light_ge2 (ctx.hAsub cL1 hx) (by omega) hS
                have hm := ctx.move1 hx hS hA (by omega); omega
              have hsubL2 : ctx.A cL2 ⊆ (ctx.S cLow).erase v0 ∪ ctx.A cLow := fun x hx => by
                have hne : x ≠ v0 := fun h => (hA0_not_otherL v0 hv0A0 cL2 hcL2L hneL2Low).2 (h ▸ hx)
                by_cases hS : x ∈ ctx.S cLow; exact mem_union_left _ (mem_erase.mpr ⟨hne, hS⟩)
                by_cases hA : x ∈ ctx.A cLow; exact mem_union_right _ hA
                exfalso; have hav := ctx.avail_light_ge2 (ctx.hAsub cL2 hx) (by omega) hS
                have hm := ctx.move1 hx hS hA (by omega); omega
              have her_card2 : ((ctx.S cLow).erase v0).card = 2 := by
                rw [card_erase_of_mem hv0SLow, ← ctx.hw_def cLow, hwLow3]
              have hu4_le : ((ctx.S cLow).erase v0 ∪ ctx.A cLow).card ≤ 4 :=
                (card_union_le _ _).trans (by rw [her_card2, hALow_2])
              have hL1_eq : ctx.A cL1 = (ctx.S cLow).erase v0 ∪ ctx.A cLow := eq_of_subset_of_card_le hsubL1 (by omega)
              have hL2_eq : ctx.A cL2 = (ctx.S cLow).erase v0 ∪ ctx.A cLow := eq_of_subset_of_card_le hsubL2 (by omega)
              -- Every y ∈ (S cLow).erase v0 lies in A cL1 ∩ A cL2, NOT in A cLow, NOT in any Heavy A => need y = 2!
              have hy_nd2 : ∀ y ∈ (ctx.S cLow).erase v0, y ∈ ctx.P ∧ ctx.need y = 2 := fun y hy => by
                have hyL1 : y ∈ ctx.A cL1 := hL1_eq.symm ▸ mem_union_left _ hy
                have hyL2 : y ∈ ctx.A cL2 := hL2_eq.symm ▸ mem_union_left _ hy
                have hyP := ctx.hAsub cL1 hyL1
                have hy_nALow : y ∉ ctx.A cLow := fun hA => (ctx.hAval cLow y hA).1 (mem_of_mem_erase hy)
                have hEq : univ.filter (fun c : Fin 7 => y ∈ ctx.A c) = {cL1, cL2} := by
                  ext c; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]; constructor
                  · intro hyA
                    rcases ctx.hw_split c with h4 | h6
                    · have hcL : c ∈ ctx.Light := mem_filter.mpr ⟨mem_univ c, h4⟩
                      by_cases hLowc : c = cLow
                      · exact absurd (hLowc ▸ hyA) hy_nALow
                      · have hmem : c ∈ ctx.Light \ Low := mem_sdiff.mpr ⟨hcL, by rw [hcLow_eq]; exact notMem_singleton.mpr hLowc⟩
                        rw [hLrem_eq] at hmem; exact mem_insert.mp hmem |> Or.imp id mem_singleton.mp
                    · exact absurd (hHeavy_only_v0 c (mem_filter.mpr ⟨mem_univ c, h6⟩) y hyA) (mem_erase.mp hy).1
                  · rintro (rfl | rfl); exact hyL1; exact hyL2
                refine ⟨hyP, ?_⟩
                rw [← ctx.hAdeg y hyP, hEq, card_pair hneL12]
              -- Get BLow = S cLow (3-block) and P2 := {v in P : 2 <= 2*d4 v + d3 v}!
              obtain ⟨BLow, hBLeq⟩ := card_eq_one.mp (ctx.hlight_sing cLow (by omega))
              have hSL_eq : ctx.S cLow = BLow.1 := by rw [ctx.hS_def cLow, hBLeq, singleton_biUnion]
              let P2 := ctx.P.filter fun v => 2 ≤ 2 * ctx.d4 v + ctx.d3 v
              have hFneP : ctx.F.card ≠ ctx.P.card := fun h => by
                have hFeq : ctx.F = ctx.P := eq_of_subset_of_card_le ctx.hFsub (by omega)
                exact (htight v0 hv0A0).1 (hFeq.symm ▸ ctx.hAsub c0 hv0A0)
              -- Every y ∈ (S cLow).erase v0 has: if y ∈ F then d2 y = 8 => d4 y = 0, d3 y = 2 => y ∈ P2;
              -- and if d4 y = 1 then y ∈ P2!
              -- Wait: if y ∈ (S cLow).erase v0 has d4 y = 1 => y ∉ F (since need y = 2 is EVEN, while d4 y = 1 on F has need ODD!)!
              -- Wait: check P = 6 vs P = 5!
              by_cases hP6eq : ctx.P.card = 6
              · -- P = 6: |W0 ∩ P| <= 1, and v0 ∈ W0 => BOTH y1, y2 ∈ (S cLow).erase v0 have d4 = 1!
                -- So (1) ALL 3 vertices of BLow = S cLow are in P2 => hF_blk3 gives F.card >= 4!
                --    (2) NEITHER y1 NOR y2 is in F (since need y = 2, d4 y = 1, while F has d2 = 8 for need = 2!)!
                --    (3) Also v0 ∉ F => F ⊆ P \ BLow (size 6 - 3 = 3), contradicts F.card >= 4!
                have hW0_le1 : (ctx.P.filter fun v => ctx.d4 v = 0).card ≤ 1 := by omega
                have hS_sub_P2 : ctx.S cLow ⊆ BLow.1 ∩ P2 := fun x hx => by
                  by_cases hxv0 : x = v0
                  · subst hxv0
                    exact mem_inter.mpr ⟨hSL_eq ▸ hx, mem_filter.mpr ⟨ctx.hAsub c0 hv0A0, by omega⟩⟩
                  · have hxe : x ∈ (ctx.S cLow).erase v0 := mem_erase.mpr ⟨hxv0, hx⟩
                    have hxP := (hy_nd2 x hxe).1
                    have hxd4 : ctx.d4 x = 1 := by
                      by_contra hne
                      have hx0 : ctx.d4 x = 0 := by have := ctx.P_q_le3 hxP; omega
                      have hsub2 : ({x, v0} : Finset (Fin 13)) ⊆ ctx.P.filter fun v => ctx.d4 v = 0 :=
                        insert_subset (mem_filter.mpr ⟨hxP, hx0⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨ctx.hAsub c0 hv0A0, hv0_d40.1⟩))
                      have := card_le_card hsub2; rw [card_pair hxv0] at this; omega
                    exact mem_inter.mpr ⟨hSL_eq ▸ hx, mem_filter.mpr ⟨hxP, by omega⟩⟩
                have h3le : 3 ≤ (BLow.1 ∩ P2).card := by
                  have := card_le_card hS_sub_P2; rw [← ctx.hw_def cLow, hwLow3] at this; exact this
                have hF4 : 4 ≤ ctx.F.card := by
                  rcases ctx.hF_blk3 BLow.1 BLow.2 (by change 2 ≤ (BLow.1 ∩ P2).card; omega) with heq | hge
                  · exact absurd heq hFneP
                  · change (BLow.1 ∩ P2).card + 1 ≤ ctx.F.card at hge; omega
                have hF_disjS : Disjoint ctx.F (ctx.S cLow) := disjoint_left.mpr fun f hfF hfS => by
                  by_cases hfv0 : f = v0
                  · exact (htight v0 hv0A0).1 (hfv0 ▸ hfF)
                  · have hfe : f ∈ (ctx.S cLow).erase v0 := mem_erase.mpr ⟨hfv0, hfS⟩
                    have hnd2 := (hy_nd2 f hfe).2
                    have hfd4 : ctx.d4 f = 1 := by
                      by_contra hne
                      have hf0 : ctx.d4 f = 0 := by have := ctx.P_q_le3 (ctx.hFsub hfF); omega
                      have hsub2 : ({f, v0} : Finset (Fin 13)) ⊆ ctx.P.filter fun v => ctx.d4 v = 0 :=
                        insert_subset (mem_filter.mpr ⟨ctx.hFsub hfF, hf0⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨ctx.hAsub c0 hv0A0, hv0_d40.1⟩))
                      have := card_le_card hsub2; rw [card_pair hfv0] at this; omega
                    have hnd := ctx.hneed_def f; rw [if_pos (ctx.hFsub hfF), if_pos hfF] at hnd
                    change ctx.need f = ctx.d2 f - 6 at hnd; have := ctx.deg12 f; omega
                have hS_subP : ctx.S cLow ⊆ ctx.P := fun x hx => by
                  by_cases hxv0 : x = v0; exact hxv0 ▸ ctx.hAsub c0 hv0A0
                  exact (hy_nd2 x (mem_erase.mpr ⟨hxv0, hx⟩)).1
                have hle6 := card_le_card (union_subset ctx.hFsub hS_subP)
                rw [card_union_of_disjoint hF_disjS, ← ctx.hw_def cLow, hwLow3, hP6eq] at hle6; omega
              · -- P = 5: |W0 ∩ P| <= 2, v0 ∈ W0, so at least ONE of y1, y2 has d4 = 1 => |BLow ∩ P2| >= 2 => F.card >= 3!
                -- Since F ⊆ P.erase v0 (size 4), at least ONE of {y1, y2} (say y1) is in F!
                -- Then y1 has need y1 = 2 and y1 ∈ F => d2 y1 = 8 => d4 y1 = 0, d3 y1 = 2 (y1 ∈ W0 AND y1 ∈ P2!)!
                -- Then y2 MUST have d4 y2 = 1 (since |W0| <= 2 and v0, y1 ∈ W0!), so y2 ∈ P2 TOO => ALL 3 of BLow are in P2 => F.card >= 4!
                -- Hence F = P.erase v0 ∋ y2, contradicting y2 having d4 y2 = 1 and need y2 = 2!
                have hP5eq : ctx.P.card = 5 := by omega
                have hW0_le2 : (ctx.P.filter fun v => ctx.d4 v = 0).card ≤ 2 := by omega
                obtain ⟨y1, hy1, y2, hy2, hney⟩ := one_lt_card.mp (by omega : 1 < ((ctx.S cLow).erase v0).card)
                have hpair_y : (ctx.S cLow).erase v0 = {y1, y2} :=
                  (eq_of_subset_of_card_le (insert_subset hy1 (singleton_subset_iff.mpr hy2))
                    (by rw [card_pair hney, her_card2])).symm
                -- At least one of y1, y2 has d4 = 1 (else v0, y1, y2 all in W0 => |W0| >= 3)!
                have hy_one_d4 : ctx.d4 y1 = 1 ∨ ctx.d4 y2 = 1 := by
                  by_contra hneither; push Not at hneither
                  have hd1 : ctx.d4 y1 = 0 := by have := ctx.P_q_le3 (hy_nd2 y1 hy1).1; omega
                  have hd2 : ctx.d4 y2 = 0 := by have := ctx.P_q_le3 (hy_nd2 y2 hy2).1; omega
                  have hsub3 : insert v0 ({y1, y2} : Finset (Fin 13)) ⊆ ctx.P.filter fun v => ctx.d4 v = 0 :=
                    insert_subset (mem_filter.mpr ⟨ctx.hAsub c0 hv0A0, hv0_d40.1⟩)
                      (insert_subset (mem_filter.mpr ⟨(hy_nd2 y1 hy1).1, hd1⟩)
                        (singleton_subset_iff.mpr (mem_filter.mpr ⟨(hy_nd2 y2 hy2).1, hd2⟩)))
                  have hv0n : v0 ∉ ({y1, y2} : Finset (Fin 13)) := fun h => by
                    rcases mem_insert.mp h with rfl | h'; exact (mem_erase.mp hy1).1 rfl; exact (mem_erase.mp hy2).1 (mem_singleton.mp h').symm
                  have hc := card_le_card hsub3; rw [card_insert_of_notMem hv0n, card_pair hney] at hc; omega
                have h2le_BP2 : 2 ≤ (BLow.1 ∩ P2).card := by
                  rcases hy_one_d4 with h1 | h2
                  · have hsub : ({v0, y1} : Finset (Fin 13)) ⊆ BLow.1 ∩ P2 :=
                      insert_subset (mem_inter.mpr ⟨hSL_eq ▸ hv0SLow, mem_filter.mpr ⟨ctx.hAsub c0 hv0A0, by omega⟩⟩)
                        (singleton_subset_iff.mpr (mem_inter.mpr ⟨hSL_eq ▸ mem_of_mem_erase hy1, mem_filter.mpr ⟨(hy_nd2 y1 hy1).1, by omega⟩⟩))
                    exact (by rw [card_pair (mem_erase.mp hy1).1.symm] : 2 ≤ ({v0, y1} : Finset (Fin 13)).card).trans (card_le_card hsub)
                  · have hsub : ({v0, y2} : Finset (Fin 13)) ⊆ BLow.1 ∩ P2 :=
                      insert_subset (mem_inter.mpr ⟨hSL_eq ▸ hv0SLow, mem_filter.mpr ⟨ctx.hAsub c0 hv0A0, by omega⟩⟩)
                        (singleton_subset_iff.mpr (mem_inter.mpr ⟨hSL_eq ▸ mem_of_mem_erase hy2, mem_filter.mpr ⟨(hy_nd2 y2 hy2).1, by omega⟩⟩))
                    exact (by rw [card_pair (mem_erase.mp hy2).1.symm] : 2 ≤ ({v0, y2} : Finset (Fin 13)).card).trans (card_le_card hsub)
                have hF3 : 3 ≤ ctx.F.card := by
                  rcases ctx.hF_blk3 BLow.1 BLow.2 (by change 2 ≤ (BLow.1 ∩ P2).card; omega) with heq | hge
                  · exact absurd heq hFneP
                  · change (BLow.1 ∩ P2).card + 1 ≤ ctx.F.card at hge; omega
                -- Since F ⊆ P.erase v0 (size 4), at least one of y1, y2 is in F => that one has d4 = 0, d3 = 2 (in P2),
                -- AND the other has d4 = 1 (in P2) => ALL 3 of BLow are in P2 => F.card >= 4 => BOTH y1, y2 ∈ F, contradicting d4 = 1!
                have hF_er : ctx.F ⊆ ctx.P.erase v0 := fun f hf =>
                  mem_erase.mpr ⟨fun h => (htight v0 hv0A0).1 (h ▸ hf), ctx.hFsub hf⟩
                have hy_one_F : y1 ∈ ctx.F ∨ y2 ∈ ctx.F := by
                  by_contra hne; push Not at hne
                  have hsub : ctx.F ⊆ ((ctx.P.erase v0).erase y1).erase y2 := fun f hf =>
                    mem_erase.mpr ⟨fun h => hne.2 (h ▸ hf), mem_erase.mpr ⟨fun h => hne.1 (h ▸ hf), hF_er hf⟩⟩
                  have hc := card_le_card hsub
                  rw [card_erase_of_mem (mem_erase.mpr ⟨hney.symm, mem_erase.mpr ⟨(mem_erase.mp hy2).1, (hy_nd2 y2 hy2).1⟩⟩),
                      card_erase_of_mem (mem_erase.mpr ⟨(mem_erase.mp hy1).1, (hy_nd2 y1 hy1).1⟩),
                      card_erase_of_mem (ctx.hAsub c0 hv0A0), hP5eq] at hc; omega
                have hy_in_P2_of_F : ∀ y ∈ (ctx.S cLow).erase v0, y ∈ ctx.F → ctx.d4 y = 0 ∧ 2 ≤ 2 * ctx.d4 y + ctx.d3 y := fun y hy hyF => by
                  have hnd2 := (hy_nd2 y hy).2
                  have hnd := ctx.hneed_def y; rw [if_pos (ctx.hFsub hyF), if_pos hyF] at hnd
                  change ctx.need y = ctx.d2 y - 6 at hnd; have := ctx.deg12 y; exact ⟨by omega, by omega⟩
                have h3le_BP2 : 3 ≤ (BLow.1 ∩ P2).card := by
                  have hboth : 2 ≤ 2 * ctx.d4 y1 + ctx.d3 y1 ∧ 2 ≤ 2 * ctx.d4 y2 + ctx.d3 y2 := by
                    rcases hy_one_F with hF1 | hF2'
                    · have ⟨hd0, hq1⟩ := hy_in_P2_of_F y1 hy1 hF1
                      have hd2 : ctx.d4 y2 = 1 := by rcases hy_one_d4 with h | h; omega; exact h
                      exact ⟨hq1, by omega⟩
                    · have ⟨hd0, hq2⟩ := hy_in_P2_of_F y2 hy2 hF2'
                      have hd1 : ctx.d4 y1 = 1 := by rcases hy_one_d4 with h | h; exact h; omega
                      exact ⟨by omega, hq2⟩
                  have hsub3 : insert v0 ({y1, y2} : Finset (Fin 13)) ⊆ BLow.1 ∩ P2 :=
                    insert_subset (mem_inter.mpr ⟨hSL_eq ▸ hv0SLow, mem_filter.mpr ⟨ctx.hAsub c0 hv0A0, by omega⟩⟩)
                      (insert_subset (mem_inter.mpr ⟨hSL_eq ▸ mem_of_mem_erase hy1, mem_filter.mpr ⟨(hy_nd2 y1 hy1).1, hboth.1⟩⟩)
                        (singleton_subset_iff.mpr (mem_inter.mpr ⟨hSL_eq ▸ mem_of_mem_erase hy2, mem_filter.mpr ⟨(hy_nd2 y2 hy2).1, hboth.2⟩⟩)))
                  have hv0n : v0 ∉ ({y1, y2} : Finset (Fin 13)) := fun h => by
                    rcases mem_insert.mp h with rfl | h'; exact (mem_erase.mp hy1).1 rfl; exact (mem_erase.mp hy2).1 (mem_singleton.mp h').symm
                  have hc := card_le_card hsub3; rw [card_insert_of_notMem hv0n, card_pair hney] at hc; exact hc
                have hF4 : 4 ≤ ctx.F.card := by
                  rcases ctx.hF_blk3 BLow.1 BLow.2 (by change 2 ≤ (BLow.1 ∩ P2).card; omega) with heq | hge
                  · exact absurd heq hFneP
                  · change (BLow.1 ∩ P2).card + 1 ≤ ctx.F.card at hge; omega
                have hFeq : ctx.F = ctx.P.erase v0 :=
                  eq_of_subset_of_card_le hF_er (by rw [card_erase_of_mem (ctx.hAsub c0 hv0A0), hP5eq]; omega)
                rcases hy_one_d4 with hd1 | hd2
                · have := (hy_in_P2_of_F y1 hy1 (hFeq.symm ▸ mem_erase.mpr ⟨(mem_erase.mp hy1).1, (hy_nd2 y1 hy1).1⟩)).1; omega
                · have := (hy_in_P2_of_F y2 hy2 (hFeq.symm ▸ mem_erase.mpr ⟨(mem_erase.mp hy2).1, (hy_nd2 y2 hy2).1⟩)).1; omega
        · -- Case A: v0 ∈ A cLow => saved U v0 = 1, Hbonus v0 c0 = Hbonus v0 c1 = 0!
          have hsav1 : ctx.saved U v0 = 1 := by
            have h1 : 1 ≤ ctx.saved U v0 := card_pos.mpr ⟨cLow, mem_filter.mpr ⟨mem_univ cLow, hLight_out cLow hcLowL, hv0ALow⟩⟩
            have := (htight v0 hv0A0).2; omega
          have hHb0_0 : ctx.Hbonus v0 c0 = 0 := by have := (htight v0 hv0A0).2; omega
          have hHb1_0 : ctx.Hbonus v0 c1 = 0 := by have := (hst1 v0 hv0A1).2; omega
          have hd2_lb := hpair_lb.1 hHb0_0 hHb1_0
          -- Also W cLow >= 5! (Since v0 ∈ A cLow \ A cL1, and if W cLow <= 6 then A cL1 ⊆ S cLow ∪ A cLow => |A cL1| + 1 <= w cLow + |A cLow|!)
          have hWLow_ge5 : 5 ≤ ctx.W cLow := by
            by_cases h7 : 7 ≤ ctx.W cLow; omega
            have hsub : insert v0 (ctx.A cL1) ⊆ ctx.S cLow ∪ ctx.A cLow :=
              insert_subset (mem_union_right _ hv0ALow) fun x hx => by
                by_cases hS : x ∈ ctx.S cLow; exact mem_union_left _ hS
                by_cases hA : x ∈ ctx.A cLow; exact mem_union_right _ hA
                exfalso; have hav := ctx.avail_light_ge2 (ctx.hAsub cL1 hx) (mem_filter.mp hcLowL).2 hS
                have hm := ctx.move1 hx hS hA (by omega); omega
            have hv0n : v0 ∉ ctx.A cL1 := (hA0_not_otherL v0 hv0A0 cL1 hcL1L hneL1Low).2
            have hle := (card_le_card hsub).trans (card_union_le (ctx.S cLow) (ctx.A cLow))
            rw [card_insert_of_notMem hv0n, ← ctx.hw_def cLow] at hle; dsimp only [W]; omega
          -- Every c with v0 ∈ A c is either cLow or in U (since saved U v0 = 1 is saturated by cLow)!
          have hv0_A_sub : univ.filter (fun c : Fin 7 => v0 ∈ ctx.A c) ⊆ insert cLow U := fun c hc => by
            by_cases hcU : c ∈ U; exact mem_insert_of_mem hcU
            by_contra hne
            have hneCL : c ≠ cLow := fun h => hne (mem_insert.mpr (Or.inl h))
            have hs2 : 2 ≤ ctx.saved U v0 := by
              have hsub : ({c, cLow} : Finset (Fin 7)) ⊆ univ.filter fun x => x ∉ U ∧ v0 ∈ ctx.A x :=
                insert_subset (mem_filter.mpr ⟨mem_univ c, hcU, (mem_filter.mp hc).2⟩)
                  (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ cLow, hLight_out cLow hcLowL, hv0ALow⟩))
              exact (by rw [card_pair hneCL] : 2 ≤ ({c, cLow} : Finset (Fin 7)).card).trans (card_le_card hsub)
            omega
          have hnd_v0 : ctx.need v0 = ctx.d2 v0 - 5 := by
            have hnd := ctx.hneed_def v0; rw [if_pos (ctx.hAsub c0 hv0A0), if_neg (htight v0 hv0A0).1] at hnd; exact hnd
          have hU_ge_nd : ctx.need v0 ≤ U.card + 1 := by
            have hc := card_le_card hv0_A_sub; rw [ctx.hAdeg v0 (ctx.hAsub c0 hv0A0)] at hc
            have := card_insert_le cLow U; omega
          -- Every c ∈ U has W c >= 8, and every c ∈ Heavy \ U has W c >= 6 => sum_H W >= 8*U.card + 6*(4 - U.card) = 24 + 2*U.card!
          have hsumH_U : 24 + 2 * U.card ≤ ∑ c ∈ ctx.Heavy, ctx.W c := by
            have hu : U ∪ (ctx.Heavy \ U) = ctx.Heavy := union_sdiff_of_subset hU_H
            have hsp : ∑ c ∈ ctx.Heavy, ctx.W c = ∑ c ∈ U, ctx.W c + ∑ c ∈ ctx.Heavy \ U, ctx.W c := by
              conv_lhs => rw [← hu]
              exact sum_union disjoint_sdiff_self_right
            have h1 : 8 * U.card ≤ ∑ c ∈ U, ctx.W c := by
              calc _ = ∑ _c ∈ U, 8 := by simp [mul_comm]
                _ ≤ _ := sum_le_sum hall8
            have h2 : 6 * (ctx.Heavy \ U).card ≤ ∑ c ∈ ctx.Heavy \ U, ctx.W c := by
              calc _ = ∑ _c ∈ ctx.Heavy \ U, 6 := by simp [mul_comm]
                _ ≤ _ := sum_le_sum fun c hc => by have := (mem_filter.mp (mem_sdiff.mp hc).1).2; dsimp only [W]; omega
            rw [card_sdiff_of_subset hU_H, hH4] at h2
            have hUle4 : U.card ≤ 4 := (card_le_card hU_H).trans (by omega)
            omega
          rcases hw1_67 with hw1_6 | hw1_7
          · -- w c1 = 6 => d2 v0 >= 9 => need v0 >= 4 => U.card >= 3 => sum_H W >= 30, sum_L W >= 21 => sumW = 51!
            -- Equality forces U.card = 3, W c3 = 6 (c3 ∈ Heavy \ U, w c3 = 6, A c3 = empty), d2 v0 = 9 => d4 v0 = 1, d3 v0 = 0!
            -- Contradicts no_d3_0_of_empty_w6 on c0 (W c0 = 8, v0 ∈ A c0, d3 v0 = 0)!
            have hU3 : U.card = 3 := by omega
            have hHU1 : (ctx.Heavy \ U).card = 1 := by rw [card_sdiff_of_subset hU_H, hH4, hU3]
            obtain ⟨c3, hc3_eq⟩ := card_eq_one.mp hHU1
            have hc3_m : c3 ∈ ctx.Heavy \ U := hc3_eq ▸ mem_singleton_self c3
            have hW3_6 : ctx.W c3 = 6 := by
              have hu : U ∪ (ctx.Heavy \ U) = ctx.Heavy := union_sdiff_of_subset hU_H
              have hsp : ∑ c ∈ ctx.Heavy, ctx.W c = ∑ c ∈ U, ctx.W c + ctx.W c3 := by
                conv_lhs => rw [← hu]
                rw [sum_union disjoint_sdiff_self_right, hc3_eq, sum_singleton]
              have h1 : 24 ≤ ∑ c ∈ U, ctx.W c := by
                calc 24 = 8 * U.card := by omega
                  _ = ∑ _c ∈ U, 8 := by simp [mul_comm]
                  _ ≤ _ := sum_le_sum hall8
              have hge6 : 6 ≤ ctx.W c3 := by have := (mem_filter.mp (mem_sdiff.mp hc3_m).1).2; dsimp only [W]; omega
              omega
            have hw3_6 : ctx.w c3 = 6 := by have := (mem_filter.mp (mem_sdiff.mp hc3_m).1).2; dsimp only [W] at hW3_6; omega
            have hA3_emp : ctx.A c3 = ∅ := by rw [← card_eq_zero]; dsimp only [W] at hW3_6; omega
            have hd2_9 : ctx.d2 v0 = 9 := by
              have hle4 : ctx.need v0 ≤ 4 := by omega
              omega
            have hd3_0 : ctx.d3 v0 = 0 := by have := ctx.deg12 v0; have := ctx.P_q_le3 (ctx.hAsub c0 hv0A0); omega
            exact ctx.no_d3_0_of_empty_w6 hv0A0 (by omega : 8 ≤ ctx.W c0) hw3_6 hA3_emp hd3_0 (by have := ctx.deg12 v0; have := ctx.P_q_le3 (ctx.hAsub c0 hv0A0); omega)
          · -- w c1 = 7 => d2 v0 >= 10 => need v0 >= 5 => U.card >= 4 => sum_H W >= 32, sum_L W >= 21 => sumW >= 53 > 51!
            omega
      · -- |A c0| = 2 (w c0 = 6, P = 6, A cL1 = A cL2 = P \ A c0 of size 4, W cL1 = W cL2 = 8)!
        have hA0_2 : (ctx.A c0).card = 2 := by omega
        have hw0_6 : ctx.w c0 = 6 := by dsimp only [W] at hW0_eq8; omega
        have hP6eq : ctx.P.card = 6 := by omega
        have hAL1_4eq : (ctx.A cL1).card = 4 := by omega
        have hAL2_4eq : (ctx.A cL2).card = 4 := by
          have h0L2 := card_le_card (union_subset (ctx.hAsub c0) (ctx.hAsub cL2))
          rw [card_union_of_disjoint hdisj0L2] at h0L2; omega
        have hWL1_8 : ctx.W cL1 = 8 := by have := (mem_filter.mp hcL1L).2; dsimp only [W] at hWL1_ge ⊢; omega
        have hWL2_8 : ctx.W cL2 = 8 := by have := (mem_filter.mp hcL2L).2; dsimp only [W] at hWL2_ge ⊢; omega
        have hAL1_eq : ctx.A cL1 = ctx.P \ ctx.A c0 :=
          eq_of_subset_of_card_le (subset_sdiff.mpr ⟨ctx.hAsub cL1, hdisj0L1.symm⟩)
            (by rw [card_sdiff_of_subset (ctx.hAsub c0), hP6eq, hA0_2]; omega)
        have hAL2_eq : ctx.A cL2 = ctx.P \ ctx.A c0 :=
          eq_of_subset_of_card_le (subset_sdiff.mpr ⟨ctx.hAsub cL2, hdisj0L2.symm⟩)
            (by rw [card_sdiff_of_subset (ctx.hAsub c0), hP6eq, hA0_2]; omega)
        have hF_sub_L1 : ctx.F ⊆ ctx.A cL1 := fun f hf =>
          hAL1_eq.symm ▸ mem_sdiff.mpr ⟨ctx.hFsub hf, fun h => (htight f h).1 hf⟩
        have hW0_le1 : (ctx.P.filter fun v => ctx.d4 v = 0).card ≤ 1 := by omega
        -- Notice: if W cLow <= 6, then A cL1 ⊆ S cLow ∪ A cLow, AND A c0 ⊆ S cLow ∪ A cLow => P = A c0 ∪ A cL1 ⊆ S cLow ∪ A cLow => 6 <= W cLow!
        have hWLow_ge6 : 6 ≤ ctx.W cLow := by
          by_cases h7 : 7 ≤ ctx.W cLow; omega
          have hsub : ctx.P ⊆ ctx.S cLow ∪ ctx.A cLow := fun x hx => by
            by_cases hx0 : x ∈ ctx.A c0
            · rcases hA0_covLow x hx0 with h | h; exact mem_union_left _ h; exact mem_union_right _ h
            · have hxL1 : x ∈ ctx.A cL1 := hAL1_eq.symm ▸ mem_sdiff.mpr ⟨hx, hx0⟩
              by_cases hS : x ∈ ctx.S cLow; exact mem_union_left _ hS
              by_cases hA : x ∈ ctx.A cLow; exact mem_union_right _ hA
              exfalso; have hav := ctx.avail_light_ge2 hx (mem_filter.mp hcLowL).2 hS
              have hm := ctx.move1 hxL1 hS hA (by omega); omega
          have hle := (card_le_card hsub).trans (card_union_le (ctx.S cLow) (ctx.A cLow))
          rw [← ctx.hw_def cLow, hP6eq] at hle; exact hle
        -- Also since F ⊆ A cL1 = A cL2, EVERY f ∈ F with d4 f = 1 has need f >= 3 (so d3 f = 0)!
        -- Since |F| >= 2 and |W0 ∩ P| <= 1, at least ONE f1 ∈ F has d4 f1 = 1, d3 f1 = 0, f1 ∈ A cL1!
        have hex_f1 : ∃ f1 ∈ ctx.A cL1, ctx.d3 f1 = 0 := by
          have hFW1_pos : 1 ≤ (ctx.F.filter fun v => ctx.d4 v = 1).card := by
            have hu : (ctx.F.filter fun v => ctx.d4 v = 0) ∪ (ctx.F.filter fun v => ctx.d4 v = 1) = ctx.F := by
              ext v; simp only [mem_union, mem_filter]; constructor
              · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
              · intro hv; have := ctx.P_q_le3 (ctx.hFsub hv); by_cases h0 : ctx.d4 v = 0; exact Or.inl ⟨hv, h0⟩; exact Or.inr ⟨hv, by omega⟩
            have hd : Disjoint (ctx.F.filter fun v => ctx.d4 v = 0) (ctx.F.filter fun v => ctx.d4 v = 1) :=
              disjoint_left.mpr fun v h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
            have h0le : (ctx.F.filter fun v => ctx.d4 v = 0).card ≤ 1 :=
              (card_le_card fun v hv => mem_filter.mpr ⟨ctx.hFsub (mem_filter.mp hv).1, (mem_filter.mp hv).2⟩).trans hW0_le1
            have := card_union_of_disjoint hd; rw [hu] at this; omega
          obtain ⟨f1, hf1⟩ := card_pos.mp hFW1_pos
          have hf1F := (mem_filter.mp hf1).1; have hf1d4 := (mem_filter.mp hf1).2
          have hf1L1 := hF_sub_L1 hf1F
          have hf1L2 : f1 ∈ ctx.A cL2 := hAL2_eq.symm ▸ (hAL1_eq ▸ hf1L1)
          have hf1_nd2 : 2 ≤ ctx.need f1 := by
            rw [← ctx.hAdeg f1 (ctx.hFsub hf1F)]
            have hsub : ({cL1, cL2} : Finset (Fin 7)) ⊆ univ.filter fun c => f1 ∈ ctx.A c :=
              insert_subset (mem_filter.mpr ⟨mem_univ cL1, hf1L1⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ cL2, hf1L2⟩))
            exact (by rw [card_pair hneL12] : 2 ≤ ({cL1, cL2} : Finset (Fin 7)).card).trans (card_le_card hsub)
          have hf1_d30 : ctx.d3 f1 = 0 := by
            have hnd := ctx.hneed_def f1; rw [if_pos (ctx.hFsub hf1F), if_pos hf1F] at hnd
            change ctx.need f1 = ctx.d2 f1 - 6 at hnd; have := ctx.deg12 f1; omega
          exact ⟨f1, hf1L1, hf1_d30⟩
        obtain ⟨f1, hf1L1, hf1_d30⟩ := hex_f1
        -- Therefore NO Heavy color can have w = 6 AND A = empty (by no_d3_0_of_empty_w6 on cL1)!
        -- Since w c0 = 6, a c0 = 0!
        -- Also w cL1 = 4, w cL2 = 4 (a cL1 = a cL2 = 1), so a_H ∈ {2, 3} (2 if w cLow = 4, 3 if w cLow = 3)!
        have hwL1_4 : ctx.w cL1 = 4 := by dsimp only [W] at hWL1_8; omega
        have hwL2_4 : ctx.w cL2 = 4 := by dsimp only [W] at hWL2_8; omega
        have haL1_1 : ctx.a cL1 = 1 := by have := ctx.hlight_sing cL1 (by omega); have := ctx.hcnt_ab cL1; have := ctx.hw_ab cL1; omega
        have haL2_1 : ctx.a cL2 = 1 := by have := ctx.hlight_sing cL2 (by omega); have := ctx.hcnt_ab cL2; have := ctx.hw_ab cL2; omega
        -- Check sum_L W = 16 + W cLow >= 22, so H_sum + sum_H |A| = 24 + a_H + sum_H |A| <= 29!
        -- Wait: if W cLow = 6 AND w cLow = 4 => a_H = 2, S cLow ⊆ P (4-block BLow!) => hF_blk gives F.card >= 5,
        -- impossible since F ⊆ A cL1 (size 4)!!
        -- If W cLow = 6 AND w cLow = 3 => a_H = 3, S cLow ⊆ P (3-block BLow!), |BLow ∩ P2| >= 2 => F.card >= 3!
        --   Wait: if W cLow = 6, w cLow = 3 => sum_H |A| <= 2 => A cH = empty for ALL 3 other Heavy colors!
        --   Check U = {c0}! Since A cH = empty for all cH ≠ c0, U = {c0}, so pastA = 0 on A c0!
        --   Since c0 has |A c0| = 2, w c0 = 6, Hall fails ONLY if score U c0 v = 1 on BOTH v ∈ A c0!
        --   Thus d2 v = 7 AND Hbonus v c0 = 0 on BOTH v ∈ A c0!
        --   Wait: if Hbonus v c0 = 0 on BOTH v ∈ A c0, then BOTH v ∈ A c0 are NOT in S cLow => BOTH v ∈ A cLow!
        --   And A cLow has size 3 (W cLow = 6, w cLow = 3), so |A cLow ∩ A cL1| = 1, while |S cLow| = 3 => S cLow ⊆ A cL1!
        --   Since S cLow ⊆ A cL1 and |W0 ∩ P| <= 1, at least 2 of S cLow have d4 = 1 => |BLow ∩ P2| >= 2 => F.card >= 3!
        --   AND on A cL1 (size 4), need = [3, 2, 2, 2] (ONLY 1 vertex in A cLow, 0 in Heavy!), so at least 2 of F have need = 2 (EVEN => d4 = 0), contradicts |W0| <= 1!!
        -- If W cLow = 7: 16 + 7 + 24 + a_H + sum_H |A| = 47 + a_H + sum_H |A| <= 51 => a_H + sum_H |A| <= 4!
        --   Since a_H >= 2, sum_H |A| >= 2: ONLY (a_H = 2, sum_H |A| = 2)!
        --   Then Heavy has a 2nd w = 6 color c3 ≠ c0 with A c3 = empty => contradicts no_d3_0_of_empty_w6 on cL1 at f1!!
        by_cases hWLow7 : ctx.W cLow = 7
        · have haH_2 : ∑ c ∈ ctx.Heavy, ctx.a c = 2 := by omega
          have hHA_2 : ∑ c ∈ ctx.Heavy, (ctx.A c).card = 2 := by omega
          have h2w6 := ctx.heavy4_two_w6_of_a2 hH4 haH_2
          obtain ⟨c3, hc3, hne30⟩ := exists_mem_ne (by omega : 1 < (ctx.Heavy.filter fun c => ctx.w c = 6).card) c0
          have hc3H := (mem_filter.mp hc3).1; have hw3_6 := (mem_filter.mp hc3).2
          have hA3_emp : ctx.A c3 = ∅ := by
            rw [← card_eq_zero]
            have hpair := sum_le_sum_of_subset (f := fun c => (ctx.A c).card) (insert_subset hc0H (singleton_subset_iff.mpr hc3H))
            rw [sum_pair hne30.symm] at hpair; omega
          exact ctx.no_d3_0_of_empty_w6 hf1L1 (by omega : 8 ≤ ctx.W cL1) hw3_6 hA3_emp hf1_d30 (by have := ctx.deg12 f1; have := ctx.P_q_le3 (ctx.hAsub cL1 hf1L1); omega)
        · have hWLow_eq6 : ctx.W cLow = 6 := by omega
          -- Since W cLow = 6 and P ⊆ S cLow ∪ A cLow (|P| = 6), S cLow ⊆ P!
          have hP_sub_Low : ctx.P ⊆ ctx.S cLow ∪ ctx.A cLow := fun x hx => by
            by_cases hx0 : x ∈ ctx.A c0
            · rcases hA0_covLow x hx0 with h | h; exact mem_union_left _ h; exact mem_union_right _ h
            · have hxL1 : x ∈ ctx.A cL1 := hAL1_eq.symm ▸ mem_sdiff.mpr ⟨hx, hx0⟩
              by_cases hS : x ∈ ctx.S cLow; exact mem_union_left _ hS
              by_cases hA : x ∈ ctx.A cLow; exact mem_union_right _ hA
              exfalso; have hav := ctx.avail_light_ge2 hx (mem_filter.mp hcLowL).2 hS
              have hm := ctx.move1 hxL1 hS hA (by omega); omega
          have hSLow_subP : ctx.S cLow ⊆ ctx.P := by
            by_contra hnot
            obtain ⟨y, hyS, hynP⟩ := not_subset.mp hnot
            have hsub : ctx.P ⊆ (ctx.S cLow).erase y ∪ ctx.A cLow := fun x hx => by
              rcases mem_union.mp (hP_sub_Low hx) with hS | hA
              · exact mem_union_left _ (mem_erase.mpr ⟨fun h => hynP (h ▸ hx), hS⟩)
              · exact mem_union_right _ hA
            have hle := (card_le_card hsub).trans (card_union_le _ _)
            have hyS_pos : 1 ≤ (ctx.S cLow).card := card_pos.mpr ⟨y, hyS⟩
            rw [← ctx.hw_def cLow] at hyS_pos
            rw [card_erase_of_mem hyS, ← ctx.hw_def cLow, hP6eq] at hle
            dsimp only [W] at hWLow_eq6; omega
          obtain ⟨BLow, hBLeq⟩ := card_eq_one.mp (ctx.hlight_sing cLow (mem_filter.mp hcLowL).2)
          have hSL_eq : ctx.S cLow = BLow.1 := by rw [ctx.hS_def cLow, hBLeq, singleton_biUnion]
          have hFneP : ctx.F.card ≠ ctx.P.card := by have := card_le_card hF_sub_L1; omega
          by_cases hwLow4 : ctx.w cLow = 4
          · have hBL4 : BLow.1.card = 4 := by rw [ctx.hw_def cLow, hSL_eq] at hwLow4; exact hwLow4
            have hBP4 : (BLow.1 ∩ ctx.P).card = 4 := by
              rw [inter_eq_left.mpr (hSL_eq ▸ hSLow_subP), hBL4]
            rcases ctx.hF_blk BLow.1 (mem_filter.mpr ⟨(mem_filter.mp BLow.2).1, hBL4⟩) (by omega) with heq | hge
            · exact hFneP heq
            · have := card_le_card hF_sub_L1; omega
          · -- w cLow = 3, W cLow = 6 => a_H = 3, sum_H |A| <= 2 => sum_H |A| = 2, A cH = empty for all cH ≠ c0 => U = {c0}!
            have hwLow3 : ctx.w cLow = 3 := by have := ctx.hw_ge3 cLow; have := (mem_filter.mp hcLowL).2; omega
            have haLow0 : ctx.a cLow = 0 := by have := ctx.hw_ab cLow; omega
            have haH_3 : ∑ c ∈ ctx.Heavy, ctx.a c = 3 := by
              have haL : ∑ x ∈ ctx.Light, ctx.a x = 2 := by
                have hu : (ctx.Light \ Low) ∪ Low = ctx.Light := sdiff_union_of_subset (filter_subset _ _)
                rw [← hu, sum_union disjoint_sdiff_self_left, hLrem_eq, sum_pair hneL12, hcLow_eq, sum_singleton]; omega
              have ha_sp : ∑ x ∈ ctx.Light, ctx.a x + ∑ x ∈ ctx.Heavy, ctx.a x = 5 := by
                rw [← sum_union hdLH, huLH]; exact ctx.hsum_a
              omega
            have hHA_2 : ∑ c ∈ ctx.Heavy, (ctx.A c).card = 2 := by omega
            have hother_emp : ∀ cH ∈ ctx.Heavy, cH ≠ c0 → ctx.A cH = ∅ := fun cH hcHH hne => by
              rw [← card_eq_zero]
              have hpair := sum_le_sum_of_subset (f := fun c => (ctx.A c).card) (insert_subset hc0H (singleton_subset_iff.mpr hcHH))
              rw [sum_pair hne.symm] at hpair; omega
            -- So U = {c0}, pastA = 0 on A c0, hence EVERY v ∈ A c0 with d4 v = 1 has d2 v >= 7 => Hbonus v c0 = 0 => v ∈ A cLow!
            have hU_eq0 : U = {c0} := eq_of_subset_of_card_le
              (fun c hcU => mem_singleton.mpr (by by_contra hne; have := hother_emp c (hU_H hcU) hne; obtain ⟨x, hx⟩ := (mem_filter.mp (hUsub hcU)).2; rw [this] at hx; exact notMem_empty x hx))
              (by rw [card_singleton]; exact card_pos.mpr ⟨c0, hc0U⟩)
            have hA0_W1_in_ALow : ∀ v ∈ ctx.A c0, ctx.d4 v = 1 → v ∈ ctx.A cLow := fun v hvA hvd4 => by
              have hp0 : ctx.pastA U c0 v = 0 := by
                dsimp only [pastA]; rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro c hc
                exact (mem_filter.mp hc).2.1 (mem_singleton.mp (hU_eq0 ▸ (mem_filter.mp hc).1))
              have hsc_ge1 : ∀ x ∈ ctx.A c0, 1 ≤ ctx.score U c0 x := fun x hx => by
                have hp0' : ctx.pastA U c0 x = 0 := by
                  dsimp only [pastA]; rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro c hc
                  exact (mem_filter.mp hc).2.1 (mem_singleton.mp (hU_eq0 ▸ (mem_filter.mp hc).1))
                have hloss := ctx.loss_eq_pastA U c0 x
                have hav := (ctx.hAval c0 x hx).2; change 1 ≤ ctx.avail x c0 at hav
                dsimp only [score]; rw [hloss]; omega
              have hsc_eq1 : ctx.score U c0 v = 1 := by
                by_contra hne
                have hge2 : 2 ≤ ctx.score U c0 v := by have := hsc_ge1 v hvA; omega
                exact hno c0 hc0U (Or.inl fun b => by
                  by_cases hbr : 2 ≤ b
                  · exact (card_le_card (filter_subset _ _)).trans (by omega)
                  · by_cases hb0 : b = 0
                    · have h0 : ((ctx.A c0).filter fun x => ctx.score U c0 x ≤ b).card = 0 := by
                        rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro x hx
                        have := hsc_ge1 x (mem_filter.mp hx).1; have := (mem_filter.mp hx).2; omega
                      omega
                    · have hsub : (ctx.A c0).filter (fun x => ctx.score U c0 x ≤ b) ⊆ (ctx.A c0).erase v := fun x hx =>
                        mem_erase.mpr ⟨fun h => by subst h; have := (mem_filter.mp hx).2; omega, (mem_filter.mp hx).1⟩
                      have hc := card_le_card hsub; rw [card_erase_of_mem hvA, hA0_2] at hc; omega)
              have hloss := ctx.loss_eq_pastA U c0 v
              have hav := ctx.avail_ge_H (ctx.hAval c0 v hvA).1
              have hd2_7 : 7 ≤ ctx.d2 v := by have := ctx.deg12 v; have := ctx.P_q_le3 (ctx.hAsub c0 hvA); omega
              have hHb0 : ctx.Hbonus v c0 = 0 := by dsimp only [score] at hsc_eq1; rw [hloss, hp0] at hsc_eq1; omega
              rcases hA0_covLow v hvA with hSL | hAL
              · exfalso
                have hneLow0 : cLow ≠ c0 := fun h => hLight_out cLow hcLowL (h ▸ hc0U)
                have h1 : 1 ≤ (univ.filter fun x : Fin 7 => x ≠ c0 ∧ v ∈ ctx.S x ∧
                    (ctx.w x ≤ 4 ∨ ∃ A : ↑ctx.L3, ctx.c3 A = x ∧ v ∈ A.1 ∧ ctx.w c0 + A.1.card < ctx.w x)).card :=
                  card_pos.mpr ⟨cLow, mem_filter.mpr ⟨mem_univ cLow, hneLow0, hSL, Or.inl (by omega)⟩⟩
                have := ctx.Hbonus_ge_light_and_heavy v c0; omega
              · exact hAL
            -- BLow.1 = S cLow ⊆ P (size 3) and |W0 ∩ P| <= 1 => |BLow.1 ∩ P2| >= 2 => F.card >= 3!
            let P2 := ctx.P.filter fun v => 2 ≤ 2 * ctx.d4 v + ctx.d3 v
            have hBP2_ge2 : 2 ≤ (BLow.1 ∩ P2).card := by
              have hsub : (ctx.S cLow).filter (fun v => ctx.d4 v = 1) ⊆ BLow.1 ∩ P2 := fun v hv =>
                mem_inter.mpr ⟨hSL_eq ▸ (mem_filter.mp hv).1, mem_filter.mpr ⟨hSLow_subP (mem_filter.mp hv).1, by have := (mem_filter.mp hv).2; omega⟩⟩
              have h0le : ((ctx.S cLow).filter fun v => ctx.d4 v = 0).card ≤ 1 :=
                (card_le_card fun v hv => mem_filter.mpr ⟨hSLow_subP (mem_filter.mp hv).1, (mem_filter.mp hv).2⟩).trans hW0_le1
              have hsp : ((ctx.S cLow).filter fun v => ctx.d4 v = 0).card + ((ctx.S cLow).filter fun v => ctx.d4 v = 1).card = 3 := by
                have hu : ((ctx.S cLow).filter fun v => ctx.d4 v = 0) ∪ ((ctx.S cLow).filter fun v => ctx.d4 v = 1) = ctx.S cLow := by
                  ext v; simp only [mem_union, mem_filter]; constructor
                  · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
                  · intro hv; have := ctx.P_q_le3 (hSLow_subP hv); by_cases h0 : ctx.d4 v = 0; exact Or.inl ⟨hv, h0⟩; exact Or.inr ⟨hv, by omega⟩
                have hd : Disjoint ((ctx.S cLow).filter fun v => ctx.d4 v = 0) ((ctx.S cLow).filter fun v => ctx.d4 v = 1) :=
                  disjoint_left.mpr fun v h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
                rw [← card_union_of_disjoint hd, hu, ← ctx.hw_def cLow, hwLow3]
              exact (by omega : 2 ≤ ((ctx.S cLow).filter fun v => ctx.d4 v = 1).card).trans (card_le_card hsub)
            have hF3 : 3 ≤ ctx.F.card := by
              rcases ctx.hF_blk3 BLow.1 BLow.2 (by change 2 ≤ (BLow.1 ∩ P2).card; omega) with heq | hge
              · exact absurd heq hFneP
              · change (BLow.1 ∩ P2).card + 1 ≤ ctx.F.card at hge; omega
            -- Every f ∈ F with d4 f = 1 has need f >= 3 (in cL1, cL2, and ODD!), and NO Heavy color covers f => f ∈ A cLow!
            have hF_W1_in_ALow : ∀ f ∈ ctx.F, ctx.d4 f = 1 → f ∈ ctx.A cLow := fun f hfF hfd4 => by
              have hfL1 := hF_sub_L1 hfF; have hfL2 : f ∈ ctx.A cL2 := hAL2_eq.symm ▸ (hAL1_eq ▸ hfL1)
              have hnd2 : 2 ≤ ctx.need f := by
                rw [← ctx.hAdeg f (ctx.hFsub hfF)]
                have hsub : ({cL1, cL2} : Finset (Fin 7)) ⊆ univ.filter fun c => f ∈ ctx.A c :=
                  insert_subset (mem_filter.mpr ⟨mem_univ cL1, hfL1⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ cL2, hfL2⟩))
                exact (by rw [card_pair hneL12] : 2 ≤ ({cL1, cL2} : Finset (Fin 7)).card).trans (card_le_card hsub)
              have hnd3 : 3 ≤ ctx.need f := by
                have hnd := ctx.hneed_def f; rw [if_pos (ctx.hFsub hfF), if_pos hfF] at hnd
                change ctx.need f = ctx.d2 f - 6 at hnd; have := ctx.deg12 f; omega
              by_contra hfnALow
              have hsub2 : univ.filter (fun c : Fin 7 => f ∈ ctx.A c) ⊆ {cL1, cL2} := fun c hc => by
                have hfA := (mem_filter.mp hc).2
                rcases ctx.hw_split c with h4 | h6
                · by_cases hcLow : c = cLow
                  · exact absurd (hcLow ▸ hfA) hfnALow
                  · have hmem : c ∈ ctx.Light \ Low := mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ c, h4⟩, by rw [hcLow_eq]; exact notMem_singleton.mpr hcLow⟩
                    rw [hLrem_eq] at hmem; exact hmem
                · exfalso
                  by_cases hc0eq : c = c0
                  · exact (htight f (hc0eq ▸ hfA)).1 hfF
                  · have := hother_emp c (mem_filter.mpr ⟨mem_univ c, h6⟩) hc0eq; rw [this] at hfA; exact notMem_empty f hfA
              have := card_le_card hsub2; rw [ctx.hAdeg f (ctx.hFsub hfF), card_pair hneL12] at this; omega
            -- Therefore ((F ∪ A c0) ∩ W1) ⊆ A cLow, while |F ∪ A c0| >= 5 and |W0| <= 1 => |A cLow| >= 4, contradicts W cLow = 6, w cLow = 3!
            have hsub4 : ((ctx.F ∪ ctx.A c0).filter fun v => ctx.d4 v = 1) ⊆ ctx.A cLow := fun v hv => by
              rcases mem_union.mp (mem_filter.mp hv).1 with hf | ha
              · exact hF_W1_in_ALow v hf (mem_filter.mp hv).2
              · exact hA0_W1_in_ALow v ha (mem_filter.mp hv).2
            have hFA0_5 : 5 ≤ (ctx.F ∪ ctx.A c0).card := by
              have hd : Disjoint ctx.F (ctx.A c0) := disjoint_left.mpr fun v hf ha => (htight v ha).1 hf
              rw [card_union_of_disjoint hd]; omega
            have hW1_4 : 4 ≤ ((ctx.F ∪ ctx.A c0).filter fun v => ctx.d4 v = 1).card := by
              have hu : ((ctx.F ∪ ctx.A c0).filter fun v => ctx.d4 v = 0) ∪ ((ctx.F ∪ ctx.A c0).filter fun v => ctx.d4 v = 1) = ctx.F ∪ ctx.A c0 := by
                ext v; simp only [mem_union, mem_filter]; constructor
                · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
                · intro hv; have hvP : v ∈ ctx.P := union_subset ctx.hFsub (ctx.hAsub c0) (mem_union.mpr hv)
                  have := ctx.P_q_le3 hvP; by_cases h0 : ctx.d4 v = 0; exact Or.inl ⟨hv, h0⟩; exact Or.inr ⟨hv, by omega⟩
              have hd : Disjoint ((ctx.F ∪ ctx.A c0).filter fun v => ctx.d4 v = 0) ((ctx.F ∪ ctx.A c0).filter fun v => ctx.d4 v = 1) :=
                disjoint_left.mpr fun v h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
              have h0le : ((ctx.F ∪ ctx.A c0).filter fun v => ctx.d4 v = 0).card ≤ 1 :=
                (card_le_card fun v hv => mem_filter.mpr ⟨union_subset ctx.hFsub (ctx.hAsub c0) (mem_filter.mp hv).1, (mem_filter.mp hv).2⟩).trans hW0_le1
              have := card_union_of_disjoint hd; rw [hu] at this; omega
            have := hW1_4.trans (card_le_card hsub4); dsimp only [W] at hWLow_eq6; omega

set_option maxHeartbeats 1600000 in
lemma peel_U_sub_heavy_H4_Low23 (ctx : CtxH2) {U : Finset (Fin 7)} (hUsub : U ⊆ ctx.Active)
    (hUne : U.Nonempty) (hP4 : 4 ≤ ctx.P.card) (hno : ∀ c ∈ U, ¬ ctx.CanLast U c)
    (hU_H : U ⊆ ctx.Heavy) (hH4 : ctx.Heavy.card = 4) (hL3 : ctx.Light.card = 3)
    (hP6 : ctx.P.card ≤ 6) (hF2 : 2 ≤ ctx.F.card) (hsum52 : ∑ c : Fin 7, ctx.W c ≤ 52)
    (huLH : ctx.Light ∪ ctx.Heavy = univ) (hdLH : Disjoint ctx.Light ctx.Heavy)
    (hsum_all : ∑ c : Fin 7, ctx.W c = ∑ c ∈ ctx.Light, ctx.W c + ∑ c ∈ ctx.Heavy, ctx.W c)
    (hsum_H_sp : ∑ c ∈ ctx.Heavy, ctx.W c = ∑ c ∈ ctx.Heavy, ctx.w c + ∑ c ∈ ctx.Heavy, (ctx.A c).card)
    (hLight_out : ∀ cL ∈ ctx.Light, cL ∉ U)
    (hSA_eq : ∀ v ∈ ctx.P, (ctx.d4 v + ctx.d3 v + ctx.need v) + (2 * ctx.d4 v + ctx.d3 v) + (if v ∈ ctx.F then 1 else 0) = 7)
    (hSA_card : ∀ v ∈ ctx.P, (univ.filter fun c : Fin 7 => v ∈ ctx.S c ∨ v ∈ ctx.A c).card = ctx.d4 v + ctx.d3 v + ctx.need v)
    (hU_ge2_of_A1 : ∀ c ∈ U, (ctx.A c).card = 1 → ∃ c1 ∈ U, c1 ≠ c ∧ ctx.A c ⊆ ctx.A c1)
    (hHA_ge2 : 2 ≤ ∑ c ∈ ctx.Heavy, (ctx.A c).card)
    (hall8 : ∀ c ∈ U, 8 ≤ ctx.W c)
    {c0 : Fin 7} (hc0U : c0 ∈ U) (hc0H : c0 ∈ ctx.Heavy) (hw0_ge6 : 6 ≤ ctx.w c0)
    (hW0_ge8 : 8 ≤ ctx.W c0) (hA0_pos : 1 ≤ (ctx.A c0).card)
    (hU_ge_W0_4 : ∀ c ∈ U, ctx.W c0 ≤ ctx.W c)
    (hHsum : ∑ c ∈ ctx.Heavy, ctx.w c = 24 + ∑ c ∈ ctx.Heavy, ctx.a c)
    (haH2 : 2 ≤ ∑ c ∈ ctx.Heavy, ctx.a c)
    (hHchar : ∀ c ∈ ctx.Heavy, ctx.a c + ctx.b c = 2 ∧ ctx.w c = 6 + ctx.a c ∧ ctx.w c ≤ 8)
    (hdb : ∀ v ∈ ctx.A c0, (ctx.Light.filter fun cL => ctx.W cL + 1 ≤ ctx.W c0).card ≤ ctx.Hbonus v c0 + ctx.saved U v)
    (hLow_add : (ctx.Light.filter fun cL => ctx.W cL + 1 ≤ ctx.W c0).card + 7 ≤ ctx.W c0)
    (htight_of_Low : (ctx.Light.filter fun cL => ctx.W cL + 1 ≤ ctx.W c0).card + 7 = ctx.W c0 →
      ∀ v ∈ ctx.A c0, v ∉ ctx.F ∧ ctx.Hbonus v c0 + ctx.saved U v = (ctx.Light.filter fun cL => ctx.W cL + 1 ≤ ctx.W c0).card)
    (hsumL_of_Rem : (ctx.Light \ (ctx.Light.filter fun cL => ctx.W cL + 1 ≤ ctx.W c0)).Nonempty →
      ctx.Light.card * ctx.W c0 ≤ (∑ cL ∈ ctx.Light, ctx.W cL) + 4 * (ctx.Light.filter fun cL => ctx.W cL + 1 ≤ ctx.W c0).card)
    (hLow_ge2 : 2 ≤ (ctx.Light.filter fun cL => ctx.W cL + 1 ≤ ctx.W c0).card) : False := by
  let Low := ctx.Light.filter fun cL => ctx.W cL + 1 ≤ ctx.W c0
  change 2 ≤ Low.card at hLow_ge2
  change Low.card + 7 ≤ ctx.W c0 at hLow_add
  change ∀ v ∈ ctx.A c0, Low.card ≤ ctx.Hbonus v c0 + ctx.saved U v at hdb
  change Low.card + 7 = ctx.W c0 → ∀ v ∈ ctx.A c0, v ∉ ctx.F ∧ ctx.Hbonus v c0 + ctx.saved U v = Low.card at htight_of_Low
  change (ctx.Light \ Low).Nonempty → ctx.Light.card * ctx.W c0 ≤ (∑ cL ∈ ctx.Light, ctx.W cL) + 4 * Low.card at hsumL_of_Rem
  have hW0_2 := ctx.two_W0P_add_P_le9
  by_cases hLow2 : Low.card = 2
  · -- Low.card = 2 (Heavy = 4, Light = 3): Light \ Low = {cL1} with W cL1 >= W c0 >= 9!
    have hRem1 : (ctx.Light \ Low).card = 1 := by rw [card_sdiff_of_subset (filter_subset _ _), hL3, hLow2]
    obtain ⟨cL1, hcL1_eq⟩ := card_eq_one.mp hRem1
    have hcL1_m : cL1 ∈ ctx.Light \ Low := hcL1_eq ▸ mem_singleton_self cL1
    have hcL1L := (mem_sdiff.mp hcL1_m).1
    have hWL1_ge : ctx.W c0 ≤ ctx.W cL1 := by
      by_contra hlt; exact (mem_sdiff.mp hcL1_m).2 (mem_filter.mpr ⟨hcL1L, by omega⟩)
    have hW0_ge9 : 9 ≤ ctx.W c0 := by omega
    have hAL1_5 : 5 ≤ (ctx.A cL1).card := by have := (mem_filter.mp hcL1L).2; dsimp only [W] at hWL1_ge hW0_ge9; omega
    have hP5 : 5 ≤ ctx.P.card := hAL1_5.trans (card_le_card (ctx.hAsub cL1))
    have hsum51 := ctx.sumW_P5 hP5
    have hLlb := hsumL_of_Rem ⟨cL1, hcL1_m⟩
    rw [hL3] at hLlb
    obtain ⟨cLow1, hcLow1, cLow2, hcLow2, hneLow⟩ := one_lt_card.mp (by omega : 1 < Low.card)
    have hLow_pair : Low = {cLow1, cLow2} :=
      (eq_of_subset_of_card_le (insert_subset hcLow1 (singleton_subset_iff.mpr hcLow2))
        (by rw [card_pair hneLow, hLow2])).symm
    have hcLow1L := (mem_filter.mp hcLow1).1; have hcLow2L := (mem_filter.mp hcLow2).1
    have hsum_L_sp : ∑ cL ∈ ctx.Light, ctx.W cL = ctx.W cL1 + ctx.W cLow1 + ctx.W cLow2 := by
      have hu : (ctx.Light \ Low) ∪ Low = ctx.Light := sdiff_union_of_subset (filter_subset _ _)
      conv_lhs => rw [← hu]
      rw [sum_union disjoint_sdiff_self_left, hcL1_eq, sum_singleton, hLow_pair, sum_pair hneLow]; omega
    by_cases hW0_10 : 10 ≤ ctx.W c0
    · -- W c0 >= 10 => W cL1 >= 10 => |A cL1| = 6, P = 6, A cL1 = P, w cL1 = 4, W cL1 = 10, W c0 = 10!
      have hAL1_6 : (ctx.A cL1).card = 6 := by
        have := (mem_filter.mp hcL1L).2; have := card_le_card (ctx.hAsub cL1); dsimp only [W] at hWL1_ge hW0_10; omega
      have hP6eq : ctx.P.card = 6 := by have := card_le_card (ctx.hAsub cL1); omega
      have hAL1_eqP : ctx.A cL1 = ctx.P := eq_of_subset_of_card_le (ctx.hAsub cL1) (by omega)
      have hwL1_4 : ctx.w cL1 = 4 := by have := (mem_filter.mp hcL1L).2; dsimp only [W] at hWL1_ge hW0_10; omega
      have hWL1_10 : ctx.W cL1 = 10 := by dsimp only [W]; omega
      have hW0_eq10 : ctx.W c0 = 10 := by omega
      have hA0_ge2 : 2 ≤ (ctx.A c0).card := by have := (hHchar c0 hc0H).2.2; dsimp only [W] at hW0_eq10; omega
      have hW0_le1 : (ctx.P.filter fun v => ctx.d4 v = 0).card ≤ 1 := by omega
      have hW1_ge5 : 5 ≤ (ctx.P.filter fun v => ctx.d4 v = 1).card := by
        have hu : (ctx.P.filter fun v => ctx.d4 v = 0) ∪ (ctx.P.filter fun v => ctx.d4 v = 1) = ctx.P := by
          ext v; simp only [mem_union, mem_filter]; constructor
          · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
          · intro hv; have := ctx.P_q_le3 hv; by_cases h0 : ctx.d4 v = 0; exact Or.inl ⟨hv, h0⟩; exact Or.inr ⟨hv, by omega⟩
        have hd : Disjoint (ctx.P.filter fun v => ctx.d4 v = 0) (ctx.P.filter fun v => ctx.d4 v = 1) :=
          disjoint_left.mpr fun v h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
        have := card_union_of_disjoint hd; rw [hu, hP6eq] at this; omega
      -- Since sum_L W >= 22 and sumW <= 51: a_H + sum_H |A| <= 5 (with a_H >= 2, sum_H |A| >= 2)!
      have haH_HA : ∑ c ∈ ctx.Heavy, ctx.a c + ∑ c ∈ ctx.Heavy, (ctx.A c).card ≤ 5 := by omega
      by_cases haH2_eq : ∑ c ∈ ctx.Heavy, ctx.a c = 2
      · -- Two w=6 Heavy colors cH1, cH2, sum_H |A| <= 3, |A c0| >= 2 => at least one has A = empty, the other has |A| <= 1 (or c0 is one of them? No, if w c0 = 6, |A c0| = 4 > 3!)
        have h2w6 := ctx.heavy4_two_w6_of_a2 hH4 haH2_eq
        obtain ⟨cH1, hcH1, cH2, hcH2, hne12⟩ := one_lt_card.mp (by omega : 1 < (ctx.Heavy.filter fun c => ctx.w c = 6).card)
        have hcH1H := (mem_filter.mp hcH1).1; have hw1_6 := (mem_filter.mp hcH1).2
        have hcH2H := (mem_filter.mp hcH2).1; have hw2_6 := (mem_filter.mp hcH2).2
        have hne_10 : cH1 ≠ c0 := fun h => by subst h; dsimp only [W] at hW0_eq10; have := single_le_sum (f := fun c => (ctx.A c).card) (fun _ _ => Nat.zero_le _) hc0H; omega
        have hne_20 : cH2 ≠ c0 := fun h => by subst h; dsimp only [W] at hW0_eq10; have := single_le_sum (f := fun c => (ctx.A c).card) (fun _ _ => Nat.zero_le _) hc0H; omega
        have hA12_le1 : (ctx.A cH1).card + (ctx.A cH2).card ≤ 1 := by
          have hsub3 : insert c0 (insert cH1 {cH2}) ⊆ ctx.Heavy :=
            insert_subset hc0H (insert_subset hcH1H (singleton_subset_iff.mpr hcH2H))
          have hle := sum_le_sum_of_subset (f := fun c => (ctx.A c).card) hsub3
          rw [sum_insert (fun h => by rcases mem_insert.mp h with rfl | h'; exact hne_10 rfl; exact hne_20 (mem_singleton.mp h').symm),
              sum_insert (notMem_singleton.mpr hne12), sum_singleton] at hle; omega
        have hW1_7 : ctx.W cH1 ≤ 7 := by dsimp only [W]; omega
        have hW2_7 : ctx.W cH2 ≤ 7 := by dsimp only [W]; omega
        have hdiff_pos : 0 < ((ctx.P.filter fun v => ctx.d4 v = 1) \ (ctx.A cH1 ∪ ctx.A cH2)).card := by
          have h1 := card_sdiff_add_card_inter (ctx.P.filter fun v => ctx.d4 v = 1) (ctx.A cH1 ∪ ctx.A cH2)
          have h2 := card_le_card (inter_subset_right (s₁ := ctx.P.filter fun v => ctx.d4 v = 1) (s₂ := ctx.A cH1 ∪ ctx.A cH2))
          have h3 := card_union_le (ctx.A cH1) (ctx.A cH2); omega
        obtain ⟨v, hv⟩ := card_pos.mp hdiff_pos
        have hvP := (mem_filter.mp (mem_sdiff.mp hv).1).1; have hvd4 := (mem_filter.mp (mem_sdiff.mp hv).1).2
        have hvnA1 : v ∉ ctx.A cH1 := fun h => (mem_sdiff.mp hv).2 (mem_union_left _ h)
        have hvnA2 : v ∉ ctx.A cH2 := fun h => (mem_sdiff.mp hv).2 (mem_union_right _ h)
        have hd2v : 7 ≤ ctx.d2 v := by have := ctx.deg12 v; have := ctx.P_q_le3 hvP; omega
        have hvS1 : v ∈ ctx.S cH1 := by
          by_contra hnS; have hav := ctx.avail_ge_H hnS
          have hm := ctx.move1 (hAL1_eqP.symm ▸ hvP) hnS hvnA1 (by omega); omega
        have hvS2 : v ∈ ctx.S cH2 := by
          by_contra hnS; have hav := ctx.avail_ge_H hnS
          have hm := ctx.move1 (hAL1_eqP.symm ▸ hvP) hnS hvnA2 (by omega); omega
        have hex3 : ∀ c, ctx.w c = 6 → v ∈ ctx.S c → ∃ B : ↑ctx.L3, ctx.c3 B = c ∧ B.1.card = 3 ∧ v ∈ B.1 := fun c hw6 hvS => by
          rw [ctx.hS_def c] at hvS; obtain ⟨B, hBF, hvB⟩ := mem_biUnion.mp hvS
          have ha0 : ctx.a c = 0 := by have := ctx.hw_ab c; omega
          have hB3 : B.1.card = 3 := by
            have h3 := (mem_filter.mp B.2).2; have h4 := ctx.hb4 B.1 (mem_filter.mp B.2).1
            by_contra hne3
            have hpos : 1 ≤ ctx.a c := by rw [ctx.ha_def c]; exact card_pos.mpr ⟨B, mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp hBF).2, by omega⟩⟩
            omega
          exact ⟨B, (mem_filter.mp hBF).2, hB3, hvB⟩
        obtain ⟨B1, hcB1, hB1_3, hvB1⟩ := hex3 cH1 hw1_6 hvS1
        obtain ⟨B2, hcB2, hB2_3, hvB2⟩ := hex3 cH2 hw2_6 hvS2
        have hneB : B1.1 ≠ B2.1 := fun h => hne12 (by rw [← hcB1, ← hcB2]; congr 1; exact Subtype.ext h)
        have hd3_2 : 2 ≤ ctx.d3 v := by
          have hsub : ({B1.1, B2.1} : Finset (Finset (Fin 13))) ⊆ ctx.L.filter fun b => b.card = 3 ∧ v ∈ b :=
            insert_subset (mem_filter.mpr ⟨(mem_filter.mp B1.2).1, hB1_3, hvB1⟩)
              (singleton_subset_iff.mpr (mem_filter.mpr ⟨(mem_filter.mp B2.2).1, hB2_3, hvB2⟩))
          exact (by rw [card_pair hneB] : 2 ≤ ({B1.1, B2.1} : Finset (Finset (Fin 13))).card).trans (card_le_card hsub)
        have := ctx.P_q_le3 hvP; omega
      · -- a_H = 3, sum_H |A| = 2, sum_L W = 22 (W cLow1 = W cLow2 = 6), A cH = empty for all cH ≠ c0!
        -- Since a_H = 3, a cL1 = 1, a cLow1 + a cLow2 = 1 => ONE of cLow1, cLow2 has w = 4 (4-block B4 ⊆ P!) => F.card >= 5!
        -- AND one Heavy cH0 has w = 6, A = empty => every v ∈ P ∩ W1 has d2 v = 7!
        -- Since F.card >= 5 and |W0| <= 1, |F ∩ W1| >= 4 (each has need = 1!), |W0| <= 1 (need <= 4, since 3 Heavy empty!),
        -- remaining <= 1 vertex has need <= 2 => sum_P need <= 4 + 4 + 2 = 10 < 13!
        have haH3 : ∑ c ∈ ctx.Heavy, ctx.a c = 3 := by omega
        have hHA2 : ∑ c ∈ ctx.Heavy, (ctx.A c).card = 2 := by omega
        have hA0_2 : (ctx.A c0).card = 2 := by
          have := single_le_sum (f := fun c => (ctx.A c).card) (fun _ _ => Nat.zero_le _) hc0H; omega
        have hother_emp : ∀ cH ∈ ctx.Heavy, cH ≠ c0 → ctx.A cH = ∅ := fun cH hcHH hne => by
          rw [← card_eq_zero]
          have hpair := sum_le_sum_of_subset (f := fun c => (ctx.A c).card) (insert_subset hc0H (singleton_subset_iff.mpr hcHH))
          rw [sum_pair hne.symm] at hpair; omega
        have hWLow_6 : ctx.W cLow1 = 6 ∧ ctx.W cLow2 = 6 := by
          have h1 : 6 ≤ ctx.W cLow1 := by
            by_cases h7 : 7 ≤ ctx.W cLow1; omega
            have hsub : ctx.P ⊆ ctx.S cLow1 ∪ ctx.A cLow1 := fun x hx => by
              by_cases hS : x ∈ ctx.S cLow1; exact mem_union_left _ hS
              by_cases hA : x ∈ ctx.A cLow1; exact mem_union_right _ hA
              exfalso; have hav := ctx.avail_light_ge2 hx (mem_filter.mp hcLow1L).2 hS
              have hm := ctx.move1 (hAL1_eqP.symm ▸ hx) hS hA (by omega); omega
            have hle := (card_le_card hsub).trans (card_union_le _ _); rw [← ctx.hw_def cLow1, hP6eq] at hle; exact hle
          have h2 : 6 ≤ ctx.W cLow2 := by
            by_cases h7 : 7 ≤ ctx.W cLow2; omega
            have hsub : ctx.P ⊆ ctx.S cLow2 ∪ ctx.A cLow2 := fun x hx => by
              by_cases hS : x ∈ ctx.S cLow2; exact mem_union_left _ hS
              by_cases hA : x ∈ ctx.A cLow2; exact mem_union_right _ hA
              exfalso; have hav := ctx.avail_light_ge2 hx (mem_filter.mp hcLow2L).2 hS
              have hm := ctx.move1 (hAL1_eqP.symm ▸ hx) hS hA (by omega); omega
            have hle := (card_le_card hsub).trans (card_union_le _ _); rw [← ctx.hw_def cLow2, hP6eq] at hle; exact hle
          omega
        -- One of cLow1, cLow2 has w = 4, and its S ⊆ P (since W = 6 and P ⊆ S ∪ A) => hF_blk gives 5 <= F.card!
        have hF5 : 5 ≤ ctx.F.card := by
          have haL1_1 : ctx.a cL1 = 1 := by have := ctx.hlight_sing cL1 (by omega); have := ctx.hcnt_ab cL1; have := ctx.hw_ab cL1; omega
          have ha_Low : ctx.a cLow1 + ctx.a cLow2 = 1 := by
            have haL : ∑ x ∈ ctx.Light, ctx.a x = ctx.a cL1 + ctx.a cLow1 + ctx.a cLow2 := by
              have hu : (ctx.Light \ Low) ∪ Low = ctx.Light := sdiff_union_of_subset (filter_subset _ _)
              conv_lhs => rw [← hu]
              rw [sum_union disjoint_sdiff_self_left, hcL1_eq, sum_singleton, hLow_pair, sum_pair hneLow]; omega
            have ha_sp : ∑ x ∈ ctx.Light, ctx.a x + ∑ x ∈ ctx.Heavy, ctx.a x = 5 := by
              rw [← sum_union hdLH, huLH]; exact ctx.hsum_a
            omega
          have hex4 : ∃ cL ∈ ({cLow1, cLow2} : Finset (Fin 7)), cL ∈ ctx.Light ∧ ctx.w cL = 4 ∧ ctx.W cL = 6 := by
            by_cases h1 : ctx.a cLow1 = 1
            · have hw : ctx.w cLow1 = 4 := by have := ctx.hlight_sing cLow1 (mem_filter.mp hcLow1L).2; have := ctx.hcnt_ab cLow1; have := ctx.hw_ab cLow1; omega
              exact ⟨cLow1, mem_insert_self _ _, hcLow1L, hw, hWLow_6.1⟩
            · have h2 : ctx.a cLow2 = 1 := by omega
              have hw : ctx.w cLow2 = 4 := by have := ctx.hlight_sing cLow2 (mem_filter.mp hcLow2L).2; have := ctx.hcnt_ab cLow2; have := ctx.hw_ab cLow2; omega
              exact ⟨cLow2, mem_insert_of_mem (mem_singleton_self _), hcLow2L, hw, hWLow_6.2⟩
          obtain ⟨cL, _, hcLL, hwL4, hWL6⟩ := hex4
          have hPsub : ctx.P ⊆ ctx.S cL ∪ ctx.A cL := fun x hx => by
            by_cases hS : x ∈ ctx.S cL; exact mem_union_left _ hS
            by_cases hA : x ∈ ctx.A cL; exact mem_union_right _ hA
            exfalso; have hav := ctx.avail_light_ge2 hx (by omega) hS
            have hm := ctx.move1 (hAL1_eqP.symm ▸ hx) hS hA (by omega); omega
          have hSsubP : ctx.S cL ⊆ ctx.P := by
            by_contra hnot; obtain ⟨y, hyS, hynP⟩ := not_subset.mp hnot
            have hsub : ctx.P ⊆ (ctx.S cL).erase y ∪ ctx.A cL := fun x hx => by
              rcases mem_union.mp (hPsub hx) with hS | hA
              · exact mem_union_left _ (mem_erase.mpr ⟨fun h => hynP (h ▸ hx), hS⟩)
              · exact mem_union_right _ hA
            have hle := (card_le_card hsub).trans (card_union_le _ _)
            rw [card_erase_of_mem hyS, ← ctx.hw_def cL, hP6eq] at hle; dsimp only [W] at hWL6; omega
          obtain ⟨B, hBeq⟩ := card_eq_one.mp (ctx.hlight_sing cL (by omega))
          have hSeq : ctx.S cL = B.1 := by rw [ctx.hS_def cL, hBeq, singleton_biUnion]
          have hB4 : B.1.card = 4 := by rw [ctx.hw_def cL, hSeq] at hwL4; exact hwL4
          have hBP4 : (B.1 ∩ ctx.P).card = 4 := by rw [inter_eq_left.mpr (hSeq ▸ hSsubP), hB4]
          rcases ctx.hF_blk B.1 (mem_filter.mpr ⟨(mem_filter.mp B.2).1, hB4⟩) (by omega) with heq | hge
          · omega
          · omega
        -- Empty w = 6 Heavy color cH0 forces every v ∈ P ∩ W1 to have d2 v = 7!
        obtain ⟨cH0, hcH0⟩ := card_pos.mp (ctx.heavy4_one_w6_of_a3 hH4 haH3)
        have hcH0H := (mem_filter.mp hcH0).1; have hwH0_6 := (mem_filter.mp hcH0).2
        have hneH0 : cH0 ≠ c0 := fun h => by subst h; dsimp only [W] at hW0_eq10; omega
        have hAH0_emp := hother_emp cH0 hcH0H hneH0
        have hW1_d2_7 : ∀ v ∈ ctx.P, ctx.d4 v = 1 → ctx.d2 v = 7 := fun v hvP hvd4 => by
          have hd2_ge7 : 7 ≤ ctx.d2 v := by have := ctx.deg12 v; have := ctx.P_q_le3 hvP; omega
          have hvS0 : v ∈ ctx.S cH0 := by
            by_contra hnS; have hav := ctx.avail_ge_H hnS
            have hm := ctx.move1 (hAL1_eqP.symm ▸ hvP) hnS (by rw [hAH0_emp]; exact notMem_empty v) (by omega)
            dsimp only [W] at hm hWL1_10; rw [hAH0_emp, card_empty] at hm; omega
          rw [ctx.hS_def cH0] at hvS0; obtain ⟨B, hBF, hvB⟩ := mem_biUnion.mp hvS0
          have ha0 : ctx.a cH0 = 0 := by have := ctx.hw_ab cH0; omega
          have hB3 : B.1.card = 3 := by
            have h3 := (mem_filter.mp B.2).2; have h4 := ctx.hb4 B.1 (mem_filter.mp B.2).1
            by_contra hne3
            have hpos : 1 ≤ ctx.a cH0 := by rw [ctx.ha_def cH0]; exact card_pos.mpr ⟨B, mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp hBF).2, by omega⟩⟩
            omega
          have hd3_1 : 1 ≤ ctx.d3 v := card_pos.mpr ⟨B.1, mem_filter.mpr ⟨(mem_filter.mp B.2).1, hB3, hvB⟩⟩
          have := ctx.deg12 v; have := ctx.P_q_le3 hvP; omega
        -- Every v ∈ P has need v <= 4 (only Light + c0!), every v ∈ F ∩ W1 (>= 4!) has need v = 1,
        -- remaining <= 1 W1 vertex has need <= 2, <= 1 W0 vertex has need <= 4 => sum_P need <= 4 + 2 + 4 = 10 < 13!
        have hall_nd4 : ∀ v ∈ ctx.P, ctx.need v ≤ 4 := fun v hvP => by
          rw [← ctx.hAdeg v hvP]
          have hsub : univ.filter (fun c : Fin 7 => v ∈ ctx.A c) ⊆ insert c0 ctx.Light := fun c hc => by
            rcases ctx.hw_split c with h4 | h6
            · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ c, h4⟩)
            · by_cases hEq : c = c0
              · subst hEq; exact mem_insert_self c _
              · exfalso; have hm := (mem_filter.mp hc).2; rw [hother_emp c (mem_filter.mpr ⟨mem_univ c, h6⟩) hEq] at hm; exact notMem_empty v hm
          exact (card_le_card hsub).trans ((card_insert_le _ _).trans (by omega))
        have hsum_nd_le10 : ∑ v ∈ ctx.P, ctx.need v ≤ 10 := by
          have hsp : ∑ v ∈ ctx.P, ctx.need v =
              ∑ v ∈ ctx.P.filter (fun v => ctx.d4 v = 0), ctx.need v +
              ∑ v ∈ (ctx.P.filter fun v => ctx.d4 v = 1) ∩ ctx.F, ctx.need v +
              ∑ v ∈ (ctx.P.filter fun v => ctx.d4 v = 1) \ ctx.F, ctx.need v := by
            have hu1 : (ctx.P.filter fun v => ctx.d4 v = 0) ∪ (ctx.P.filter fun v => ctx.d4 v = 1) = ctx.P := by
              ext v; simp only [mem_union, mem_filter]; constructor
              · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
              · intro hv; have := ctx.P_q_le3 hv; by_cases h0 : ctx.d4 v = 0; exact Or.inl ⟨hv, h0⟩; exact Or.inr ⟨hv, by omega⟩
            have hd1 : Disjoint (ctx.P.filter fun v => ctx.d4 v = 0) (ctx.P.filter fun v => ctx.d4 v = 1) :=
              disjoint_left.mpr fun v h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
            have hu2 : ((ctx.P.filter fun v => ctx.d4 v = 1) ∩ ctx.F) ∪ ((ctx.P.filter fun v => ctx.d4 v = 1) \ ctx.F) =
                ctx.P.filter fun v => ctx.d4 v = 1 := by ext v; simp only [mem_union, mem_inter, mem_sdiff]; tauto
            have hd2 : Disjoint ((ctx.P.filter fun v => ctx.d4 v = 1) ∩ ctx.F) ((ctx.P.filter fun v => ctx.d4 v = 1) \ ctx.F) :=
              disjoint_left.mpr fun v h1 h2 => (mem_sdiff.mp h2).2 (mem_inter.mp h1).2
            have hsp1 : ∑ v ∈ ctx.P, ctx.need v =
                ∑ v ∈ ctx.P.filter (fun v => ctx.d4 v = 0), ctx.need v +
                ∑ v ∈ ctx.P.filter (fun v => ctx.d4 v = 1), ctx.need v := by
              conv_lhs => rw [← hu1]
              exact sum_union hd1
            have hsp2 : ∑ v ∈ ctx.P.filter (fun v => ctx.d4 v = 1), ctx.need v =
                ∑ v ∈ (ctx.P.filter fun v => ctx.d4 v = 1) ∩ ctx.F, ctx.need v +
                ∑ v ∈ (ctx.P.filter fun v => ctx.d4 v = 1) \ ctx.F, ctx.need v := by
              conv_lhs => rw [← hu2]
              exact sum_union hd2
            omega
          have h0le : ∑ v ∈ ctx.P.filter (fun v => ctx.d4 v = 0), ctx.need v ≤ 4 * (ctx.P.filter fun v => ctx.d4 v = 0).card := by
            calc _ ≤ ∑ _v ∈ ctx.P.filter (fun v => ctx.d4 v = 0), 4 := sum_le_sum fun v hv => hall_nd4 v (mem_filter.mp hv).1
              _ = _ := by simp [mul_comm]
          have h1F : ∑ v ∈ (ctx.P.filter fun v => ctx.d4 v = 1) ∩ ctx.F, ctx.need v ≤ ((ctx.P.filter fun v => ctx.d4 v = 1) ∩ ctx.F).card := by
            calc _ ≤ ∑ _v ∈ (ctx.P.filter fun v => ctx.d4 v = 1) ∩ ctx.F, 1 := sum_le_sum fun v hv => by
                  have hvP := (mem_filter.mp (mem_inter.mp hv).1).1; have hvd4 := (mem_filter.mp (mem_inter.mp hv).1).2
                  have hvF := (mem_inter.mp hv).2; have hd2 := hW1_d2_7 v hvP hvd4
                  have hnd := ctx.hneed_def v; rw [if_pos hvP, if_pos hvF] at hnd
                  change ctx.need v = ctx.d2 v - 6 at hnd; omega
              _ = _ := by simp
          have h1nF : ∑ v ∈ (ctx.P.filter fun v => ctx.d4 v = 1) \ ctx.F, ctx.need v ≤ 2 * ((ctx.P.filter fun v => ctx.d4 v = 1) \ ctx.F).card := by
            calc _ ≤ ∑ _v ∈ (ctx.P.filter fun v => ctx.d4 v = 1) \ ctx.F, 2 := sum_le_sum fun v hv => by
                  have hvP := (mem_filter.mp (mem_sdiff.mp hv).1).1; have hvd4 := (mem_filter.mp (mem_sdiff.mp hv).1).2
                  have hvnF := (mem_sdiff.mp hv).2; have hd2 := hW1_d2_7 v hvP hvd4
                  have hnd := ctx.hneed_def v; rw [if_pos hvP, if_neg hvnF] at hnd
                  change ctx.need v = ctx.d2 v - 5 at hnd; omega
              _ = _ := by simp [mul_comm]
          have hc_nF : ((ctx.P.filter fun v => ctx.d4 v = 1) \ ctx.F).card ≤ 1 := by
            have hsub : (ctx.P.filter fun v => ctx.d4 v = 1) \ ctx.F ⊆ ctx.P \ ctx.F := sdiff_subset_sdiff (filter_subset _ _) (Subset.refl _)
            have := card_le_card hsub; rw [card_sdiff_of_subset ctx.hFsub] at this; omega
          have hc_F : ((ctx.P.filter fun v => ctx.d4 v = 1) ∩ ctx.F).card ≤ 6 := (card_le_card (inter_subset_right.trans ctx.hFsub)).trans (by omega)
          have hc_sp : ((ctx.P.filter fun v => ctx.d4 v = 1) ∩ ctx.F).card + ((ctx.P.filter fun v => ctx.d4 v = 1) \ ctx.F).card +
              (ctx.P.filter fun v => ctx.d4 v = 0).card = 6 := by
            have h1 := card_inter_add_card_sdiff (ctx.P.filter fun v => ctx.d4 v = 1) ctx.F
            have hu : (ctx.P.filter fun v => ctx.d4 v = 0) ∪ (ctx.P.filter fun v => ctx.d4 v = 1) = ctx.P := by
              ext v; simp only [mem_union, mem_filter]; constructor
              · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
              · intro hv; have := ctx.P_q_le3 hv; by_cases h0 : ctx.d4 v = 0; exact Or.inl ⟨hv, h0⟩; exact Or.inr ⟨hv, by omega⟩
            have hd : Disjoint (ctx.P.filter fun v => ctx.d4 v = 0) (ctx.P.filter fun v => ctx.d4 v = 1) :=
              disjoint_left.mpr fun v h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
            have h2 := card_union_of_disjoint hd; rw [hu, hP6eq] at h2; omega
          omega
        have hsw := ctx.sumW_eq_need; omega
    · -- W c0 = 9, Low.card = 2 => htight_of_Low holds!
      -- A c0 disjoint from A cL1 (|A cL1| >= 5) => P = 6, |A c0| = 1 (w c0 = 8, a c0 = 2), |A cL1| = 5 (w cL1 = 4, W cL1 = 9, a cL1 = 1)!
      have hW0_eq9 : ctx.W c0 = 9 := by omega
      have htight := htight_of_Low (by omega)
      have hA0_notL1 : ∀ v ∈ ctx.A c0, v ∉ ctx.S cL1 ∧ v ∉ ctx.A cL1 := fun v hvA => by
        have hcov : ∀ cL ∈ Low, v ∈ ctx.S cL ∨ v ∈ ctx.A cL := fun cL hcL => by
          have hWlt := (mem_filter.mp hcL).2; have hwL4 := (mem_filter.mp (mem_filter.mp hcL).1).2
          by_contra hne; push Not at hne
          have hav := ctx.avail_light_ge2 (ctx.hAsub c0 hvA) hwL4 hne.1
          have hm := ctx.moveH hvA hne.1 hne.2 (by omega) hw0_ge6 hwL4; omega
        have hneL1Low : cL1 ∉ Low := (mem_sdiff.mp hcL1_m).2
        have hS_lb : (Low.filter fun cL => v ∈ ctx.S cL).card ≤ ctx.Hbonus v c0 := by
          have hsub : Low.filter (fun cL => v ∈ ctx.S cL) ⊆
              univ.filter fun x : Fin 7 => x ≠ c0 ∧ v ∈ ctx.S x ∧
                (ctx.w x ≤ 4 ∨ ∃ A : ↑ctx.L3, ctx.c3 A = x ∧ v ∈ A.1 ∧ ctx.w c0 + A.1.card < ctx.w x) := fun cL hcL =>
            mem_filter.mpr ⟨mem_univ cL, fun h => hLight_out cL (mem_filter.mp (mem_filter.mp hcL).1).1 (h ▸ hc0U),
              (mem_filter.mp hcL).2, Or.inl (mem_filter.mp (mem_filter.mp (mem_filter.mp hcL).1).1).2⟩
          exact (card_le_card hsub).trans (ctx.Hbonus_ge_light_and_heavy v c0)
        have hA_lb : (Low.filter fun cL => v ∈ ctx.A cL).card ≤ ctx.saved U v := by
          have hsub : Low.filter (fun cL => v ∈ ctx.A cL) ⊆ univ.filter fun x : Fin 7 => x ∉ U ∧ v ∈ ctx.A x :=
            fun cL hcL => mem_filter.mpr ⟨mem_univ cL, hLight_out cL (mem_filter.mp (mem_filter.mp hcL).1).1, (mem_filter.mp hcL).2⟩
          exact card_le_card hsub
        have h2le : 2 ≤ (Low.filter fun cL => v ∈ ctx.S cL).card + (Low.filter fun cL => v ∈ ctx.A cL).card := by
          have hsub : Low ⊆ (Low.filter fun cL => v ∈ ctx.S cL) ∪ (Low.filter fun cL => v ∈ ctx.A cL) :=
            fun cL hcL => by rcases hcov cL hcL with hS | hA; exact mem_union_left _ (mem_filter.mpr ⟨hcL, hS⟩); exact mem_union_right _ (mem_filter.mpr ⟨hcL, hA⟩)
          have := (card_le_card hsub).trans (card_union_le _ _); omega
        refine ⟨fun hvS => ?_, fun hvAL => ?_⟩
        · have hS1 : (Low.filter fun cL => v ∈ ctx.S cL).card + 1 ≤ ctx.Hbonus v c0 := by
            have hsub : insert cL1 (Low.filter fun cL => v ∈ ctx.S cL) ⊆
                univ.filter fun x : Fin 7 => x ≠ c0 ∧ v ∈ ctx.S x ∧
                  (ctx.w x ≤ 4 ∨ ∃ A : ↑ctx.L3, ctx.c3 A = x ∧ v ∈ A.1 ∧ ctx.w c0 + A.1.card < ctx.w x) :=
              insert_subset (mem_filter.mpr ⟨mem_univ cL1, fun h => hLight_out cL1 hcL1L (h ▸ hc0U), hvS, Or.inl (mem_filter.mp hcL1L).2⟩)
                fun cL hcL => mem_filter.mpr ⟨mem_univ cL, fun h => hLight_out cL (mem_filter.mp (mem_filter.mp hcL).1).1 (h ▸ hc0U),
                  (mem_filter.mp hcL).2, Or.inl (mem_filter.mp (mem_filter.mp (mem_filter.mp hcL).1).1).2⟩
            have hnot : cL1 ∉ Low.filter fun cL => v ∈ ctx.S cL := fun h => hneL1Low (mem_filter.mp h).1
            have hc := (card_le_card hsub).trans (ctx.Hbonus_ge_light_and_heavy v c0)
            rw [card_insert_of_notMem hnot] at hc; exact hc
          have := (htight v hvA).2; omega
        · have hA1 : (Low.filter fun cL => v ∈ ctx.A cL).card + 1 ≤ ctx.saved U v := by
            have hsub : insert cL1 (Low.filter fun cL => v ∈ ctx.A cL) ⊆ univ.filter fun x : Fin 7 => x ∉ U ∧ v ∈ ctx.A x :=
              insert_subset (mem_filter.mpr ⟨mem_univ cL1, hLight_out cL1 hcL1L, hvAL⟩)
                fun cL hcL => mem_filter.mpr ⟨mem_univ cL, hLight_out cL (mem_filter.mp (mem_filter.mp hcL).1).1, (mem_filter.mp hcL).2⟩
            have hnot : cL1 ∉ Low.filter fun cL => v ∈ ctx.A cL := fun h => hneL1Low (mem_filter.mp h).1
            have hc := card_le_card hsub; rw [card_insert_of_notMem hnot] at hc; exact hc
          have := (htight v hvA).2; omega
      have hdisj0L1 : Disjoint (ctx.A c0) (ctx.A cL1) := disjoint_left.mpr fun v hv0 hv1 => (hA0_notL1 v hv0).2 hv1
      have h0L1_le : (ctx.A c0).card + (ctx.A cL1).card ≤ 6 := by
        rw [← card_union_of_disjoint hdisj0L1]; exact (card_le_card (union_subset (ctx.hAsub c0) (ctx.hAsub cL1))).trans hP6
      have hA0_1 : (ctx.A c0).card = 1 := by omega
      have hAL1_5eq : (ctx.A cL1).card = 5 := by omega
      have hw0_8 : ctx.w c0 = 8 := by dsimp only [W] at hW0_eq9; omega
      have ha0_2 : ctx.a c0 = 2 := by have := (hHchar c0 hc0H).2.1; omega
      have hwL1_4 : ctx.w cL1 = 4 := by have := (mem_filter.mp hcL1L).2; dsimp only [W] at hWL1_ge; omega
      have hWL1_9 : ctx.W cL1 = 9 := by dsimp only [W]; omega
      have haL1_1 : ctx.a cL1 = 1 := by have := ctx.hlight_sing cL1 (by omega); have := ctx.hcnt_ab cL1; have := ctx.hw_ab cL1; omega
      obtain ⟨v0, hv0eq⟩ := card_eq_one.mp hA0_1
      have hv0A0 : v0 ∈ ctx.A c0 := hv0eq ▸ mem_singleton_self v0
      obtain ⟨c1, hc1U, hne10, hsub1⟩ := hU_ge2_of_A1 c0 hc0U hA0_1
      have hv0A1 : v0 ∈ ctx.A c1 := hsub1 hv0A0
      have hc1H := hU_H hc1U
      have hW1_ge9 := hU_ge_W0_4 c1 hc1U
      have hW1_le9 : ctx.W c1 ≤ 9 := by
        have hnot := hA0_notL1 v0 hv0A0
        have hav := ctx.avail_light_ge2 (ctx.hAsub c0 hv0A0) (by omega) hnot.1
        have hm := ctx.moveH hv0A1 hnot.1 hnot.2 (by omega) (mem_filter.mp hc1H).2 (by omega); omega
      have hW1_eq9 : ctx.W c1 = 9 := by omega
      -- Same htight for c1 (W c1 = 9, Low.card = 2) => A c1 disjoint from A cL1 => A c1 = {v0} => w c1 = 8, a c1 = 2!
      have hst1 : ∀ v ∈ ctx.A c1, v ∉ ctx.F ∧ ctx.Hbonus v c1 + ctx.saved U v = 2 := by
        have hdb1 : ∀ v ∈ ctx.A c1, 2 ≤ ctx.Hbonus v c1 + ctx.saved U v := fun v hvA => by
          have hsub : Low ⊆ univ.filter fun x : Fin 7 => x ∉ U ∧ ctx.w x ≤ 4 ∧
              (ctx.W x + 2 ≤ ctx.W c1 ∨ (6 ≤ ctx.w c1 ∧ ctx.W x + 1 ≤ ctx.W c1)) := fun cL hcL =>
            mem_filter.mpr ⟨mem_univ cL, hLight_out cL (mem_filter.mp hcL).1, (mem_filter.mp (mem_filter.mp hcL).1).2,
              Or.inr ⟨(mem_filter.mp hc1H).2, by have := (mem_filter.mp hcL).2; omega⟩⟩
          exact (by omega : 2 ≤ Low.card).trans ((card_le_card hsub).trans (ctx.double_bonus_of_light_out hc1U hvA))
        have hge1 : ∀ v ∈ ctx.A c1, (ctx.A c1).card - 1 ≤ ctx.score U c1 v := fun v hv => by
          have hms := ctx.master_score hc1U hv; have := hdb1 v hv; dsimp only [W] at hW1_eq9; omega
        have heq1 : ∀ v ∈ ctx.A c1, ctx.score U c1 v = (ctx.A c1).card - 1 := by
          by_contra hex; push Not at hex
          obtain ⟨vx, hvxA, hvxne⟩ := hex
          have hvxge : (ctx.A c1).card ≤ ctx.score U c1 vx := by have := hge1 vx hvxA; omega
          exact hno c1 hc1U (Or.inl fun b => by
            by_cases hbr : (ctx.A c1).card ≤ b
            · exact (card_le_card (filter_subset _ _)).trans hbr
            · by_cases hbe : b = (ctx.A c1).card - 1
              · have hsub : (ctx.A c1).filter (fun v => ctx.score U c1 v ≤ b) ⊆ (ctx.A c1).erase vx := fun v hv =>
                  mem_erase.mpr ⟨fun h => by subst h; have := (mem_filter.mp hv).2; omega, (mem_filter.mp hv).1⟩
                have hc := card_le_card hsub; rw [card_erase_of_mem hvxA] at hc; omega
              · have h0 : ((ctx.A c1).filter fun v => ctx.score U c1 v ≤ b).card = 0 := by
                  rw [card_eq_zero, eq_empty_iff_forall_notMem]
                  intro v hv; have := hge1 v (mem_filter.mp hv).1; have := (mem_filter.mp hv).2; omega
                omega)
        intro v hv
        have hms := ctx.master_score hc1U hv; have := hdb1 v hv; have := heq1 v hv
        have hA1_pos : 1 ≤ (ctx.A c1).card := card_pos.mpr ⟨v, hv⟩
        dsimp only [W] at hW1_eq9
        have hnF : v ∉ ctx.F := fun hF => by rw [if_pos hF] at hms; omega
        rw [if_neg hnF] at hms; exact ⟨hnF, by omega⟩
      have hdisj1L1 : Disjoint (ctx.A c1) (ctx.A cL1) := disjoint_left.mpr fun v hv1 hvL1 => by
        have hcov : ∀ cL ∈ Low, v ∈ ctx.S cL ∨ v ∈ ctx.A cL := fun cL hcL => by
          have hWlt := (mem_filter.mp hcL).2; have hwL4 := (mem_filter.mp (mem_filter.mp hcL).1).2
          by_contra hne; push Not at hne
          have hav := ctx.avail_light_ge2 (ctx.hAsub c1 hv1) hwL4 hne.1
          have hm := ctx.moveH hv1 hne.1 hne.2 (by omega) (mem_filter.mp hc1H).2 hwL4; omega
        have hS_lb : (Low.filter fun cL => v ∈ ctx.S cL).card ≤ ctx.Hbonus v c1 := by
          have hsub : Low.filter (fun cL => v ∈ ctx.S cL) ⊆
              univ.filter fun x : Fin 7 => x ≠ c1 ∧ v ∈ ctx.S x ∧
                (ctx.w x ≤ 4 ∨ ∃ A : ↑ctx.L3, ctx.c3 A = x ∧ v ∈ A.1 ∧ ctx.w c1 + A.1.card < ctx.w x) := fun cL hcL =>
            mem_filter.mpr ⟨mem_univ cL, fun h => hLight_out cL (mem_filter.mp (mem_filter.mp hcL).1).1 (h ▸ hc1U),
              (mem_filter.mp hcL).2, Or.inl (mem_filter.mp (mem_filter.mp (mem_filter.mp hcL).1).1).2⟩
          exact (card_le_card hsub).trans (ctx.Hbonus_ge_light_and_heavy v c1)
        have hA1 : (Low.filter fun cL => v ∈ ctx.A cL).card + 1 ≤ ctx.saved U v := by
          have hsub : insert cL1 (Low.filter fun cL => v ∈ ctx.A cL) ⊆ univ.filter fun x : Fin 7 => x ∉ U ∧ v ∈ ctx.A x :=
            insert_subset (mem_filter.mpr ⟨mem_univ cL1, hLight_out cL1 hcL1L, hvL1⟩)
              fun cL hcL => mem_filter.mpr ⟨mem_univ cL, hLight_out cL (mem_filter.mp (mem_filter.mp hcL).1).1, (mem_filter.mp hcL).2⟩
          have hnot : cL1 ∉ Low.filter fun cL => v ∈ ctx.A cL := fun h => (mem_sdiff.mp hcL1_m).2 (mem_filter.mp h).1
          have hc := card_le_card hsub; rw [card_insert_of_notMem hnot] at hc; exact hc
        have h2le : 2 ≤ (Low.filter fun cL => v ∈ ctx.S cL).card + (Low.filter fun cL => v ∈ ctx.A cL).card := by
          have hsub : Low ⊆ (Low.filter fun cL => v ∈ ctx.S cL) ∪ (Low.filter fun cL => v ∈ ctx.A cL) :=
            fun cL hcL => by rcases hcov cL hcL with hS | hA; exact mem_union_left _ (mem_filter.mpr ⟨hcL, hS⟩); exact mem_union_right _ (mem_filter.mpr ⟨hcL, hA⟩)
          have := (card_le_card hsub).trans (card_union_le _ _); omega
        have := (hst1 v hv1).2; omega
      have hA1_1 : (ctx.A c1).card = 1 := by
        have hle := card_le_card (union_subset (ctx.hAsub c1) (ctx.hAsub cL1))
        rw [card_union_of_disjoint hdisj1L1] at hle; have := card_pos.mpr ⟨v0, hv0A1⟩; omega
      have hw1_8 : ctx.w c1 = 8 := by dsimp only [W] at hW1_eq9; omega
      have ha1_2 : ctx.a c1 = 2 := by have := (hHchar c1 hc1H).2.1; omega
      -- Now a c0 = 2, a c1 = 2, a cL1 = 1 ALREADY uses all 5 of sum a!
      -- So EVERY other color c ∉ {c0, c1, cL1} has a c = 0!
      have hother_a0 : ∀ c : Fin 7, c ≠ c0 → c ≠ c1 → c ≠ cL1 → ctx.a c = 0 := fun c hn0 hn1 hnL1 => by
        have hsub4 : insert c (insert c0 (insert c1 {cL1})) ⊆ (univ : Finset (Fin 7)) := subset_univ _
        have hle := sum_le_sum_of_subset (f := ctx.a) hsub4
        rw [ctx.hsum_a] at hle
        have hneL0 : c0 ≠ cL1 := fun h => hLight_out cL1 hcL1L (h ▸ hc0U)
        have hneL1 : c1 ≠ cL1 := fun h => hLight_out cL1 hcL1L (h ▸ hc1U)
        rw [sum_insert (fun h => by
              rcases mem_insert.mp h with rfl | h'; exact hn0 rfl
              rcases mem_insert.mp h' with rfl | h''; exact hn1 rfl; exact hnL1 (mem_singleton.mp h'')),
            sum_insert (fun h => by rcases mem_insert.mp h with rfl | h'; exact hne10 rfl; exact hneL0 (mem_singleton.mp h')),
            sum_insert (notMem_singleton.mpr hneL1), sum_singleton] at hle; omega
      -- Hence cLow1, cLow2 have w = 3, and the other 2 Heavy colors c2, c3 have w = 6!
      have hwLow1_3 : ctx.w cLow1 = 3 := by
        have hneL : cLow1 ≠ cL1 := fun h => (mem_sdiff.mp hcL1_m).2 (h ▸ hcLow1)
        have ha0 := hother_a0 cLow1 (fun h => hLight_out cLow1 hcLow1L (h ▸ hc0U)) (fun h => hLight_out cLow1 hcLow1L (h ▸ hc1U)) hneL
        have := ctx.hlight_sing cLow1 (mem_filter.mp hcLow1L).2; have := ctx.hcnt_ab cLow1; have := ctx.hw_ab cLow1; omega
      have hwLow2_3 : ctx.w cLow2 = 3 := by
        have hneL : cLow2 ≠ cL1 := fun h => (mem_sdiff.mp hcL1_m).2 (h ▸ hcLow2)
        have ha0 := hother_a0 cLow2 (fun h => hLight_out cLow2 hcLow2L (h ▸ hc0U)) (fun h => hLight_out cLow2 hcLow2L (h ▸ hc1U)) hneL
        have := ctx.hlight_sing cLow2 (mem_filter.mp hcLow2L).2; have := ctx.hcnt_ab cLow2; have := ctx.hw_ab cLow2; omega
      -- Also NO cH ∈ Heavy \ {c0, c1} can be in U (else W cH >= 9 and w cH = 6 => |A cH| >= 3,
      -- while if v0 ∈ A cH then moveH(cH -> cL1) gives W cH <= 9 => W cH = 9 => A cH ∩ A cL1 = empty => 3 + 5 > 6)!
      -- Wait: even if v0 ∉ A cH, we only need v0 ∉ A cH for ALL cH ∈ Heavy \ {c0, c1}!
      have hv0_not_otherH : ∀ cH ∈ ctx.Heavy, cH ≠ c0 → cH ≠ c1 → v0 ∉ ctx.A cH := fun cH hcHH hn0 hn1 hv0AH => by
        have hwH6 : ctx.w cH = 6 := by
          have ha0 := hother_a0 cH hn0 hn1 (fun h => by subst h; have := (mem_filter.mp hcHH).2; omega)
          have := (hHchar cH hcHH).2.1; omega
        by_cases hcHU : cH ∈ U
        · have hWH9 := hU_ge_W0_4 cH hcHU
          have hWHle9 : ctx.W cH ≤ 9 := by
            have hnot := hA0_notL1 v0 hv0A0
            have hav := ctx.avail_light_ge2 (ctx.hAsub c0 hv0A0) (by omega) hnot.1
            have hm := ctx.moveH hv0AH hnot.1 hnot.2 (by omega) (by omega) (by omega); omega
          have hWH_eq9 : ctx.W cH = 9 := by omega
          -- Then hdb for cH gives 2 <= Hbonus + saved on all v ∈ A cH, and since |A cH| = 3 and |A cL1| = 5 in P (<= 6),
          -- |A cH ∩ A cL1| >= 2, giving >= 2 vertices in A cH with saved + Hbonus >= 3 => score >= 3 = |A cH| (wait, at least 1 vertex gives Hall!)
          have hAH3 : (ctx.A cH).card = 3 := by dsimp only [W] at hWH_eq9; omega
          have hinter : (ctx.A cH ∩ ctx.A cL1).Nonempty := by
            have hu := card_union_add_card_inter (ctx.A cH) (ctx.A cL1)
            have hle6 : (ctx.A cH ∪ ctx.A cL1).card ≤ 6 := (card_le_card (union_subset (ctx.hAsub cH) (ctx.hAsub cL1))).trans hP6
            exact card_pos.mp (by omega)
          obtain ⟨vx, hvx⟩ := hinter
          have hvxAH := (mem_inter.mp hvx).1; have hvxAL1 := (mem_inter.mp hvx).2
          have hdbH : ∀ v ∈ ctx.A cH, 2 ≤ ctx.Hbonus v cH + ctx.saved U v := fun v hvA => by
            have hsub : Low ⊆ univ.filter fun x : Fin 7 => x ∉ U ∧ ctx.w x ≤ 4 ∧
                (ctx.W x + 2 ≤ ctx.W cH ∨ (6 ≤ ctx.w cH ∧ ctx.W x + 1 ≤ ctx.W cH)) := fun cL hcL =>
              mem_filter.mpr ⟨mem_univ cL, hLight_out cL (mem_filter.mp hcL).1, (mem_filter.mp (mem_filter.mp hcL).1).2,
                Or.inr ⟨by omega, by have := (mem_filter.mp hcL).2; omega⟩⟩
            exact (by omega : 2 ≤ Low.card).trans ((card_le_card hsub).trans (ctx.double_bonus_of_light_out hcHU hvA))
          have hvx_bs3 : 3 ≤ ctx.Hbonus vx cH + ctx.saved U vx := by
            have hcov : ∀ cL ∈ Low, vx ∈ ctx.S cL ∨ vx ∈ ctx.A cL := fun cL hcL => by
              have hWlt := (mem_filter.mp hcL).2; have hwL4 := (mem_filter.mp (mem_filter.mp hcL).1).2
              by_contra hne; push Not at hne
              have hav := ctx.avail_light_ge2 (ctx.hAsub cH hvxAH) hwL4 hne.1
              have hm := ctx.moveH hvxAH hne.1 hne.2 (by omega) (by omega) hwL4; omega
            have hS_lb : (Low.filter fun cL => vx ∈ ctx.S cL).card ≤ ctx.Hbonus vx cH := by
              have hsub : Low.filter (fun cL => vx ∈ ctx.S cL) ⊆
                  univ.filter fun x : Fin 7 => x ≠ cH ∧ vx ∈ ctx.S x ∧
                    (ctx.w x ≤ 4 ∨ ∃ A : ↑ctx.L3, ctx.c3 A = x ∧ vx ∈ A.1 ∧ ctx.w cH + A.1.card < ctx.w x) := fun cL hcL =>
                mem_filter.mpr ⟨mem_univ cL, fun h => hLight_out cL (mem_filter.mp (mem_filter.mp hcL).1).1 (h ▸ hcHU),
                  (mem_filter.mp hcL).2, Or.inl (mem_filter.mp (mem_filter.mp (mem_filter.mp hcL).1).1).2⟩
              exact (card_le_card hsub).trans (ctx.Hbonus_ge_light_and_heavy vx cH)
            have hA1 : (Low.filter fun cL => vx ∈ ctx.A cL).card + 1 ≤ ctx.saved U vx := by
              have hsub : insert cL1 (Low.filter fun cL => vx ∈ ctx.A cL) ⊆ univ.filter fun x : Fin 7 => x ∉ U ∧ vx ∈ ctx.A x :=
                insert_subset (mem_filter.mpr ⟨mem_univ cL1, hLight_out cL1 hcL1L, hvxAL1⟩)
                  fun cL hcL => mem_filter.mpr ⟨mem_univ cL, hLight_out cL (mem_filter.mp (mem_filter.mp hcL).1).1, (mem_filter.mp hcL).2⟩
              have hnot : cL1 ∉ Low.filter fun cL => vx ∈ ctx.A cL := fun h => (mem_sdiff.mp hcL1_m).2 (mem_filter.mp h).1
              have hc := card_le_card hsub; rw [card_insert_of_notMem hnot] at hc; exact hc
            have h2le : 2 ≤ (Low.filter fun cL => vx ∈ ctx.S cL).card + (Low.filter fun cL => vx ∈ ctx.A cL).card := by
              have hsub : Low ⊆ (Low.filter fun cL => vx ∈ ctx.S cL) ∪ (Low.filter fun cL => vx ∈ ctx.A cL) :=
                fun cL hcL => by rcases hcov cL hcL with hS | hA; exact mem_union_left _ (mem_filter.mpr ⟨hcL, hS⟩); exact mem_union_right _ (mem_filter.mpr ⟨hcL, hA⟩)
              have := (card_le_card hsub).trans (card_union_le _ _); omega
            omega
          have hge2 : ∀ v ∈ ctx.A cH, 2 ≤ ctx.score U cH v := fun v hv => by
            have hms := ctx.master_score hcHU hv; have := hdbH v hv; omega
          have hvx3 : 3 ≤ ctx.score U cH vx := by
            have hms := ctx.master_score hcHU hvxAH; omega
          exact hno cH hcHU (Or.inl fun b => by
            by_cases hbr : 3 ≤ b
            · exact (card_le_card (filter_subset _ _)).trans (by omega)
            · by_cases hb2 : b = 2
              · have hsub : (ctx.A cH).filter (fun v => ctx.score U cH v ≤ b) ⊆ (ctx.A cH).erase vx := fun v hv =>
                  mem_erase.mpr ⟨fun h => by subst h; have := (mem_filter.mp hv).2; omega, (mem_filter.mp hv).1⟩
                have hc := card_le_card hsub; rw [card_erase_of_mem hvxAH, hAH3] at hc; omega
              · have h0 : ((ctx.A cH).filter fun v => ctx.score U cH v ≤ b).card = 0 := by
                  rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro v hv
                  have := hge2 v (mem_filter.mp hv).1; have := (mem_filter.mp hv).2; omega
                omega)
        · -- cH ∉ U => cH adds +1 to saved U v0 on top of Low (2), contradicting htight = 2!
          have hcov : ∀ cL ∈ Low, v0 ∈ ctx.S cL ∨ v0 ∈ ctx.A cL := fun cL hcL => by
            have hWlt := (mem_filter.mp hcL).2; have hwL4 := (mem_filter.mp (mem_filter.mp hcL).1).2
            by_contra hne; push Not at hne
            have hav := ctx.avail_light_ge2 (ctx.hAsub c0 hv0A0) hwL4 hne.1
            have hm := ctx.moveH hv0A0 hne.1 hne.2 (by omega) (by omega) hwL4; omega
          have hS_lb : (Low.filter fun cL => v0 ∈ ctx.S cL).card ≤ ctx.Hbonus v0 c0 := by
            have hsub : Low.filter (fun cL => v0 ∈ ctx.S cL) ⊆
                univ.filter fun x : Fin 7 => x ≠ c0 ∧ v0 ∈ ctx.S x ∧
                  (ctx.w x ≤ 4 ∨ ∃ A : ↑ctx.L3, ctx.c3 A = x ∧ v0 ∈ A.1 ∧ ctx.w c0 + A.1.card < ctx.w x) := fun cL hcL =>
              mem_filter.mpr ⟨mem_univ cL, fun h => hLight_out cL (mem_filter.mp (mem_filter.mp hcL).1).1 (h ▸ hc0U),
                (mem_filter.mp hcL).2, Or.inl (mem_filter.mp (mem_filter.mp (mem_filter.mp hcL).1).1).2⟩
            exact (card_le_card hsub).trans (ctx.Hbonus_ge_light_and_heavy v0 c0)
          have hA1 : (Low.filter fun cL => v0 ∈ ctx.A cL).card + 1 ≤ ctx.saved U v0 := by
            have hsub : insert cH (Low.filter fun cL => v0 ∈ ctx.A cL) ⊆ univ.filter fun x : Fin 7 => x ∉ U ∧ v0 ∈ ctx.A x :=
              insert_subset (mem_filter.mpr ⟨mem_univ cH, hcHU, hv0AH⟩)
                fun cL hcL => mem_filter.mpr ⟨mem_univ cL, hLight_out cL (mem_filter.mp (mem_filter.mp hcL).1).1, (mem_filter.mp hcL).2⟩
            have hnot : cH ∉ Low.filter fun cL => v0 ∈ ctx.A cL := fun h => by
              have := (mem_filter.mp (mem_filter.mp (mem_filter.mp h).1).1).2; omega
            have hc := card_le_card hsub; rw [card_insert_of_notMem hnot] at hc; exact hc
          have h2le : 2 ≤ (Low.filter fun cL => v0 ∈ ctx.S cL).card + (Low.filter fun cL => v0 ∈ ctx.A cL).card := by
            have hsub : Low ⊆ (Low.filter fun cL => v0 ∈ ctx.S cL) ∪ (Low.filter fun cL => v0 ∈ ctx.A cL) :=
              fun cL hcL => by rcases hcov cL hcL with hS | hA; exact mem_union_left _ (mem_filter.mpr ⟨hcL, hS⟩); exact mem_union_right _ (mem_filter.mpr ⟨hcL, hA⟩)
            have := (card_le_card hsub).trans (card_union_le _ _); omega
          have := (htight v0 hv0A0).2; omega
      -- Now v0 is ONLY in A c for c ∈ {c0, c1, cLow1, cLow2}!
      have hnd_v0_le : ctx.need v0 ≤ 2 + (Low.filter fun cL => v0 ∈ ctx.A cL).card := by
        rw [← ctx.hAdeg v0 (ctx.hAsub c0 hv0A0)]
        have hsub : univ.filter (fun c : Fin 7 => v0 ∈ ctx.A c) ⊆ {c0, c1} ∪ (Low.filter fun cL => v0 ∈ ctx.A cL) := fun c hc => by
          have hvA := (mem_filter.mp hc).2
          rcases ctx.hw_split c with h4 | h6
          · by_cases hL1 : c = cL1
            · exact absurd (hL1 ▸ hvA) (hA0_notL1 v0 hv0A0).2
            · have hcLow : c ∈ Low := by
                by_contra hnL
                have hmem : c ∈ ctx.Light \ Low := mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ c, h4⟩, hnL⟩
                exact hL1 (mem_singleton.mp (hcL1_eq ▸ hmem))
              exact mem_union_right _ (mem_filter.mpr ⟨hcLow, hvA⟩)
          · by_cases h0 : c = c0; exact mem_union_left _ (mem_insert.mpr (Or.inl h0))
            by_cases h1 : c = c1; exact mem_union_left _ (mem_insert.mpr (Or.inr (mem_singleton.mpr h1)))
            exact absurd hvA (hv0_not_otherH c (mem_filter.mpr ⟨mem_univ c, h6⟩) h0 h1)
        have hle := (card_le_card hsub).trans (card_union_le _ _); rw [card_pair hne10.symm] at hle; exact hle
      -- Also Hbonus v0 c0 + saved U v0 = 2, and Hbonus v0 c1 + saved U v0 = 2!
      -- Split on whether v0 ∈ S cLow1 ∧ v0 ∈ S cLow2:
      have hpair_lb := ctx.Hbonus_heavy4_pair_lb hne10.symm (hHchar c0 hc0H).1 (hHchar c1 hc1H).1 hv0A0 hv0A1
      have hnd_eq : ctx.need v0 = ctx.d2 v0 - 5 := by
        have hnd := ctx.hneed_def v0; rw [if_pos (ctx.hAsub c0 hv0A0), if_neg (htight v0 hv0A0).1] at hnd; exact hnd
      have hcov_Low : ∀ cL ∈ Low, v0 ∈ ctx.S cL ∨ v0 ∈ ctx.A cL := fun cL hcL => by
        have hWlt := (mem_filter.mp hcL).2; have hwL4 := (mem_filter.mp (mem_filter.mp hcL).1).2
        by_contra hne; push Not at hne
        have hav := ctx.avail_light_ge2 (ctx.hAsub c0 hv0A0) hwL4 hne.1
        have hm := ctx.moveH hv0A0 hne.1 hne.2 (by omega) (by omega) hwL4; omega
      by_cases hbothS : v0 ∈ ctx.S cLow1 ∧ v0 ∈ ctx.S cLow2
      · -- Both cLow1, cLow2 have v0 ∈ S => v0 ∉ A cLow1, A cLow2 => need v0 = 2 => d2 v0 = 7!
        -- Yet v0 ∈ S cLow1 (3-block!) AND v0 ∈ S cLow2 (3-block!) => d3 v0 >= 2 => d2 v0 ∈ {6, 8}, contradicts d2 v0 = 7!
        have hAL0 : (Low.filter fun cL => v0 ∈ ctx.A cL).card = 0 := by
          rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro c hc
          have hcL := (mem_filter.mp hc).1; have hvA := (mem_filter.mp hc).2
          rw [hLow_pair] at hcL
          rcases mem_insert.mp hcL with hEq | h'
          · rw [hEq] at hvA; exact (ctx.hAval cLow1 v0 hvA).1 hbothS.1
          · rw [mem_singleton.mp h'] at hvA; exact (ctx.hAval cLow2 v0 hvA).1 hbothS.2
        have hnd2 : ctx.need v0 = 2 := by
          have hge2 : 2 ≤ ctx.need v0 := by
            rw [← ctx.hAdeg v0 (ctx.hAsub c0 hv0A0)]
            have hsub : ({c0, c1} : Finset (Fin 7)) ⊆ univ.filter fun c => v0 ∈ ctx.A c :=
              insert_subset (mem_filter.mpr ⟨mem_univ c0, hv0A0⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ c1, hv0A1⟩))
            exact (by rw [card_pair hne10.symm] : 2 ≤ ({c0, c1} : Finset (Fin 7)).card).trans (card_le_card hsub)
          omega
        -- Both cLow1, cLow2 are distinct 3-blocks containing v0 => 2 <= d3 v0 => d2 v0 is even, contradicts d2 v0 = 7!
        have h3blk : ∀ cL ∈ ctx.Light, ctx.w cL = 3 → v0 ∈ ctx.S cL → ∃ B : ↑ctx.L3, ctx.c3 B = cL ∧ B.1.card = 3 ∧ v0 ∈ B.1 :=
          fun cL _ hw3 hvS => by
            obtain ⟨B, hBeq⟩ := card_eq_one.mp (ctx.hlight_sing cL (by omega))
            have hSeq : ctx.S cL = B.1 := by rw [ctx.hS_def cL, hBeq, singleton_biUnion]
            have hBm : B ∈ ctx.L3.attach.filter fun A => ctx.c3 A = cL := hBeq ▸ mem_singleton_self B
            exact ⟨B, (mem_filter.mp hBm).2, by rw [ctx.hw_def cL, hSeq] at hw3; exact hw3, hSeq ▸ hvS⟩
        obtain ⟨B1, hcB1, hB1_3, hvB1⟩ := h3blk cLow1 hcLow1L hwLow1_3 hbothS.1
        obtain ⟨B2, hcB2, hB2_3, hvB2⟩ := h3blk cLow2 hcLow2L hwLow2_3 hbothS.2
        have hneB : B1.1 ≠ B2.1 := fun h => hneLow (by rw [← hcB1, ← hcB2]; congr 1; exact Subtype.ext h)
        have hd3_2 : 2 ≤ ctx.d3 v0 := by
          have hsub : ({B1.1, B2.1} : Finset (Finset (Fin 13))) ⊆ ctx.L.filter fun b => b.card = 3 ∧ v0 ∈ b :=
            insert_subset (mem_filter.mpr ⟨(mem_filter.mp B1.2).1, hB1_3, hvB1⟩)
              (singleton_subset_iff.mpr (mem_filter.mpr ⟨(mem_filter.mp B2.2).1, hB2_3, hvB2⟩))
          exact (by rw [card_pair hneB] : 2 ≤ ({B1.1, B2.1} : Finset (Finset (Fin 13))).card).trans (card_le_card hsub)
        have := ctx.deg12 v0; have := ctx.P_q_le3 (ctx.hAsub c0 hv0A0); omega
      · -- At most 1 of cLow1, cLow2 has v0 ∈ S => Hbonus v0 c0 <= 1 and Hbonus v0 c1 <= 1!
        -- By Hbonus_heavy4_pair_lb: d2 v0 >= 10 => need v0 >= 5, contradicting need v0 <= 4!
        have hnd_le4 : ctx.need v0 ≤ 4 := by
          have hle2 : (Low.filter fun cL => v0 ∈ ctx.A cL).card ≤ 2 := (card_le_card (filter_subset _ _)).trans (by omega)
          omega
        by_cases hS1 : v0 ∈ ctx.S cLow1
        · have hnS2 : v0 ∉ ctx.S cLow2 := fun h => hbothS ⟨hS1, h⟩
          have hA2 : v0 ∈ ctx.A cLow2 := (hcov_Low cLow2 hcLow2).resolve_left hnS2
          have hsav1 : 1 ≤ ctx.saved U v0 := card_pos.mpr ⟨cLow2, mem_filter.mpr ⟨mem_univ cLow2, hLight_out cLow2 hcLow2L, hA2⟩⟩
          have hHb0_1 : ctx.Hbonus v0 c0 = 1 := by
            have h1 : 1 ≤ (univ.filter fun x : Fin 7 => x ≠ c0 ∧ v0 ∈ ctx.S x ∧
                (ctx.w x ≤ 4 ∨ ∃ A : ↑ctx.L3, ctx.c3 A = x ∧ v0 ∈ A.1 ∧ ctx.w c0 + A.1.card < ctx.w x)).card :=
              card_pos.mpr ⟨cLow1, mem_filter.mpr ⟨mem_univ cLow1, fun h => hLight_out cLow1 hcLow1L (h ▸ hc0U), hS1, Or.inl (by omega)⟩⟩
            have := ctx.Hbonus_ge_light_and_heavy v0 c0; have := (htight v0 hv0A0).2; omega
          have hHb1_1 : ctx.Hbonus v0 c1 = 1 := by
            have h1 : 1 ≤ (univ.filter fun x : Fin 7 => x ≠ c1 ∧ v0 ∈ ctx.S x ∧
                (ctx.w x ≤ 4 ∨ ∃ A : ↑ctx.L3, ctx.c3 A = x ∧ v0 ∈ A.1 ∧ ctx.w c1 + A.1.card < ctx.w x)).card :=
              card_pos.mpr ⟨cLow1, mem_filter.mpr ⟨mem_univ cLow1, fun h => hLight_out cLow1 hcLow1L (h ▸ hc1U), hS1, Or.inl (by omega)⟩⟩
            have := ctx.Hbonus_ge_light_and_heavy v0 c1; have := (hst1 v0 hv0A1).2; omega
          have := hpair_lb.2 cLow1 hcLow1L hwLow1_3 hS1 hHb0_1 hHb1_1; omega
        · by_cases hS2 : v0 ∈ ctx.S cLow2
          · have hA1 : v0 ∈ ctx.A cLow1 := (hcov_Low cLow1 hcLow1).resolve_left hS1
            have hsav1 : 1 ≤ ctx.saved U v0 := card_pos.mpr ⟨cLow1, mem_filter.mpr ⟨mem_univ cLow1, hLight_out cLow1 hcLow1L, hA1⟩⟩
            have hHb0_1 : ctx.Hbonus v0 c0 = 1 := by
              have h1 : 1 ≤ (univ.filter fun x : Fin 7 => x ≠ c0 ∧ v0 ∈ ctx.S x ∧
                  (ctx.w x ≤ 4 ∨ ∃ A : ↑ctx.L3, ctx.c3 A = x ∧ v0 ∈ A.1 ∧ ctx.w c0 + A.1.card < ctx.w x)).card :=
                card_pos.mpr ⟨cLow2, mem_filter.mpr ⟨mem_univ cLow2, fun h => hLight_out cLow2 hcLow2L (h ▸ hc0U), hS2, Or.inl (by omega)⟩⟩
              have := ctx.Hbonus_ge_light_and_heavy v0 c0; have := (htight v0 hv0A0).2; omega
            have hHb1_1 : ctx.Hbonus v0 c1 = 1 := by
              have h1 : 1 ≤ (univ.filter fun x : Fin 7 => x ≠ c1 ∧ v0 ∈ ctx.S x ∧
                  (ctx.w x ≤ 4 ∨ ∃ A : ↑ctx.L3, ctx.c3 A = x ∧ v0 ∈ A.1 ∧ ctx.w c1 + A.1.card < ctx.w x)).card :=
                card_pos.mpr ⟨cLow2, mem_filter.mpr ⟨mem_univ cLow2, fun h => hLight_out cLow2 hcLow2L (h ▸ hc1U), hS2, Or.inl (by omega)⟩⟩
              have := ctx.Hbonus_ge_light_and_heavy v0 c1; have := (hst1 v0 hv0A1).2; omega
            have := hpair_lb.2 cLow2 hcLow2L hwLow2_3 hS2 hHb0_1 hHb1_1; omega
          · -- Neither in S => BOTH in A => saved U v0 >= 2 => Hbonus v0 c0 = Hbonus v0 c1 = 0 => d2 v0 >= 12!
            have hA1 := (hcov_Low cLow1 hcLow1).resolve_left hS1
            have hA2 := (hcov_Low cLow2 hcLow2).resolve_left hS2
            have hsav2 : 2 ≤ ctx.saved U v0 := by
              have hsub : ({cLow1, cLow2} : Finset (Fin 7)) ⊆ univ.filter fun x => x ∉ U ∧ v0 ∈ ctx.A x :=
                insert_subset (mem_filter.mpr ⟨mem_univ cLow1, hLight_out cLow1 hcLow1L, hA1⟩)
                  (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ cLow2, hLight_out cLow2 hcLow2L, hA2⟩))
              exact (by rw [card_pair hneLow] : 2 ≤ ({cLow1, cLow2} : Finset (Fin 7)).card).trans (card_le_card hsub)
            have hHb0_0 : ctx.Hbonus v0 c0 = 0 := by have := (htight v0 hv0A0).2; omega
            have hHb1_0 : ctx.Hbonus v0 c1 = 0 := by have := (hst1 v0 hv0A1).2; omega
            have := hpair_lb.1 hHb0_0 hHb1_0; omega
  · -- Low.card = 3 (Low = Light, Heavy = 4, W c0 >= 10, |A c0| >= 2)!
    have hLow_le3 : Low.card ≤ 3 := (card_le_card (filter_subset _ _)).trans (by omega)
    have hLow3 : Low.card = 3 := by omega
    have hLow_eq : Low = ctx.Light := eq_of_subset_of_card_le (filter_subset _ _) (by omega)
    have hW0_10 : 10 ≤ ctx.W c0 := by omega
    have hA0_ge2 : 2 ≤ (ctx.A c0).card := by have := (hHchar c0 hc0H).2.2; dsimp only [W] at hW0_10; omega
    -- Universal avail >= 1 helper: for ANY v ∈ P covered by all 3 Light colors + some Heavy A cH',
    -- d2 v + Hbonus v cH >= 9, so avail v cH >= 1 for EVERY cH ∈ Heavy (since w cH <= 8)!
    have havail_Heavy_ge1 : ∀ v ∈ ctx.P, (∀ cL ∈ ctx.Light, v ∈ ctx.S cL ∨ v ∈ ctx.A cL) →
        (∃ cH' ∈ ctx.Heavy, v ∈ ctx.A cH') → ∀ cH ∈ ctx.Heavy, v ∉ ctx.S cH → 1 ≤ ctx.avail v cH :=
      fun v hvP hcovL ⟨cH', hcH'H, hvAH'⟩ cH hcHH hvnotS => by
        have hL_SL : (ctx.Light.filter fun cL => v ∈ ctx.S cL).card ≤ ctx.Hbonus v cH := by
          have hsub : ctx.Light.filter (fun cL => v ∈ ctx.S cL) ⊆
              univ.filter fun x : Fin 7 => x ≠ cH ∧ v ∈ ctx.S x ∧
                (ctx.w x ≤ 4 ∨ ∃ A : ↑ctx.L3, ctx.c3 A = x ∧ v ∈ A.1 ∧ ctx.w cH + A.1.card < ctx.w x) := fun cL hcL =>
            mem_filter.mpr ⟨mem_univ cL, fun h => by subst h; have := (mem_filter.mp (mem_filter.mp hcL).1).2; have := (mem_filter.mp hcHH).2; omega,
              (mem_filter.mp hcL).2, Or.inl (mem_filter.mp (mem_filter.mp hcL).1).2⟩
          exact (card_le_card hsub).trans (ctx.Hbonus_ge_light_and_heavy v cH)
        have hL_AL : (ctx.Light.filter fun cL => v ∈ ctx.A cL).card + 1 ≤ ctx.need v := by
          rw [← ctx.hAdeg v hvP]
          have hsub : insert cH' (ctx.Light.filter fun cL => v ∈ ctx.A cL) ⊆ univ.filter fun c : Fin 7 => v ∈ ctx.A c :=
            insert_subset (mem_filter.mpr ⟨mem_univ cH', hvAH'⟩) fun cL hcL => mem_filter.mpr ⟨mem_univ cL, (mem_filter.mp hcL).2⟩
          have hnot : cH' ∉ ctx.Light.filter fun cL => v ∈ ctx.A cL := fun h => by
            have := (mem_filter.mp (mem_filter.mp h).1).2; have := (mem_filter.mp hcH'H).2; omega
          have hc := card_le_card hsub; rw [card_insert_of_notMem hnot] at hc; exact hc
        have h3le : 3 ≤ (ctx.Light.filter fun cL => v ∈ ctx.S cL).card + (ctx.Light.filter fun cL => v ∈ ctx.A cL).card := by
          have hcov : ctx.Light ⊆ (ctx.Light.filter fun cL => v ∈ ctx.S cL) ∪ (ctx.Light.filter fun cL => v ∈ ctx.A cL) :=
            fun cL hcL => by rcases hcovL cL hcL with hS | hA; exact mem_union_left _ (mem_filter.mpr ⟨hcL, hS⟩); exact mem_union_right _ (mem_filter.mpr ⟨hcL, hA⟩)
          have := (card_le_card hcov).trans (card_union_le _ _); omega
        have hnd := ctx.hneed_def v; rw [if_pos hvP] at hnd
        change ctx.need v = if v ∈ ctx.F then ctx.d2 v - 6 else ctx.d2 v - 5 at hnd
        have hav := ctx.avail_ge_H hvnotS; have hw8 := (hHchar cH hcHH).2.2
        split_ifs at hnd <;> omega
    have hA0_covL : ∀ v ∈ ctx.A c0, ∀ cL ∈ ctx.Light, v ∈ ctx.S cL ∨ v ∈ ctx.A cL := fun v hvA cL hcL => by
      have hWlt := (mem_filter.mp (hLow_eq.symm ▸ hcL)).2
      by_contra hne; push Not at hne
      have hav := ctx.avail_light_ge2 (ctx.hAsub c0 hvA) (mem_filter.mp hcL).2 hne.1
      have hm := ctx.moveH hvA hne.1 hne.2 (by omega) hw0_ge6 (mem_filter.mp hcL).2; omega
    -- Partition Heavy into SmallH (W <= 8) and BigH (W >= 9)!
    let SmallH := ctx.Heavy.filter fun cH => ctx.W cH ≤ 8
    let BigH := ctx.Heavy.filter fun cH => 9 ≤ ctx.W cH
    have hHB_sp : BigH.card + SmallH.card = 4 := by
      have hu : BigH ∪ SmallH = ctx.Heavy := by
        ext c; simp only [BigH, SmallH, mem_union, mem_filter]; constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h; by_cases h9 : 9 ≤ ctx.W c; exact Or.inl ⟨h, h9⟩; exact Or.inr ⟨h, by omega⟩
      have hd : Disjoint BigH SmallH := disjoint_left.mpr fun c h1 h2 => by
        have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
      rw [← card_union_of_disjoint hd, hu, hH4]
    have hc0_Big : c0 ∈ BigH := mem_filter.mpr ⟨hc0H, by omega⟩
    -- Every v ∈ A c0 is covered by every cH ∈ SmallH (since W cH <= 8 < W c0 - 1 and avail >= 1)!
    have hA0_cov_Small : ∀ v ∈ ctx.A c0, ∀ cH ∈ SmallH, v ∈ ctx.S cH ∨ v ∈ ctx.A cH := fun v hvA cH hcH => by
      have hcHH := (mem_filter.mp hcH).1; have hW8 := (mem_filter.mp hcH).2
      by_contra hne; push Not at hne
      have hav := havail_Heavy_ge1 v (ctx.hAsub c0 hvA) (hA0_covL v hvA) ⟨c0, hc0H, hvA⟩ cH hcHH hne.1
      have hm := ctx.move1 hvA hne.1 hne.2 hav; omega
    -- Step A: SmallH.card <= 1! (If >= 2, every v ∈ A c0 is covered by 6 colors => v ∈ W0 and d2 v >= 10 => |W0| >= 3!)
    have hSmall_le1 : SmallH.card ≤ 1 := by
      by_contra h2
      have hA0_W0 : ∀ v ∈ ctx.A c0, ctx.d4 v = 0 ∧ 10 ≤ ctx.d2 v := fun v hvA => by
        have hsub : insert c0 (SmallH ∪ ctx.Light) ⊆ univ.filter fun c : Fin 7 => v ∈ ctx.S c ∨ v ∈ ctx.A c :=
          insert_subset (mem_filter.mpr ⟨mem_univ c0, Or.inr hvA⟩)
            (union_subset (fun cH hcH => mem_filter.mpr ⟨mem_univ cH, hA0_cov_Small v hvA cH hcH⟩)
              (fun cL hcL => mem_filter.mpr ⟨mem_univ cL, hA0_covL v hvA cL hcL⟩))
        have hdSL : Disjoint SmallH ctx.Light := disjoint_left.mpr fun c h1 h2 => disjoint_left.mp hdLH h2 (mem_filter.mp h1).1
        have hc0n : c0 ∉ SmallH ∪ ctx.Light := fun h => by
          rcases mem_union.mp h with hS | hL
          · have := (mem_filter.mp hS).2; omega
          · have := (mem_filter.mp hL).2; omega
        have h6le := card_le_card hsub
        rw [card_insert_of_notMem hc0n, card_union_of_disjoint hdSL, hSA_card v (ctx.hAsub c0 hvA), hL3] at h6le
        have hSA := hSA_eq v (ctx.hAsub c0 hvA); have := ctx.deg12 v
        split_ifs at hSA <;> exact ⟨by omega, by omega⟩
      by_cases hA0_3 : 3 ≤ (ctx.A c0).card
      · have hsub : ctx.A c0 ⊆ ctx.P.filter fun v => ctx.d4 v = 0 := fun v hv => mem_filter.mpr ⟨ctx.hAsub c0 hv, (hA0_W0 v hv).1⟩
        have := hA0_3.trans (card_le_card hsub); omega
      · have hA0_2 : (ctx.A c0).card = 2 := by omega
        have hW0_eq10 : ctx.W c0 = 10 := by have := (hHchar c0 hc0H).2.2; dsimp only [W] at hW0_10 ⊢; omega
        have htight := htight_of_Low (by omega)
        obtain ⟨v1, hv1A⟩ := card_pos.mp (by omega : 0 < (ctx.A c0).card)
        have hds10 : 10 ≤ ctx.d2 ctx.s := by
          have := ctx.hsmax v1 (ctx.hAsub c0 hv1A); change ctx.d2 v1 ≤ ctx.d2 ctx.s at this
          have := (hA0_W0 v1 hv1A).2; omega
        have hs_d40 : ctx.d4 ctx.s = 0 := by have := ctx.deg12 ctx.s; omega
        have hsnA0 : ctx.s ∉ ctx.A c0 := fun h => (htight ctx.s h).1 ctx.hsF
        have hsub : insert ctx.s (ctx.A c0) ⊆ ctx.P.filter fun v => ctx.d4 v = 0 :=
          insert_subset (mem_filter.mpr ⟨ctx.hFsub ctx.hsF, hs_d40⟩) fun v hv => mem_filter.mpr ⟨ctx.hAsub c0 hv, (hA0_W0 v hv).1⟩
        have hc := card_le_card hsub; rw [card_insert_of_notMem hsnA0] at hc; omega
    -- Step B: Every Light cL has W cL <= 8! (Else sum_L W >= 19, while sum_H W >= 10 + 9 + 9 + 6 = 34 => sumW >= 53 > 52!)
    have hsumH_ge34 : 34 ≤ ∑ cH ∈ ctx.Heavy, ctx.W cH := by
      have hu : BigH ∪ SmallH = ctx.Heavy := by
        ext c; simp only [BigH, SmallH, mem_union, mem_filter]; constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h; by_cases h9 : 9 ≤ ctx.W c; exact Or.inl ⟨h, h9⟩; exact Or.inr ⟨h, by omega⟩
      have hd : Disjoint BigH SmallH := disjoint_left.mpr fun c h1 h2 => by
        have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
      have hsp : ∑ cH ∈ ctx.Heavy, ctx.W cH = ∑ cH ∈ BigH, ctx.W cH + ∑ cH ∈ SmallH, ctx.W cH := by
        conv_lhs => rw [← hu]
        exact sum_union hd
      have h1 : 10 + 9 * (BigH.card - 1) ≤ ∑ cH ∈ BigH, ctx.W cH := by
        rw [← add_sum_erase BigH ctx.W hc0_Big]
        have her : 9 * (BigH.card - 1) ≤ ∑ cH ∈ BigH.erase c0, ctx.W cH := by
          calc _ = ∑ _cH ∈ BigH.erase c0, 9 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hc0_Big]; ring
            _ ≤ _ := sum_le_sum fun cH hcH => (mem_filter.mp (mem_of_mem_erase hcH)).2
        omega
      have h2 : 6 * SmallH.card ≤ ∑ cH ∈ SmallH, ctx.W cH := by
        calc _ = ∑ _cH ∈ SmallH, 6 := by simp [mul_comm]
          _ ≤ _ := sum_le_sum fun cH hcH => by have := (mem_filter.mp (mem_filter.mp hcH).1).2; dsimp only [W]; omega
      omega
    have hAllL_le8 : ∀ cL ∈ ctx.Light, ctx.W cL ≤ 8 := fun cL hcL => by
      by_contra h9
      have hAcL5 : 5 ≤ (ctx.A cL).card := by have := (mem_filter.mp hcL).2; dsimp only [W] at h9; omega
      have hother5 : ∀ cL' ∈ ctx.Light.erase cL, 5 ≤ ctx.W cL' := fun cL' hcL' => by
        by_cases h8 : 8 ≤ ctx.W cL'; omega
        have hsub : ctx.A cL ⊆ ctx.S cL' ∪ ctx.A cL' := fun v hvA => by
          by_cases hvS : v ∈ ctx.S cL'; exact mem_union_left _ hvS
          by_cases hvAL : v ∈ ctx.A cL'; exact mem_union_right _ hvAL
          exfalso; have hav := ctx.avail_light_ge2 (ctx.hAsub cL hvA) (mem_filter.mp (mem_of_mem_erase hcL')).2 hvS
          have hm := ctx.move1 hvA hvS hvAL (by omega); omega
        have hle := (card_le_card hsub).trans (card_union_le _ _); rw [← ctx.hw_def cL'] at hle; exact hAcL5.trans hle
      have hsumL19 : 19 ≤ ∑ x ∈ ctx.Light, ctx.W x := by
        rw [← add_sum_erase ctx.Light ctx.W hcL]
        have her : 10 ≤ ∑ x ∈ ctx.Light.erase cL, ctx.W x := by
          calc 10 = (ctx.Light.erase cL).card * 5 := by rw [card_erase_of_mem hcL, hL3]
            _ = ∑ _x ∈ ctx.Light.erase cL, 5 := by simp
            _ ≤ _ := sum_le_sum hother5
        omega
      omega
    -- Step C: Let T := BigH.biUnion A! Every v ∈ T is covered by ALL 3 Light colors!
    -- Master identity on T:
    --   2 * sum_{BigH} |A| + sum_{SmallH} |A| + 2 * HS + |T ∩ F| <= |T ∩ W0| + sumW - 38!
    let T := BigH.biUnion ctx.A
    have hTP : T ⊆ ctx.P := biUnion_subset.mpr fun cH _ => ctx.hAsub cH
    have hT_covL : ∀ v ∈ T, ∀ cL ∈ ctx.Light, v ∈ ctx.S cL ∨ v ∈ ctx.A cL := fun v hvT cL hcL => by
      obtain ⟨cH, hcHB, hvAH⟩ := mem_biUnion.mp hvT
      have hW9 := (mem_filter.mp hcHB).2; have hWL8 := hAllL_le8 cL hcL
      by_contra hne; push Not at hne
      have hav := ctx.avail_light_ge2 (ctx.hAsub cH hvAH) (mem_filter.mp hcL).2 hne.1
      have hm := ctx.moveH hvAH hne.1 hne.2 (by omega) (mem_filter.mp (mem_filter.mp hcHB).1).2 (mem_filter.mp hcL).2; omega
    let HS := ∑ v ∈ T, (ctx.Heavy.filter fun cH => v ∈ ctx.S cH).card
    have hMaster : 2 * (∑ cH ∈ BigH, (ctx.A cH).card) + (∑ cH ∈ SmallH, (ctx.A cH).card) +
        2 * HS + (T ∩ ctx.F).card ≤ (T.filter fun v => ctx.d4 v = 0).card + (∑ c : Fin 7, ctx.W c) - 38 := by
      -- For each v ∈ T: HeavyA_Big(v) + 2*HeavyS(v) + [v ∈ F] + [d4 v = 1] <= 1 + LightA(v)
      -- Wait: d4 v + d3 v = LightS(v) + HeavyS(v), need v = LightA(v) + HeavyA(v), LightS(v) + LightA(v) = 3!
      -- And 3*d4 v + 2*d3 v + need v + [v ∈ F] = 7 => 2*(LightS + HeavyS) + d4 v + LightA + HeavyA + [v ∈ F] = 7
      -- => HeavyA(v) + 2*HeavyS(v) + d4 v + [v ∈ F] = 1 + LightA(v)!
      -- Rewrite d4 v = 1 - [d4 v = 0]: HeavyA(v) + 2*HeavyS(v) + [v ∈ F] = [d4 v = 0] + LightA(v)!
      have hpt : ∀ v ∈ T, (BigH.filter fun cH => v ∈ ctx.A cH).card + 2 * (ctx.Heavy.filter fun cH => v ∈ ctx.S cH).card +
          (if v ∈ ctx.F then 1 else 0) ≤ (if ctx.d4 v = 0 then 1 else 0) + (ctx.Light.filter fun cL => v ∈ ctx.A cL).card := fun v hvT => by
        have hSA := hSA_eq v (hTP hvT)
        have hL_sp : (ctx.Light.filter fun cL => v ∈ ctx.S cL).card + (ctx.Light.filter fun cL => v ∈ ctx.A cL).card = 3 := by
          have hu : (ctx.Light.filter fun cL => v ∈ ctx.S cL) ∪ (ctx.Light.filter fun cL => v ∈ ctx.A cL) = ctx.Light := by
            ext cL; simp only [mem_union, mem_filter]; constructor
            · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
            · intro hcL; rcases hT_covL v hvT cL hcL with hS | hA; exact Or.inl ⟨hcL, hS⟩; exact Or.inr ⟨hcL, hA⟩
          have hd : Disjoint (ctx.Light.filter fun cL => v ∈ ctx.S cL) (ctx.Light.filter fun cL => v ∈ ctx.A cL) :=
            disjoint_left.mpr fun cL h1 h2 => (ctx.hAval cL v (mem_filter.mp h2).2).1 (mem_filter.mp h1).2
          rw [← card_union_of_disjoint hd, hu, hL3]
        have hS_sp : (ctx.Light.filter fun c => v ∈ ctx.S c).card + (ctx.Heavy.filter fun c => v ∈ ctx.S c).card = ctx.d4 v + ctx.d3 v := by
          rw [← card_union_of_disjoint (disjoint_left.mpr fun c h1 h2 => disjoint_left.mp hdLH (mem_filter.mp h1).1 (mem_filter.mp h2).1),
              ← filter_union, huLH, ctx.card_S_mem_eq_dL3 v]
        have hA_sp : (ctx.Light.filter fun c => v ∈ ctx.A c).card + (ctx.Heavy.filter fun c => v ∈ ctx.A c).card = ctx.need v := by
          rw [← card_union_of_disjoint (disjoint_left.mpr fun c h1 h2 => disjoint_left.mp hdLH (mem_filter.mp h1).1 (mem_filter.mp h2).1),
              ← filter_union, huLH, ctx.hAdeg v (hTP hvT)]
        have hBig_le : (BigH.filter fun cH => v ∈ ctx.A cH).card ≤ (ctx.Heavy.filter fun cH => v ∈ ctx.A cH).card :=
          card_le_card (filter_subset_filter _ (filter_subset _ _))
        have hq := ctx.P_q_le3 (hTP hvT)
        split_ifs at hSA ⊢ <;> omega
      have hsum_pt := sum_le_sum hpt
      simp only [sum_add_distrib, ← mul_sum] at hsum_pt
      have hBig_eq : ∑ v ∈ T, (BigH.filter fun cH => v ∈ ctx.A cH).card = ∑ cH ∈ BigH, (ctx.A cH).card := by
        calc _ = ∑ v ∈ T, ∑ cH ∈ BigH, (if v ∈ ctx.A cH then 1 else 0) := sum_congr rfl fun v _ => by rw [sum_boole, Nat.cast_id]
          _ = ∑ cH ∈ BigH, ∑ v ∈ T, (if v ∈ ctx.A cH then 1 else 0) := sum_comm
          _ = _ := sum_congr rfl fun cH hcH => by
              rw [sum_boole, Nat.cast_id]; congr 1; ext v; simp only [mem_filter]
              exact ⟨fun h => h.2, fun hv => ⟨mem_biUnion.mpr ⟨cH, hcH, hv⟩, hv⟩⟩
      have hTF_eq : ∑ v ∈ T, (if v ∈ ctx.F then 1 else 0) = (T ∩ ctx.F).card := by
        rw [sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter]
      have hTW0_eq : ∑ v ∈ T, (if ctx.d4 v = 0 then 1 else 0) = (T.filter fun v => ctx.d4 v = 0).card := by
        rw [sum_boole, Nat.cast_id]
      have hLA_le : ∑ v ∈ T, (ctx.Light.filter fun cL => v ∈ ctx.A cL).card ≤ ∑ cL ∈ ctx.Light, (ctx.A cL).card := by
        calc _ = ∑ v ∈ T, ∑ cL ∈ ctx.Light, (if v ∈ ctx.A cL then 1 else 0) := sum_congr rfl fun v _ => by rw [sum_boole, Nat.cast_id]
          _ = ∑ cL ∈ ctx.Light, ∑ v ∈ T, (if v ∈ ctx.A cL then 1 else 0) := sum_comm
          _ ≤ _ := sum_le_sum fun cL _ => by rw [sum_boole, Nat.cast_id]; exact card_le_card fun v hv => (mem_filter.mp hv).2
      -- And sum_L |A| + sum_{BigH} |A| + sum_{SmallH} |A| = sumW - 38!
      have hA_tot : ∑ cL ∈ ctx.Light, (ctx.A cL).card + ∑ cH ∈ BigH, (ctx.A cH).card + ∑ cH ∈ SmallH, (ctx.A cH).card =
          (∑ c : Fin 7, ctx.W c) - 38 := by
        have hu : BigH ∪ SmallH = ctx.Heavy := by
          ext c; simp only [BigH, SmallH, mem_union, mem_filter]; constructor
          · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
          · intro h; by_cases h9 : 9 ≤ ctx.W c; exact Or.inl ⟨h, h9⟩; exact Or.inr ⟨h, by omega⟩
        have hd : Disjoint BigH SmallH := disjoint_left.mpr fun c h1 h2 => by
          have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
        have h1 : ∑ c : Fin 7, ctx.W c = 38 + ∑ c : Fin 7, (ctx.A c).card := by
          calc ∑ c : Fin 7, ctx.W c = ∑ c : Fin 7, ctx.w c + ∑ c : Fin 7, (ctx.A c).card := by dsimp only [W]; exact sum_add_distrib
            _ = 38 + _ := by rw [ctx.sum_w_eq_38]
        have h2 : ∑ c : Fin 7, (ctx.A c).card = ∑ cL ∈ ctx.Light, (ctx.A cL).card + ∑ cH ∈ ctx.Heavy, (ctx.A cH).card := by
          conv_lhs => rw [← huLH]
          exact sum_union hdLH
        have h3 : ∑ cH ∈ ctx.Heavy, (ctx.A cH).card = ∑ cH ∈ BigH, (ctx.A cH).card + ∑ cH ∈ SmallH, (ctx.A cH).card := by
          conv_lhs => rw [← hu]
          exact sum_union hd
        omega
      have hsum38 : 38 ≤ ∑ c : Fin 7, ctx.W c := by have := ctx.sumW_eq_need; omega
      rw [hBig_eq, hTF_eq, hTW0_eq] at hsum_pt
      change _ + 2 * HS + (T ∩ ctx.F).card ≤ _ at hsum_pt; omega
    have hTW0_le : (T.filter fun v => ctx.d4 v = 0).card ≤ (ctx.P.filter fun v => ctx.d4 v = 0).card :=
      card_le_card fun v hv => mem_filter.mpr ⟨hTP (mem_filter.mp hv).1, (mem_filter.mp hv).2⟩
    -- Split on SmallH.card = 0 vs SmallH.card = 1!
    by_cases hSm0 : SmallH.card = 0
    · -- SmallH = empty => BigH = Heavy => sum_H W >= 10 + 9*3 = 37 => sum_H |A| >= 37 - 29 = 8 => 2 * sum_H |A| >= 16!
      have hBig_eqH : BigH = ctx.Heavy := eq_of_subset_of_card_le (filter_subset _ _) (by omega)
      have hHA_ge8 : 8 ≤ ∑ cH ∈ BigH, (ctx.A cH).card := by
        have h37 : 37 ≤ ∑ cH ∈ ctx.Heavy, ctx.W cH := by
          rw [← add_sum_erase ctx.Heavy ctx.W hc0H]
          have her : 27 ≤ ∑ cH ∈ ctx.Heavy.erase c0, ctx.W cH := by
            calc 27 = (ctx.Heavy.erase c0).card * 9 := by rw [card_erase_of_mem hc0H, hH4]
              _ = ∑ _cH ∈ ctx.Heavy.erase c0, 9 := by simp
              _ ≤ _ := sum_le_sum fun cH hcH => by have hm : cH ∈ BigH := hBig_eqH.symm ▸ mem_of_mem_erase hcH; exact (mem_filter.mp hm).2
          omega
        have haH5 : ∑ c ∈ ctx.Heavy, ctx.a c ≤ 5 := by rw [← ctx.hsum_a]; exact sum_le_sum_of_subset (subset_univ _)
        rw [hBig_eqH]; omega
      by_cases hP5 : 5 ≤ ctx.P.card
      · have := ctx.sumW_P5 hP5; omega
      · -- P = 4, sumW = 52, |T ∩ W0| = 2, |T ∩ F| = 0, sum_H |A| = 8!
        -- Since |T ∩ F| = 0 and |F| >= 2, |T| <= 2, while EVERY v ∈ T has HeavyA(v) <= 3 (else 7 colors cover v!) => sum_H |A| <= 6 < 8!
        have hP4eq : ctx.P.card = 4 := by omega
        have hTF0 : (T ∩ ctx.F).card = 0 := by omega
        have hT_le2 : T.card ≤ 2 := by
          have hd : Disjoint T ctx.F := disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp hTF0)
          have hle := card_le_card (union_subset hTP ctx.hFsub)
          rw [card_union_of_disjoint hd] at hle; omega
        have hT_HA_le3 : ∀ v ∈ T, (ctx.Heavy.filter fun cH => v ∈ ctx.A cH).card ≤ 3 := fun v hvT => by
          by_contra h4
          have hsub7 : ctx.Light ∪ (ctx.Heavy.filter fun c => v ∈ ctx.A c) ⊆
              univ.filter fun c : Fin 7 => v ∈ ctx.S c ∨ v ∈ ctx.A c :=
            union_subset (fun cL hcL => mem_filter.mpr ⟨mem_univ cL, hT_covL v hvT cL hcL⟩)
              (fun c hc => mem_filter.mpr ⟨mem_univ c, Or.inr (mem_filter.mp hc).2⟩)
          have hd : Disjoint ctx.Light (ctx.Heavy.filter fun c => v ∈ ctx.A c) :=
            disjoint_left.mpr fun c h1 h2 => disjoint_left.mp hdLH h1 (mem_filter.mp h2).1
          have hc := card_le_card hsub7
          rw [card_union_of_disjoint hd, hSA_card v (hTP hvT), hL3] at hc
          have hSA := hSA_eq v (hTP hvT); have := ctx.deg12 v
          have hvs : v = ctx.s := ctx.eq_s_of_d2_12 (hTP hvT) (by split_ifs at hSA <;> omega)
          subst hvs; rw [if_pos ctx.hsF] at hSA; omega
        have hle6 : ∑ cH ∈ BigH, (ctx.A cH).card ≤ 6 := by
          rw [hBig_eqH]
          have hEq : ∑ cH ∈ ctx.Heavy, (ctx.A cH).card = ∑ v ∈ T, (ctx.Heavy.filter fun cH => v ∈ ctx.A cH).card := by
            calc _ = ∑ cH ∈ ctx.Heavy, ∑ v ∈ T, (if v ∈ ctx.A cH then 1 else 0) := sum_congr rfl fun cH hcH => by
                  rw [sum_boole, Nat.cast_id]; congr 1; ext v; simp only [mem_filter]
                  exact ⟨fun hv => ⟨mem_biUnion.mpr ⟨cH, hBig_eqH.symm ▸ hcH, hv⟩, hv⟩, fun h => h.2⟩
              _ = ∑ v ∈ T, ∑ cH ∈ ctx.Heavy, (if v ∈ ctx.A cH then 1 else 0) := sum_comm
              _ = _ := sum_congr rfl fun v _ => by rw [sum_boole, Nat.cast_id]
          rw [hEq]
          calc _ ≤ ∑ _v ∈ T, 3 := sum_le_sum hT_HA_le3
            _ = 3 * T.card := by simp [mul_comm]
            _ ≤ 6 := by omega
        omega
    · -- SmallH.card = 1 (SmallH = {c3}, BigH.card = 3)!
      have hSm1 : SmallH.card = 1 := by omega
      have hBig3 : BigH.card = 3 := by omega
      obtain ⟨c3, hc3_eq⟩ := card_eq_one.mp hSm1
      have hc3_m : c3 ∈ SmallH := hc3_eq ▸ mem_singleton_self c3
      have hc3H := (mem_filter.mp hc3_m).1; have hW3_8 := (mem_filter.mp hc3_m).2
      have hc3U : c3 ∉ U := fun hU => by have := hU_ge_W0_4 c3 hU; omega
      -- Wait: if W c0 = 10, htight_of_Low gives A c0 ∩ A c3 = empty, so A c0 ⊆ S c3!
      -- Even if W c0 >= 11: for v ∈ A c0, v ∈ S c3 ∨ v ∈ A c3!
      -- Wait: if v ∈ A c3 (only when W c0 >= 11!), then |A c0| >= 3 (w c0 <= 8) AND W c0 >= 11 adds +1 to BigH sum!
      -- Let us lower-bound sum_{BigH} |A| + |A c3| + 2*HS directly!
      have hBig_W : ∑ cH ∈ BigH, ctx.W cH ≥ ctx.W c0 + 18 := by
        rw [← add_sum_erase BigH ctx.W hc0_Big]
        have her : 18 ≤ ∑ cH ∈ BigH.erase c0, ctx.W cH := by
          calc 18 = (BigH.erase c0).card * 9 := by rw [card_erase_of_mem hc0_Big, hBig3]
            _ = ∑ _cH ∈ BigH.erase c0, 9 := by simp
            _ ≤ _ := sum_le_sum fun cH hcH => (mem_filter.mp (mem_of_mem_erase hcH)).2
        omega
      have hBig_w : ∑ cH ∈ BigH, ctx.w cH = 18 + ∑ cH ∈ BigH, ctx.a cH := by
        calc ∑ cH ∈ BigH, ctx.w cH = ∑ cH ∈ BigH, (6 + ctx.a cH) :=
              sum_congr rfl fun cH hcH => (hHchar cH (mem_filter.mp hcH).1).2.1
          _ = ∑ _cH ∈ BigH, 6 + ∑ cH ∈ BigH, ctx.a cH := sum_add_distrib
          _ = 18 + ∑ cH ∈ BigH, ctx.a cH := by rw [sum_const, smul_eq_mul, hBig3]
      have hBig_A_lb : ctx.W c0 ≤ (∑ cH ∈ BigH, (ctx.A cH).card) + (∑ cH ∈ BigH, ctx.a cH) := by
        have hsp : ∑ cH ∈ BigH, ctx.W cH = ∑ cH ∈ BigH, ctx.w cH + ∑ cH ∈ BigH, (ctx.A cH).card := by
          dsimp only [W]; exact sum_add_distrib
        omega
      have hBig_a_le5 : ∑ cH ∈ BigH, ctx.a cH ≤ 5 := by rw [← ctx.hsum_a]; exact sum_le_sum_of_subset (subset_univ _)
      have hSm_A_eq : ∑ cH ∈ SmallH, (ctx.A cH).card = (ctx.A c3).card := by rw [hc3_eq, sum_singleton]
      -- For EVERY v ∈ A c0: v ∈ S c3 ∨ v ∈ A c3! So |A c0| <= (T ∩ S c3).card + (A c3).card <= HS + (A c3).card!
      have hHS_add_A3 : (ctx.A c0).card ≤ HS + (ctx.A c3).card := by
        have hsub : ctx.A c0 ⊆ (T.filter fun v => v ∈ ctx.S c3) ∪ ctx.A c3 := fun v hv => by
          rcases hA0_cov_Small v hv c3 hc3_m with hS | hA
          · exact mem_union_left _ (mem_filter.mpr ⟨mem_biUnion.mpr ⟨c0, hc0_Big, hv⟩, hS⟩)
          · exact mem_union_right _ hA
        have h1 := (card_le_card hsub).trans (card_union_le _ _)
        have h2 : (T.filter fun v => v ∈ ctx.S c3).card ≤ HS := by
          calc (T.filter fun v => v ∈ ctx.S c3).card
              = ∑ v ∈ T, (if v ∈ ctx.S c3 then 1 else 0) := by rw [sum_boole, Nat.cast_id]
            _ ≤ ∑ v ∈ T, (ctx.Heavy.filter fun cH => v ∈ ctx.S cH).card := sum_le_sum fun v _ => by
                split_ifs with hS; exact card_pos.mpr ⟨c3, mem_filter.mpr ⟨hc3H, hS⟩⟩; omega
        omega
      -- Even stronger: if W c0 = 10, then A c0 ∩ A c3 = empty (by htight_of_Low), so |A c0| <= HS!
      have hHS_of_10 : ctx.W c0 = 10 → (ctx.A c0).card ≤ HS := fun h10 => by
        have htight := htight_of_Low (by omega)
        have hdisj : Disjoint (ctx.A c0) (ctx.A c3) := disjoint_left.mpr fun v hv0 hv3 => by
          have hS_lb : (ctx.Light.filter fun cL => v ∈ ctx.S cL).card ≤ ctx.Hbonus v c0 := by
            have hsub : ctx.Light.filter (fun cL => v ∈ ctx.S cL) ⊆
                univ.filter fun x : Fin 7 => x ≠ c0 ∧ v ∈ ctx.S x ∧
                  (ctx.w x ≤ 4 ∨ ∃ A : ↑ctx.L3, ctx.c3 A = x ∧ v ∈ A.1 ∧ ctx.w c0 + A.1.card < ctx.w x) := fun cL hcL =>
              mem_filter.mpr ⟨mem_univ cL, fun h => hLight_out cL (mem_filter.mp hcL).1 (h ▸ hc0U),
                (mem_filter.mp hcL).2, Or.inl (mem_filter.mp (mem_filter.mp hcL).1).2⟩
            exact (card_le_card hsub).trans (ctx.Hbonus_ge_light_and_heavy v c0)
          have hA1 : (ctx.Light.filter fun cL => v ∈ ctx.A cL).card + 1 ≤ ctx.saved U v := by
            have hsub : insert c3 (ctx.Light.filter fun cL => v ∈ ctx.A cL) ⊆ univ.filter fun x : Fin 7 => x ∉ U ∧ v ∈ ctx.A x :=
              insert_subset (mem_filter.mpr ⟨mem_univ c3, hc3U, hv3⟩)
                fun cL hcL => mem_filter.mpr ⟨mem_univ cL, hLight_out cL (mem_filter.mp hcL).1, (mem_filter.mp hcL).2⟩
            have hnot : c3 ∉ ctx.Light.filter fun cL => v ∈ ctx.A cL := fun h => by
              have := (mem_filter.mp (mem_filter.mp h).1).2; have := (mem_filter.mp hc3H).2; omega
            have hc := card_le_card hsub; rw [card_insert_of_notMem hnot] at hc; exact hc
          have h3le : 3 ≤ (ctx.Light.filter fun cL => v ∈ ctx.S cL).card + (ctx.Light.filter fun cL => v ∈ ctx.A cL).card := by
            have hcov : ctx.Light ⊆ (ctx.Light.filter fun cL => v ∈ ctx.S cL) ∪ (ctx.Light.filter fun cL => v ∈ ctx.A cL) :=
              fun cL hcL => by rcases hA0_covL v hv0 cL hcL with hS | hA; exact mem_union_left _ (mem_filter.mpr ⟨hcL, hS⟩); exact mem_union_right _ (mem_filter.mpr ⟨hcL, hA⟩)
            have := (card_le_card hcov).trans (card_union_le _ _); omega
          have := (htight v hv0).2; omega
        have hsub : ctx.A c0 ⊆ T.filter fun v => v ∈ ctx.S c3 := fun v hv =>
          mem_filter.mpr ⟨mem_biUnion.mpr ⟨c0, hc0_Big, hv⟩, (hA0_cov_Small v hv c3 hc3_m).resolve_right (disjoint_left.mp hdisj hv)⟩
        have h1 := card_le_card hsub
        have h2 : (T.filter fun v => v ∈ ctx.S c3).card ≤ HS := by
          calc (T.filter fun v => v ∈ ctx.S c3).card
              = ∑ v ∈ T, (if v ∈ ctx.S c3 then 1 else 0) := by rw [sum_boole, Nat.cast_id]
            _ ≤ ∑ v ∈ T, (ctx.Heavy.filter fun cH => v ∈ ctx.S cH).card := sum_le_sum fun v _ => by
                split_ifs with hS; exact card_pos.mpr ⟨c3, mem_filter.mpr ⟨hc3H, hS⟩⟩; omega
        omega
      -- Notice also: if W c3 <= 7, then EVERY v ∈ T has v ∈ S c3 ∨ v ∈ A c3 (by move1 from cH ∈ BigH, W cH >= 9!),
      -- so T.card <= HS + (A c3).card!
      have hT_le_HS_A3 : ctx.W c3 ≤ 7 → T.card ≤ HS + (ctx.A c3).card := fun hW3_7 => by
        have hsub : T ⊆ (T.filter fun v => v ∈ ctx.S c3) ∪ ctx.A c3 := fun v hvT => by
          by_cases hS : v ∈ ctx.S c3; exact mem_union_left _ (mem_filter.mpr ⟨hvT, hS⟩)
          by_cases hA : v ∈ ctx.A c3; exact mem_union_right _ hA
          exfalso
          obtain ⟨cH, hcHB, hvAH⟩ := mem_biUnion.mp hvT
          have hav := havail_Heavy_ge1 v (hTP hvT) (hT_covL v hvT) ⟨cH, (mem_filter.mp hcHB).1, hvAH⟩ c3 hc3H hS
          have hm := ctx.move1 hvAH hS hA hav
          have := (mem_filter.mp hcHB).2; omega
        have h1 := (card_le_card hsub).trans (card_union_le _ _)
        have h2 : (T.filter fun v => v ∈ ctx.S c3).card ≤ HS := by
          calc (T.filter fun v => v ∈ ctx.S c3).card
              = ∑ v ∈ T, (if v ∈ ctx.S c3 then 1 else 0) := by rw [sum_boole, Nat.cast_id]
            _ ≤ ∑ v ∈ T, (ctx.Heavy.filter fun cH => v ∈ ctx.S cH).card := sum_le_sum fun v _ => by
                split_ifs with hS; exact card_pos.mpr ⟨c3, mem_filter.mpr ⟨hc3H, hS⟩⟩; omega
        omega
      -- First rule out W c0 >= 11: sum_{BigH} |A| >= 6, |A c0| >= 3 => 2*sum_Big + |A c3| + 2*HS >= 12 + (|A c3| + 2*HS) >= 12 + 3 = 15 (and if |A c3| = 0 => 12 + 6 = 18)!
      -- Wait: if |A c3| >= 2, |A c3| + 2*HS >= 2 + 2*(3 - |A c3|)... even simpler: |A c3| + HS >= 3 => |A c3| + 2*HS >= 3 (if HS = 0, |A c3| >= 3 => W c3 >= 9, contradicts W c3 <= 8!!)!
      have hA3_le2 : (ctx.A c3).card ≤ 2 := by have := (mem_filter.mp hc3H).2; dsimp only [W] at hW3_8; omega
      -- Check sum_{BigH} a <= 4 vs = 5!
      -- Also note: no vertex v ∈ T can be in ALL 3 BigH AND in S c3 (7 colors cover v => d2 = 12 => v = s ∈ F, impossible!)
      have hno_all3_S3 : ∀ v ∈ T, (BigH.filter fun cH => v ∈ ctx.A cH).card = 3 → v ∈ ctx.S c3 → False := fun v hvT h3 hvS3 => by
        have hsub7 : ctx.Light ∪ insert c3 (BigH.filter fun c => v ∈ ctx.A c) ⊆
            univ.filter fun c : Fin 7 => v ∈ ctx.S c ∨ v ∈ ctx.A c :=
          union_subset (fun cL hcL => mem_filter.mpr ⟨mem_univ cL, hT_covL v hvT cL hcL⟩)
            (insert_subset (mem_filter.mpr ⟨mem_univ c3, Or.inl hvS3⟩)
              fun c hc => mem_filter.mpr ⟨mem_univ c, Or.inr (mem_filter.mp hc).2⟩)
        have hc3n : c3 ∉ BigH.filter fun c => v ∈ ctx.A c := fun h => by
          have := (mem_filter.mp (mem_filter.mp h).1).2; omega
        have hd : Disjoint ctx.Light (insert c3 (BigH.filter fun c => v ∈ ctx.A c)) :=
          disjoint_left.mpr fun c h1 h2 => by
            rcases mem_insert.mp h2 with rfl | h'
            · exact disjoint_left.mp hdLH h1 hc3H
            · exact disjoint_left.mp hdLH h1 (mem_filter.mp (mem_filter.mp h').1).1
        have hc := card_le_card hsub7
        rw [card_union_of_disjoint hd, card_insert_of_notMem hc3n, hSA_card v (hTP hvT), hL3, h3] at hc
        have hSA := hSA_eq v (hTP hvT); have := ctx.deg12 v
        have hvs : v = ctx.s := ctx.eq_s_of_d2_12 (hTP hvT) (by split_ifs at hSA <;> omega)
        subst hvs; rw [if_pos ctx.hsF] at hSA; omega
      -- Hence if T.card <= 2 and A c0 ⊆ S c3 (or T ⊆ S c3), then sum_{BigH} |A| <= 4 (if T = A c0 ⊆ S c3, every v ∈ T has BigH A <= 2)!
      by_cases hW0_11 : 11 ≤ ctx.W c0
      · -- W c0 >= 11 => |A c0| >= 3, sum_{BigH} |A| >= 6!
        -- Since |A c3| <= 2 and |A c0| <= HS + |A c3|: HS >= 1 (if |A c3| = 2 => |A c3| + 2*HS >= 4 => 12 + 4 = 16;
        -- if |A c3| = 1 => HS >= 2 => |A c3| + 2*HS >= 5 => 17; if |A c3| = 0 => HS >= 3 => 18)!
        -- So LHS >= 16 ALWAYS!
        have hA0_3 : 3 ≤ (ctx.A c0).card := by have := (hHchar c0 hc0H).2.2; dsimp only [W] at hW0_11; omega
        have hLHS16 : 16 ≤ 2 * (∑ cH ∈ BigH, (ctx.A cH).card) + (ctx.A c3).card + 2 * HS := by omega
        by_cases hP5 : 5 ≤ ctx.P.card
        · have := ctx.sumW_P5 hP5; omega
        · -- P = 4, sumW = 52, |T ∩ W0| = 2, |T ∩ F| = 0, LHS = 16!
          -- Since |T ∩ F| = 0 and |F| >= 2, T.card <= 2! Yet |A c0| >= 3 and A c0 ⊆ T => T.card >= 3!
          have hTF0 : (T ∩ ctx.F).card = 0 := by omega
          have hT_ge3 : 3 ≤ T.card := hA0_3.trans (card_le_card (subset_biUnion_of_mem ctx.A hc0_Big))
          have hd : Disjoint T ctx.F := disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp hTF0)
          have hle := card_le_card (union_subset hTP ctx.hFsub); rw [card_union_of_disjoint hd] at hle; omega
      · -- Now W c0 = 10 => |A c0| <= HS!
        have hW0_eq10 : ctx.W c0 = 10 := by omega
        have hHS_geA0 : (ctx.A c0).card ≤ HS := hHS_of_10 hW0_eq10
        by_cases hBig_a4 : ∑ cH ∈ BigH, ctx.a cH ≤ 4
        · -- sum_{BigH} |A| >= 6, HS >= 2 => 2*6 + 2*2 = 16!
          by_cases hP5 : 5 ≤ ctx.P.card
          · have := ctx.sumW_P5 hP5; omega
          · -- P = 4, sumW = 52, |T ∩ W0| = 2, |T ∩ F| = 0, |A c3| = 0, HS = 2, sum_{BigH} |A| = 6!
            -- |T ∩ F| = 0 => T.card <= 2, while |A c0| = 2 and A c0 ⊆ T => T = A c0 (size 2)!
            -- Since sum_{BigH} |A| = 6 and T.card = 2, every v ∈ T has BigH A = 3, AND v ∈ S c3 (since A c0 ⊆ S c3!) => hno_all3_S3!
            have hTF0 : (T ∩ ctx.F).card = 0 := by omega
            have hT_le2 : T.card ≤ 2 := by
              have hd : Disjoint T ctx.F := disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp hTF0)
              have hle := card_le_card (union_subset hTP ctx.hFsub); rw [card_union_of_disjoint hd] at hle; omega
            have hA0_ge2' : 2 ≤ (ctx.A c0).card := by have := (hHchar c0 hc0H).2; dsimp only [W] at hW0_eq10; omega
            have hTeqA0 : T = ctx.A c0 := (eq_of_subset_of_card_le (subset_biUnion_of_mem ctx.A hc0_Big) (by change T.card ≤ (ctx.A c0).card; omega)).symm
            have hBigA6 : ∑ cH ∈ BigH, (ctx.A cH).card = 6 := by omega
            have hA3_0 : (ctx.A c3).card = 0 := by omega
            -- Pick v ∈ T with BigH A = 3:
            have hex3 : ∃ v ∈ T, (BigH.filter fun cH => v ∈ ctx.A cH).card = 3 := by
              by_contra hnone; push Not at hnone
              have hle4 : ∑ cH ∈ BigH, (ctx.A cH).card ≤ 4 := by
                have hEq : ∑ cH ∈ BigH, (ctx.A cH).card = ∑ v ∈ T, (BigH.filter fun cH => v ∈ ctx.A cH).card := by
                  calc _ = ∑ cH ∈ BigH, ∑ v ∈ T, (if v ∈ ctx.A cH then 1 else 0) := sum_congr rfl fun cH hcH => by
                        rw [sum_boole, Nat.cast_id]; congr 1; ext v; simp only [mem_filter]
                        exact ⟨fun hv => ⟨mem_biUnion.mpr ⟨cH, hcH, hv⟩, hv⟩, fun h => h.2⟩
                    _ = ∑ v ∈ T, ∑ cH ∈ BigH, (if v ∈ ctx.A cH then 1 else 0) := sum_comm
                    _ = _ := sum_congr rfl fun v _ => by rw [sum_boole, Nat.cast_id]
                rw [hEq]
                calc _ ≤ ∑ _v ∈ T, 2 := sum_le_sum fun v hv => by
                      have hle3 : (BigH.filter fun cH => v ∈ ctx.A cH).card ≤ 3 := (card_le_card (filter_subset _ _)).trans (by omega)
                      have hne3 := hnone v hv; omega
                  _ = 2 * T.card := by simp [mul_comm]
                  _ ≤ 4 := by omega
              omega
            obtain ⟨v, hvT, hv3⟩ := hex3
            have hvS3 : v ∈ ctx.S c3 := (hA0_cov_Small v (hTeqA0 ▸ hvT) c3 hc3_m).resolve_right (by rw [card_eq_zero.mp hA3_0]; exact notMem_empty v)
            exact hno_all3_S3 v hvT hv3 hvS3
        · -- sum_{BigH} a = 5 => a c3 = 0 (w c3 = 6), AND TWO of BigH have a = 2 (|{a = 2}| >= 2)!
          have hBig_a5 : ∑ cH ∈ BigH, ctx.a cH = 5 := by omega
          have ha3_0 : ctx.a c3 = 0 := by
            have hle5 : ∑ cH ∈ BigH, ctx.a cH + ctx.a c3 ≤ 5 := by
              have hu : BigH ∪ SmallH = ctx.Heavy := by
                ext c; simp only [BigH, SmallH, mem_union, mem_filter]; constructor
                · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
                · intro h; by_cases h9 : 9 ≤ ctx.W c; exact Or.inl ⟨h, h9⟩; exact Or.inr ⟨h, by omega⟩
              have hd : Disjoint BigH SmallH := disjoint_left.mpr fun c h1 h2 => by
                have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
              have h1 : ∑ cH ∈ ctx.Heavy, ctx.a cH = ∑ cH ∈ BigH, ctx.a cH + ctx.a c3 := by
                conv_lhs => rw [← hu]
                rw [sum_union hd, hc3_eq, sum_singleton]
              have h2 : ∑ cH ∈ ctx.Heavy, ctx.a cH ≤ 5 := by rw [← ctx.hsum_a]; exact sum_le_sum_of_subset (subset_univ _)
              omega
            omega
          have hw3_6 : ctx.w c3 = 6 := by have := (hHchar c3 hc3H).2.1; omega
          have ha2_ge2 : 2 ≤ (univ.filter fun c : Fin 7 => ctx.a c = 2).card := by
            have h1 : ∑ cH ∈ BigH, ctx.a cH ≤ 2 * (BigH.filter fun c => ctx.a c = 2).card +
                (BigH \ (BigH.filter fun c => ctx.a c = 2)).card := by
              have hsp : ∑ cH ∈ BigH, ctx.a cH =
                  ∑ cH ∈ BigH.filter (fun c => ctx.a c = 2), ctx.a cH +
                  ∑ cH ∈ BigH \ (BigH.filter fun c => ctx.a c = 2), ctx.a cH := by
                conv_lhs => rw [← union_sdiff_of_subset (filter_subset (fun c => ctx.a c = 2) BigH)]
                exact sum_union disjoint_sdiff_self_right
              have ha : ∑ cH ∈ BigH.filter (fun c => ctx.a c = 2), ctx.a cH ≤ 2 * (BigH.filter fun c => ctx.a c = 2).card := by
                calc _ ≤ ∑ _cH ∈ BigH.filter (fun c => ctx.a c = 2), 2 := sum_le_sum fun c hc => by have := (mem_filter.mp hc).2; omega
                  _ = _ := by simp [mul_comm]
              have hb : ∑ cH ∈ BigH \ (BigH.filter fun c => ctx.a c = 2), ctx.a cH ≤ (BigH \ (BigH.filter fun c => ctx.a c = 2)).card := by
                calc _ ≤ ∑ _cH ∈ BigH \ (BigH.filter fun c => ctx.a c = 2), 1 := sum_le_sum fun c hc => by
                      have hcB := (mem_sdiff.mp hc).1; have hne2 : ctx.a c ≠ 2 := fun h => (mem_sdiff.mp hc).2 (mem_filter.mpr ⟨hcB, h⟩)
                      have := ctx.ha_le2 c; omega
                  _ = _ := by simp
              omega
            rw [card_sdiff_of_subset (filter_subset _ _), hBig3] at h1
            have hle3 : (BigH.filter fun c => ctx.a c = 2).card ≤ 3 := (card_le_card (filter_subset _ _)).trans (by omega)
            have hsub : BigH.filter (fun c => ctx.a c = 2) ⊆ univ.filter fun c => ctx.a c = 2 :=
              fun c hc => mem_filter.mpr ⟨mem_univ c, (mem_filter.mp hc).2⟩
            exact (by omega : 2 ≤ (BigH.filter fun c => ctx.a c = 2).card).trans (card_le_card hsub)
          -- W0W1_a2_le9 => 2*|W0 ∩ P| + P.card <= 7!
          have hW0_tight : 2 * (ctx.P.filter fun v => ctx.d4 v = 0).card + ctx.P.card ≤ 7 := by
            have h9 := ctx.W0W1_a2_le9
            have hW0_u : (ctx.P.filter fun v => ctx.d4 v = 0).card ≤ (univ.filter fun v : Fin 13 => ctx.d4 v = 0).card :=
              card_le_card fun v hv => mem_filter.mpr ⟨mem_univ v, (mem_filter.mp hv).2⟩
            have hW1_u : (ctx.P.filter fun v => ctx.d4 v = 1).card ≤ (univ.filter fun v : Fin 13 => ctx.d4 v = 1).card :=
              card_le_card fun v hv => mem_filter.mpr ⟨mem_univ v, (mem_filter.mp hv).2⟩
            have hP_sp : (ctx.P.filter fun v => ctx.d4 v = 0).card + (ctx.P.filter fun v => ctx.d4 v = 1).card = ctx.P.card := by
              have hu : (ctx.P.filter fun v => ctx.d4 v = 0) ∪ (ctx.P.filter fun v => ctx.d4 v = 1) = ctx.P := by
                ext v; simp only [mem_union, mem_filter]; constructor
                · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
                · intro hv; have := ctx.P_q_le3 hv; by_cases h0 : ctx.d4 v = 0; exact Or.inl ⟨hv, h0⟩; exact Or.inr ⟨hv, by omega⟩
              have hd : Disjoint (ctx.P.filter fun v => ctx.d4 v = 0) (ctx.P.filter fun v => ctx.d4 v = 1) :=
                disjoint_left.mpr fun v h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
              rw [← card_union_of_disjoint hd, hu]
            omega
          -- Notice T.card >= 3! (If T.card = 2, T = A c0 ⊆ S c3, sum_{BigH} |A| >= 5 => some v ∈ T has BigH A = 3 AND v ∈ S c3 => hno_all3_S3!)
          have hT_ge3 : 3 ≤ T.card := by
            by_contra hlt
            have hT_le2 : T.card ≤ 2 := by omega
            have hA0_ge2' : 2 ≤ (ctx.A c0).card := by have := (hHchar c0 hc0H).2; dsimp only [W] at hW0_eq10; omega
            have hTeqA0 : T = ctx.A c0 := (eq_of_subset_of_card_le (subset_biUnion_of_mem ctx.A hc0_Big) (by change T.card ≤ (ctx.A c0).card; omega)).symm
            have hA0_subS3 : ctx.A c0 ⊆ ctx.S c3 := by
              have htight := htight_of_Low (by omega)
              intro v hv
              rcases hA0_cov_Small v hv c3 hc3_m with hS | hA
              · exact hS
              · exfalso
                have hS_lb : (ctx.Light.filter fun cL => v ∈ ctx.S cL).card ≤ ctx.Hbonus v c0 := by
                  have hsub : ctx.Light.filter (fun cL => v ∈ ctx.S cL) ⊆
                      univ.filter fun x : Fin 7 => x ≠ c0 ∧ v ∈ ctx.S x ∧
                        (ctx.w x ≤ 4 ∨ ∃ A : ↑ctx.L3, ctx.c3 A = x ∧ v ∈ A.1 ∧ ctx.w c0 + A.1.card < ctx.w x) := fun cL hcL =>
                    mem_filter.mpr ⟨mem_univ cL, fun h => hLight_out cL (mem_filter.mp hcL).1 (h ▸ hc0U),
                      (mem_filter.mp hcL).2, Or.inl (mem_filter.mp (mem_filter.mp hcL).1).2⟩
                  exact (card_le_card hsub).trans (ctx.Hbonus_ge_light_and_heavy v c0)
                have hA1 : (ctx.Light.filter fun cL => v ∈ ctx.A cL).card + 1 ≤ ctx.saved U v := by
                  have hsub : insert c3 (ctx.Light.filter fun cL => v ∈ ctx.A cL) ⊆ univ.filter fun x : Fin 7 => x ∉ U ∧ v ∈ ctx.A x :=
                    insert_subset (mem_filter.mpr ⟨mem_univ c3, hc3U, hA⟩)
                      fun cL hcL => mem_filter.mpr ⟨mem_univ cL, hLight_out cL (mem_filter.mp hcL).1, (mem_filter.mp hcL).2⟩
                  have hnot : c3 ∉ ctx.Light.filter fun cL => v ∈ ctx.A cL := fun h => by
                    have := (mem_filter.mp (mem_filter.mp h).1).2; omega
                  have hc := card_le_card hsub; rw [card_insert_of_notMem hnot] at hc; exact hc
                have h3le : 3 ≤ (ctx.Light.filter fun cL => v ∈ ctx.S cL).card + (ctx.Light.filter fun cL => v ∈ ctx.A cL).card := by
                  have hcov : ctx.Light ⊆ (ctx.Light.filter fun cL => v ∈ ctx.S cL) ∪ (ctx.Light.filter fun cL => v ∈ ctx.A cL) :=
                    fun cL hcL => by rcases hA0_covL v hv cL hcL with hS | hA; exact mem_union_left _ (mem_filter.mpr ⟨hcL, hS⟩); exact mem_union_right _ (mem_filter.mpr ⟨hcL, hA⟩)
                  have := (card_le_card hcov).trans (card_union_le _ _); omega
                have := (htight v hv).2; omega
            have hex3 : ∃ v ∈ T, (BigH.filter fun cH => v ∈ ctx.A cH).card = 3 := by
              by_contra hnone; push Not at hnone
              have hle4 : ∑ cH ∈ BigH, (ctx.A cH).card ≤ 4 := by
                have hEq : ∑ cH ∈ BigH, (ctx.A cH).card = ∑ v ∈ T, (BigH.filter fun cH => v ∈ ctx.A cH).card := by
                  calc _ = ∑ cH ∈ BigH, ∑ v ∈ T, (if v ∈ ctx.A cH then 1 else 0) := sum_congr rfl fun cH hcH => by
                        rw [sum_boole, Nat.cast_id]; congr 1; ext v; simp only [mem_filter]
                        exact ⟨fun hv => ⟨mem_biUnion.mpr ⟨cH, hcH, hv⟩, hv⟩, fun h => h.2⟩
                    _ = ∑ v ∈ T, ∑ cH ∈ BigH, (if v ∈ ctx.A cH then 1 else 0) := sum_comm
                    _ = _ := sum_congr rfl fun v _ => by rw [sum_boole, Nat.cast_id]
                rw [hEq]
                calc _ ≤ ∑ _v ∈ T, 2 := sum_le_sum fun v hv => by
                      have hle3 : (BigH.filter fun cH => v ∈ ctx.A cH).card ≤ 3 := (card_le_card (filter_subset _ _)).trans (by omega)
                      have hne3 := hnone v hv; omega
                  _ = 2 * T.card := by simp [mul_comm]
                  _ ≤ 4 := by omega
              omega
            obtain ⟨v, hvT, hv3⟩ := hex3
            exact hno_all3_S3 v hvT hv3 (hA0_subS3 (hTeqA0 ▸ hvT))
          -- Now finish P = 6, P = 5, P = 4 in 10 lines!
          by_cases hP6eq : ctx.P.card = 6
          · have := ctx.sumW_P5 (by omega); omega
          · by_cases hP5eq : ctx.P.card = 5
            · have := ctx.sumW_P5 (by omega)
              by_cases hA3_0 : (ctx.A c3).card = 0
              · have := hT_le_HS_A3 (by dsimp only [W]; omega); omega
              · omega
            · -- P = 4: RHS <= 1 + 14 = 15, AND |T| >= 3, |F| >= 2 => |T ∩ F| >= 1!
              have hP4eq : ctx.P.card = 4 := by omega
              have hTF1 : 1 ≤ (T ∩ ctx.F).card := by
                have hu := card_union_add_card_inter T ctx.F
                have hle4 : (T ∪ ctx.F).card ≤ 4 := (card_le_card (union_subset hTP ctx.hFsub)).trans (by omega)
                omega
              by_cases hA3_0 : (ctx.A c3).card = 0
              · have := hT_le_HS_A3 (by dsimp only [W]; omega); omega
              · omega


set_option maxHeartbeats 1600000 in
lemma peel_U_sub_heavy (ctx : CtxH2) {U : Finset (Fin 7)} (hUsub : U ⊆ ctx.Active)
    (hUne : U.Nonempty) (hP4 : 4 ≤ ctx.P.card) (hno : ∀ c ∈ U, ¬ ctx.CanLast U c)
    (hU_H : U ⊆ ctx.Heavy) : False := by
  have hLH7 := ctx.light_add_heavy
  have hH_le4 := ctx.heavy_le4
  have hP6 := ctx.hP_le6
  have hF2 := ctx.hF_ge2 hP4
  have hsum52 := ctx.sumW_le52_of_P4 hP4
  obtain ⟨hH_ge2, hH2_18, hH3_f, hH4_f⟩ := ctx.heavy_profile_6
  have huLH : ctx.Light ∪ ctx.Heavy = univ := by
    ext c; simp only [Light, Heavy, mem_union, mem_filter, mem_univ, true_and, iff_true]; exact ctx.hw_split c
  have hdLH : Disjoint ctx.Light ctx.Heavy := disjoint_left.mpr fun c h1 h2 => by
    have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hsum_all : ∑ c : Fin 7, ctx.W c = ∑ c ∈ ctx.Light, ctx.W c + ∑ c ∈ ctx.Heavy, ctx.W c := by
    conv_lhs => rw [← huLH]; exact sum_union hdLH
  have hsum_H_sp : ∑ c ∈ ctx.Heavy, ctx.W c = ∑ c ∈ ctx.Heavy, ctx.w c + ∑ c ∈ ctx.Heavy, (ctx.A c).card := by
    dsimp only [W]; exact sum_add_distrib
  have hLight_out : ∀ cL ∈ ctx.Light, cL ∉ U := fun cL hcL hU => by
    have := (mem_filter.mp hcL).2; have := (mem_filter.mp (hU_H hU)).2; omega
  have hSA_eq : ∀ v ∈ ctx.P,
      ctx.d4 v + ctx.d3 v + ctx.need v + (2 * ctx.d4 v + ctx.d3 v) + (if v ∈ ctx.F then 1 else 0) = 7 := fun v hvP => by
    have h12 := ctx.deg12 v; have hq := ctx.P_q_le3 hvP
    have hnd := ctx.hneed_def v; rw [if_pos hvP] at hnd
    change ctx.need v = if v ∈ ctx.F then ctx.d2 v - 6 else ctx.d2 v - 5 at hnd
    split_ifs at hnd ⊢ <;> omega
  have hSA_card : ∀ v ∈ ctx.P,
      (univ.filter fun c : Fin 7 => v ∈ ctx.S c ∨ v ∈ ctx.A c).card = ctx.d4 v + ctx.d3 v + ctx.need v := fun v hvP => by
    have hu : (univ.filter fun c : Fin 7 => v ∈ ctx.S c ∨ v ∈ ctx.A c) =
        (univ.filter fun c : Fin 7 => v ∈ ctx.S c) ∪ (univ.filter fun c : Fin 7 => v ∈ ctx.A c) := by
      ext c; simp only [mem_filter, mem_union, mem_univ, true_and]
    have hd : Disjoint (univ.filter fun c : Fin 7 => v ∈ ctx.S c) (univ.filter fun c : Fin 7 => v ∈ ctx.A c) :=
      disjoint_left.mpr fun c h1 h2 => (ctx.hAval c v (mem_filter.mp h2).2).1 (mem_filter.mp h1).2
    rw [hu, card_union_of_disjoint hd, ctx.card_S_mem_eq_dL3 v, ctx.hAdeg v hvP]
  -- Helper: if |A c| = 1 for c ∈ U, then ∃ c1 ∈ U, c1 ≠ c ∧ A c ⊆ A c1 (so sum_H |A| >= 2)!
  have hU_ge2_of_A1 : ∀ c ∈ U, (ctx.A c).card = 1 → ∃ c1 ∈ U, c1 ≠ c ∧ ctx.A c ⊆ ctx.A c1 := fun c hcU hA1 => by
    obtain ⟨v0, hv0eq⟩ := card_eq_one.mp hA1
    have hv0A : v0 ∈ ctx.A c := hv0eq ▸ mem_singleton_self v0
    have hp_pos : 1 ≤ ctx.pastA U c v0 := by
      by_contra h0
      have hloss0 : ctx.loss U c v0 = 0 := by dsimp only [loss]; omega
      have hav1 : 1 ≤ ctx.avail v0 c := (ctx.hAval c v0 hv0A).2
      have hsc1 : 1 ≤ ctx.score U c v0 := by dsimp only [score]; omega
      exact hno c hcU (Or.inl fun b => by
        by_cases hb1 : 1 ≤ b
        · exact (card_le_card (filter_subset _ _)).trans (by omega)
        · have h0' : ((ctx.A c).filter fun v => ctx.score U c v ≤ b).card = 0 := by
            rw [card_eq_zero, eq_empty_iff_forall_notMem]
            intro v hv; have hv_eq : v = v0 := mem_singleton.mp (hv0eq ▸ (mem_filter.mp hv).1)
            subst hv_eq; have := (mem_filter.mp hv).2; omega
          omega)
    obtain ⟨c1, hc1⟩ := card_pos.mp hp_pos
    obtain ⟨hc1U, hne10, hv0A1⟩ := mem_filter.mp hc1
    exact ⟨c1, hc1U, hne10, by rw [hv0eq]; exact singleton_subset_iff.mpr hv0A1⟩
  have hHA_ge2 : 2 ≤ ∑ c ∈ ctx.Heavy, (ctx.A c).card := by
    obtain ⟨c, hcU⟩ := hUne
    have hpos : 1 ≤ (ctx.A c).card := card_pos.mpr (mem_filter.mp (hUsub hcU)).2
    by_cases h2 : 2 ≤ (ctx.A c).card
    · exact h2.trans (single_le_sum (f := fun x => (ctx.A x).card) (fun _ _ => Nat.zero_le _) (hU_H hcU))
    · obtain ⟨c1, hc1U, hne1, hsub1⟩ := hU_ge2_of_A1 c hcU (by omega)
      have h1 : 1 ≤ (ctx.A c1).card := hpos.trans (card_le_card hsub1)
      have hpair := sum_le_sum_of_subset (f := fun x => (ctx.A x).card)
        (insert_subset (hU_H hcU) (singleton_subset_iff.mpr (hU_H hc1U)))
      rw [sum_pair hne1.symm] at hpair; omega
  -- Step 1: Every c ∈ U has 8 <= W c!
  have hall8 : ∀ c ∈ U, 8 ≤ ctx.W c := fun c hcU => by
    have h7 := ctx.W_ge_7_of_stuck hcU (hno c hcU)
    by_contra hlt
    have hW7 : ctx.W c = 7 := by omega
    have hw6 : ctx.w c = 6 := by have := (mem_filter.mp (hU_H hcU)).2; have := card_pos.mpr (mem_filter.mp (hUsub hcU)).2; dsimp only [W] at hW7; omega
    have hA1 : (ctx.A c).card = 1 := by dsimp only [W] at hW7; omega
    obtain ⟨v0, hv0eq⟩ := card_eq_one.mp hA1
    have hv0A : v0 ∈ ctx.A c := hv0eq ▸ mem_singleton_self v0
    have hst := ctx.stuck_W7_char hcU hW7 (hno c hcU) v0 hv0A
    obtain ⟨c1, hc1U, hne1c, hsub1⟩ := hU_ge2_of_A1 c hcU hA1
    have hv0A1 : v0 ∈ ctx.A c1 := hsub1 hv0A
    -- Every Light cL has v0 ∉ S cL ∧ v0 ∉ A cL, so moveH(c -> cL) gives 7 <= W cL AND moveH(c1 -> cL) gives W c1 <= W cL!
    have hv0_notL : ∀ cL ∈ ctx.Light, v0 ∉ ctx.S cL ∧ v0 ∉ ctx.A cL := fun cL hcL => by
      have hwL4 := (mem_filter.mp hcL).2; have hcLU := hLight_out cL hcL
      refine ⟨fun hvS => ?_, fun hvA => ?_⟩
      · have hne : cL ≠ c := fun h => hcLU (h ▸ hcU)
        have h1 : 1 ≤ (univ.filter fun x : Fin 7 => x ≠ c ∧ v0 ∈ ctx.S x ∧
            (ctx.w x ≤ 4 ∨ ∃ A : ↑ctx.L3, ctx.c3 A = x ∧ v0 ∈ A.1 ∧ ctx.w c + A.1.card < ctx.w x)).card :=
          card_pos.mpr ⟨cL, mem_filter.mpr ⟨mem_univ cL, hne, hvS, Or.inl hwL4⟩⟩
        have hHb := ctx.Hbonus_ge_light_and_heavy v0 c; omega
      · have h1 : 1 ≤ ctx.saved U v0 := card_pos.mpr ⟨cL, mem_filter.mpr ⟨mem_univ cL, hcLU, hvA⟩⟩; omega
    have hL_ge_W1 : ∀ cL ∈ ctx.Light, ctx.W c1 ≤ ctx.W cL := fun cL hcL => by
      have hwL4 := (mem_filter.mp hcL).2
      have hnot := hv0_notL cL hcL
      have hav := ctx.avail_light_ge2 (ctx.hAsub c hv0A) hwL4 hnot.1
      exact ctx.moveH hv0A1 hnot.1 hnot.2 (by omega) (mem_filter.mp (hU_H hc1U)).2 hwL4
    have hW1_ge7 := ctx.W_ge_7_of_stuck hc1U (hno c1 hc1U)
    have hsum_L_ge : ctx.Light.card * ctx.W c1 ≤ ∑ cL ∈ ctx.Light, ctx.W cL := by
      calc ctx.Light.card * ctx.W c1 = ∑ _cL ∈ ctx.Light, ctx.W c1 := by simp
        _ ≤ _ := sum_le_sum hL_ge_W1
    by_cases hH2 : ctx.Heavy.card = 2
    · have hL5 : ctx.Light.card = 5 := by omega
      rw [hL5] at hsum_L_ge; have := hH2_18 hH2; omega
    · by_cases hH3 : ctx.Heavy.card = 3
      · have hL4 : ctx.Light.card = 4 := by omega
        rw [hL4] at hsum_L_ge
        obtain ⟨hHsum, haH1⟩ := hH3_f hH3
        have hHA2 : ∑ x ∈ ctx.Heavy, (ctx.A x).card = 2 := by omega
        have hnd2 : ctx.need v0 = 2 := by
          have hle2 : ctx.need v0 ≤ 2 := by
            rw [← ctx.hAdeg v0 (ctx.hAsub c hv0A)]
            have hsub : univ.filter (fun x : Fin 7 => v0 ∈ ctx.A x) ⊆ {c, c1} := fun x hx => by
              have hvx := (mem_filter.mp hx).2
              by_cases hxL : x ∈ ctx.Light
              · exact absurd hvx (hv0_notL x hxL).2
              · have hxH : x ∈ ctx.Heavy := by rcases ctx.hw_split x with h4 | h6; exact absurd (mem_filter.mpr ⟨mem_univ x, h4⟩) hxL; exact mem_filter.mpr ⟨mem_univ x, h6⟩
                by_contra hne
                have hxne0 : x ≠ c := fun h => hne (mem_insert.mpr (Or.inl h))
                have hxne1 : x ≠ c1 := fun h => hne (mem_insert.mpr (Or.inr (mem_singleton.mpr h)))
                have h3 : 3 ≤ ∑ y ∈ ctx.Heavy, (ctx.A y).card := by
                  have hsub3 : insert x (insert c {c1}) ⊆ ctx.Heavy :=
                    insert_subset hxH (insert_subset (hU_H hcU) (singleton_subset_iff.mpr (hU_H hc1U)))
                  have hle := sum_le_sum_of_subset (f := fun y => (ctx.A y).card) hsub3
                  rw [sum_insert (fun h => by rcases mem_insert.mp h with rfl | h'; exact hxne0 rfl; exact hxne1 (mem_singleton.mp h')),
                      sum_insert (notMem_singleton.mpr hne1c.symm), sum_singleton] at hle
                  have hp1 : 1 ≤ (ctx.A x).card := card_pos.mpr ⟨v0, hvx⟩
                  have hp2 : 1 ≤ (ctx.A c1).card := card_pos.mpr ⟨v0, hv0A1⟩
                  omega
                omega
            exact (card_le_card hsub).trans (by rw [card_pair hne1c.symm])
          have hge2 : 2 ≤ ctx.need v0 := by
            rw [← ctx.hAdeg v0 (ctx.hAsub c hv0A)]
            have hsub : ({c, c1} : Finset (Fin 7)) ⊆ univ.filter fun x => v0 ∈ ctx.A x :=
              insert_subset (mem_filter.mpr ⟨mem_univ c, hv0A⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ c1, hv0A1⟩))
            exact (by rw [card_pair hne1c.symm] : 2 ≤ ({c, c1} : Finset (Fin 7)).card).trans (card_le_card hsub)
          omega
        have hdL3_le1 : ctx.d4 v0 + ctx.d3 v0 ≤ 1 := by
          rw [← ctx.card_S_mem_eq_dL3 v0]
          have hsub : univ.filter (fun x : Fin 7 => v0 ∈ ctx.S x) ⊆ (ctx.Heavy.erase c).erase c1 := fun x hx => by
            have hvS := (mem_filter.mp hx).2
            have hxH : x ∈ ctx.Heavy := by
              rcases ctx.hw_split x with h4 | h6
              · exact absurd hvS (hv0_notL x (mem_filter.mpr ⟨mem_univ x, h4⟩)).1
              · exact mem_filter.mpr ⟨mem_univ x, h6⟩
            exact mem_erase.mpr ⟨fun h => (ctx.hAval c1 v0 hv0A1).1 (h ▸ hvS),
              mem_erase.mpr ⟨fun h => (ctx.hAval c v0 hv0A).1 (h ▸ hvS), hxH⟩⟩
          have hc := card_le_card hsub
          rw [card_erase_of_mem (mem_erase.mpr ⟨hne1c, hU_H hc1U⟩), card_erase_of_mem (hU_H hcU), hH3] at hc; exact hc
        have hnd := ctx.hneed_def v0; rw [if_pos (ctx.hAsub c hv0A), if_neg hst.2.1] at hnd
        change ctx.need v0 = ctx.d2 v0 - 5 at hnd; have := ctx.deg12 v0; omega
      · -- Heavy = 4, Light = 3!
        have hH4 : ctx.Heavy.card = 4 := by omega
        have hL3 : ctx.Light.card = 3 := by omega
        obtain ⟨hHsum, haH2, hHchar⟩ := hH4_f hH4
        by_cases hW1_7 : ctx.W c1 = 7
        · -- Both c, c1 have w = 6, W = 7, Hbonus = 0 => Hbonus_w66_ge1 gives d2 v0 >= 8 => need v0 >= 3!
          -- So v0 is in >= 3 Heavy A's (since saved = 0), so d4 v0 + d3 v0 <= 1 => d2 v0 >= 9 => need v0 >= 4 => ALL 4 Heavy A's => d4+d3 = 0 => v0 = s ∈ F!
          have hw1_6 : ctx.w c1 = 6 := by have := (mem_filter.mp (hU_H hc1U)).2; have := card_pos.mpr ⟨v0, hv0A1⟩; dsimp only [W] at hW1_7; omega
          have hst1 := ctx.stuck_W7_char hc1U hW1_7 (hno c1 hc1U) v0 hv0A1
          have hd2_ge8 : 8 ≤ ctx.d2 v0 := by
            by_contra hlt
            have := ctx.Hbonus_w66_ge1 hne1c.symm hw6 hw1_6 hv0A hv0A1 (by omega); omega
          have hnd_ge3 : 3 ≤ ctx.need v0 := by
            have hnd := ctx.hneed_def v0; rw [if_pos (ctx.hAsub c hv0A), if_neg hst.2.1] at hnd
            change ctx.need v0 = ctx.d2 v0 - 5 at hnd; omega
          -- Every x with v0 ∈ A x is in Heavy, and every x with v0 ∈ S x is in Heavy (and disjoint from A)!
          -- So (d4 v0 + d3 v0) + need v0 <= Heavy.card = 4!
          -- Wait: (d4 + d3) + need = 7 - (2*d4 + d3) <= 4 => 2*d4 + d3 >= 3 => d2 v0 <= 7, contradicts hd2_ge8!
          have hsubH : univ.filter (fun x : Fin 7 => v0 ∈ ctx.S x ∨ v0 ∈ ctx.A x) ⊆ ctx.Heavy := fun x hx => by
            rcases ctx.hw_split x with h4 | h6
            · exfalso; have hnot := hv0_notL x (mem_filter.mpr ⟨mem_univ x, h4⟩)
              rcases (mem_filter.mp hx).2 with hS | hA; exact hnot.1 hS; exact hnot.2 hA
            · exact mem_filter.mpr ⟨mem_univ x, h6⟩
          have hle4 := card_le_card hsubH; rw [hSA_card v0 (ctx.hAsub c hv0A), hH4] at hle4
          have hSA := hSA_eq v0 (ctx.hAsub c hv0A); rw [if_neg hst.2.1] at hSA
          have := ctx.deg12 v0; omega
        · -- 8 <= W c1 => every Light cL has 8 <= W cL (sum_L W >= 24) => sumW >= 26 + 2 + 24 = 52!
          -- Only P = 4, sumW = 52, W cL = 8 for all Light => A cL = P => v0 ∈ A cL, contradicts hv0_notL!
          have hL3 : ctx.Light.card = 3 := by omega
          rw [hL3] at hsum_L_ge
          have hW1_8 : 8 ≤ ctx.W c1 := by omega
          by_cases hP5 : 5 ≤ ctx.P.card
          · have := ctx.sumW_P5 hP5; omega
          · have hP4eq : ctx.P.card = 4 := by omega
            obtain ⟨cL, hcL⟩ := card_pos.mp (by omega : 0 < ctx.Light.card)
            have hW8 := hL_ge_W1 cL hcL
            have hsubA : ctx.A cL ⊆ ctx.P.erase v0 := fun x hx =>
              mem_erase.mpr ⟨fun h => (hv0_notL cL hcL).2 (h ▸ hx), ctx.hAsub cL hx⟩
            have hcA := card_le_card hsubA; rw [card_erase_of_mem (ctx.hAsub c hv0A), hP4eq] at hcA
            have := (mem_filter.mp hcL).2; dsimp only [W] at hW8 hW1_8; omega
  -- Step 2: Now every c ∈ U has 8 <= W c! Pick c0 ∈ U10 minimizing W!
  have hex_le10 : ∃ c ∈ U, ctx.w c ≤ 10 := by
    by_contra hnone; push Not at hnone
    obtain ⟨c, hcU, hcan⟩ := ctx.peel_all_w11 hUsub hUne (fun c hc => by have := hnone c hc; have := ctx.w_le11_of_active (hUsub hc); omega)
    exact hno c hcU hcan
  let U10 := U.filter fun c => ctx.w c ≤ 10
  have hU10ne : U10.Nonempty := by obtain ⟨c, hcU, hw⟩ := hex_le10; exact ⟨c, mem_filter.mpr ⟨hcU, hw⟩⟩
  obtain ⟨c0, hc0_10, hc0_min⟩ := Finset.exists_min_image U10 ctx.W hU10ne
  have hc0U := (mem_filter.mp hc0_10).1; have hw0_le10 := (mem_filter.mp hc0_10).2
  have hc0H := hU_H hc0U; have hw0_ge6 := (mem_filter.mp hc0H).2
  have hW0_ge8 := hall8 c0 hc0U
  have hA0_pos : 1 ≤ (ctx.A c0).card := card_pos.mpr (mem_filter.mp (hUsub hc0U)).2

  -- Actually let us keep Low := Light.filter (fun cL => W cL + 1 <= W c0)!
  let Low := ctx.Light.filter fun cL => ctx.W cL + 1 ≤ ctx.W c0
  have hdb : ∀ v ∈ ctx.A c0, Low.card ≤ ctx.Hbonus v c0 + ctx.saved U v := fun v hvA => by
    have hsub : Low ⊆ univ.filter fun c' : Fin 7 => c' ∉ U ∧ ctx.w c' ≤ 4 ∧
        (ctx.W c' + 2 ≤ ctx.W c0 ∨ (6 ≤ ctx.w c0 ∧ ctx.W c' + 1 ≤ ctx.W c0)) := fun cL hcL =>
      mem_filter.mpr ⟨mem_univ cL, hLight_out cL (mem_filter.mp hcL).1,
        (mem_filter.mp (mem_filter.mp hcL).1).2, Or.inr ⟨hw0_ge6, (mem_filter.mp hcL).2⟩⟩
    exact (card_le_card hsub).trans (ctx.double_bonus_of_light_out hc0U hvA)
  have hLow_add : Low.card + 7 ≤ ctx.W c0 := by
    by_contra hlt
    exact hno c0 hc0U (Or.inl fun b => by
      by_cases hbr : (ctx.A c0).card ≤ b
      · exact (card_le_card (filter_subset _ _)).trans hbr
      · have h0 : ((ctx.A c0).filter fun v => ctx.score U c0 v ≤ b).card = 0 := by
          rw [card_eq_zero, eq_empty_iff_forall_notMem]
          intro v hv; have hms := ctx.master_score hc0U (mem_filter.mp hv).1
          have hd := hdb v (mem_filter.mp hv).1; have := (mem_filter.mp hv).2; dsimp only [W] at hlt; omega
        omega)
  have htight_of_Low : Low.card + 7 = ctx.W c0 →
      ∀ v ∈ ctx.A c0, v ∉ ctx.F ∧ ctx.Hbonus v c0 + ctx.saved U v = Low.card := fun hLeq => by
    have hge : ∀ v ∈ ctx.A c0, (ctx.A c0).card - 1 ≤ ctx.score U c0 v := fun v hv => by
      have hms := ctx.master_score hc0U hv; have hd := hdb v hv; dsimp only [W] at hLeq; omega
    have hall_eq : ∀ v ∈ ctx.A c0, ctx.score U c0 v = (ctx.A c0).card - 1 := by
      by_contra hex; push Not at hex
      obtain ⟨v0, hv0A, hv0ne⟩ := hex
      have hv0ge : (ctx.A c0).card ≤ ctx.score U c0 v0 := by have := hge v0 hv0A; omega
      exact hno c0 hc0U (Or.inl fun b => by
        by_cases hbr : (ctx.A c0).card ≤ b
        · exact (card_le_card (filter_subset _ _)).trans hbr
        · by_cases hbe : b = (ctx.A c0).card - 1
          · have hsub : (ctx.A c0).filter (fun v => ctx.score U c0 v ≤ b) ⊆ (ctx.A c0).erase v0 := fun v hv =>
              mem_erase.mpr ⟨fun h => by subst h; have := (mem_filter.mp hv).2; omega, (mem_filter.mp hv).1⟩
            have hc := card_le_card hsub; rw [card_erase_of_mem hv0A] at hc; omega
          · have h0 : ((ctx.A c0).filter fun v => ctx.score U c0 v ≤ b).card = 0 := by
              rw [card_eq_zero, eq_empty_iff_forall_notMem]
              intro v hv; have := hge v (mem_filter.mp hv).1; have := (mem_filter.mp hv).2; omega
            omega)
    intro v hv
    have hms := ctx.master_score hc0U hv; have hd := hdb v hv; have heq := hall_eq v hv
    dsimp only [W] at hLeq
    have hnF : v ∉ ctx.F := fun hF => by rw [if_pos hF] at hms; omega
    rw [if_neg hnF] at hms; exact ⟨hnF, by omega⟩
  -- Helper: when Light \ Low is nonempty (with cBig ∈ Light \ Low), sum_L W >= Light.card * W c0 - 4 * Low.card!
  have hsumL_of_Rem : (ctx.Light \ Low).Nonempty →
      ctx.Light.card * ctx.W c0 ≤ (∑ cL ∈ ctx.Light, ctx.W cL) + 4 * Low.card := fun ⟨cBig, hcBig⟩ => by
    have hcBigL := (mem_sdiff.mp hcBig).1
    have hWBig : ctx.W c0 ≤ ctx.W cBig := by
      by_contra hlt; exact (mem_sdiff.mp hcBig).2 (mem_filter.mpr ⟨hcBigL, by omega⟩)
    have hLow_lb : ∀ cL ∈ Low, ctx.W c0 - 4 ≤ ctx.W cL := fun cL hcL => by
      have hcLm := (mem_filter.mp hcL).1; have hwL4 := (mem_filter.mp hcLm).2
      by_cases hgap : ctx.W cL + 2 ≤ ctx.W cBig
      · have hsub : ctx.A cBig ⊆ ctx.S cL ∪ ctx.A cL := fun v hvA => by
          by_cases hvS : v ∈ ctx.S cL
          · exact mem_union_left _ hvS
          · by_cases hvAL : v ∈ ctx.A cL
            · exact mem_union_right _ hvAL
            · exfalso
              have hav := ctx.avail_light_ge2 (ctx.hAsub cBig hvA) hwL4 hvS
              have hm := ctx.move1 hvA hvS hvAL (by omega); omega
        have hle := (card_le_card hsub).trans (card_union_le (ctx.S cL) (ctx.A cL))
        rw [← ctx.hw_def cL] at hle
        have := (mem_filter.mp hcBigL).2; dsimp only [W] at hWBig ⊢; omega
      · omega
    have hu : (ctx.Light \ Low) ∪ Low = ctx.Light := sdiff_union_of_subset (filter_subset _ _)
    have hd : Disjoint (ctx.Light \ Low) Low := disjoint_sdiff_self_left
    have hsp : ∑ cL ∈ ctx.Light, ctx.W cL = ∑ cL ∈ ctx.Light \ Low, ctx.W cL + ∑ cL ∈ Low, ctx.W cL := by
      conv_lhs => rw [← hu]
      exact sum_union hd
    have h1 : (ctx.Light \ Low).card * ctx.W c0 ≤ ∑ cL ∈ ctx.Light \ Low, ctx.W cL := by
      calc _ = ∑ _cL ∈ ctx.Light \ Low, ctx.W c0 := by simp
        _ ≤ _ := sum_le_sum fun cL hcL => by
            by_contra hlt; exact (mem_sdiff.mp hcL).2 (mem_filter.mpr ⟨(mem_sdiff.mp hcL).1, by omega⟩)
    have h2 : Low.card * (ctx.W c0 - 4) ≤ ∑ cL ∈ Low, ctx.W cL := by
      calc _ = ∑ _cL ∈ Low, (ctx.W c0 - 4) := by simp
        _ ≤ _ := sum_le_sum hLow_lb
    have hcard_sp : (ctx.Light \ Low).card + Low.card = ctx.Light.card := by
      rw [← card_union_of_disjoint hd, hu]
    have hmul_sub : Low.card * (ctx.W c0 - 4) + 4 * Low.card = Low.card * ctx.W c0 := by
      have : Low.card * (ctx.W c0 - 4) + Low.card * 4 = Low.card * ctx.W c0 := by
        rw [← mul_add, Nat.sub_add_cancel (by omega)]
      linarith
    nlinarith
  -- Split on Heavy.card ∈ {2, 3, 4}!
  by_cases hH2 : ctx.Heavy.card = 2
  · -- Case 1: Heavy.card = 2, Light.card = 5!
    have hL5 : ctx.Light.card = 5 := by omega
    have hH18 := hH2_18 hH2
    by_cases hRem : (ctx.Light \ Low).Nonempty
    · have hLlb := hsumL_of_Rem hRem
      rw [hL5] at hLlb
      have hLow_le4 : Low.card ≤ 4 := by
        have := card_sdiff_of_subset (filter_subset (fun cL => ctx.W cL + 1 ≤ ctx.W c0) ctx.Light)
        have hpos : 1 ≤ (ctx.Light \ Low).card := card_pos.mpr hRem; omega
      omega
    · -- Low = Light (Low.card = 5, W c0 >= 12, |A c0| >= 2)!
      rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at hRem
      have hLow_eq : Low = ctx.Light := subset_antisymm (filter_subset _ _) hRem
      have hLow5 : Low.card = 5 := by rw [hLow_eq, hL5]
      have hW0_12 : 12 ≤ ctx.W c0 := by omega
      have hA0_ge2 : 2 ≤ (ctx.A c0).card := by dsimp only [W] at hW0_12; omega
      -- Every v ∈ A c0 is covered by all 5 Light colors + c0 = 6 colors => d4 v = 0 (v ∈ W0) AND d2 v >= 10!
      have hA0_W0 : ∀ v ∈ ctx.A c0, ctx.d4 v = 0 ∧ 10 ≤ ctx.d2 v := fun v hvA => by
        have hsub6 : insert c0 ctx.Light ⊆ univ.filter fun c : Fin 7 => v ∈ ctx.S c ∨ v ∈ ctx.A c :=
          insert_subset (mem_filter.mpr ⟨mem_univ c0, Or.inr hvA⟩) fun cL hcL => by
            have hmL : cL ∈ Low := hLow_eq.symm ▸ hcL
            have hWlt : ctx.W cL + 1 ≤ ctx.W c0 := (mem_filter.mp hmL).2
            have hwL4 := (mem_filter.mp hcL).2
            refine mem_filter.mpr ⟨mem_univ cL, ?_⟩
            by_contra hne; push Not at hne
            have hav := ctx.avail_light_ge2 (ctx.hAsub c0 hvA) hwL4 hne.1
            have hm := ctx.moveH hvA hne.1 hne.2 (by omega) hw0_ge6 hwL4; omega
        have hc0nL : c0 ∉ ctx.Light := fun h => by have := (mem_filter.mp h).2; omega
        have h6le := card_le_card hsub6
        rw [card_insert_of_notMem hc0nL, hSA_card v (ctx.hAsub c0 hvA)] at h6le
        have hSA := hSA_eq v (ctx.hAsub c0 hvA); have := ctx.deg12 v
        split_ifs at hSA <;> exact ⟨by omega, by omega⟩
      have hW0_2 := ctx.two_W0P_add_P_le9
      by_cases hA0_3 : 3 ≤ (ctx.A c0).card
      · have hsub : ctx.A c0 ⊆ ctx.P.filter fun v => ctx.d4 v = 0 := fun v hv =>
          mem_filter.mpr ⟨ctx.hAsub c0 hv, (hA0_W0 v hv).1⟩
        have := hA0_3.trans (card_le_card hsub); omega
      · -- |A c0| = 2 => W c0 = 12 = Low.card + 7 => A c0 ∩ F = empty => s ∉ A c0, yet d2 s >= 10 => s ∈ W0 => |W0 ∩ P| >= 3!
        have hW0_eq12 : ctx.W c0 = 12 := by dsimp only [W] at hW0_12 ⊢; omega
        have htight := htight_of_Low (by omega)
        obtain ⟨v1, hv1A⟩ := card_pos.mp (by omega : 0 < (ctx.A c0).card)
        have hds10 : 10 ≤ ctx.d2 ctx.s := by
          have := ctx.hsmax v1 (ctx.hAsub c0 hv1A); change ctx.d2 v1 ≤ ctx.d2 ctx.s at this
          have := (hA0_W0 v1 hv1A).2; omega
        have hs_d40 : ctx.d4 ctx.s = 0 := by have := ctx.deg12 ctx.s; omega
        have hsnA0 : ctx.s ∉ ctx.A c0 := fun h => (htight ctx.s h).1 ctx.hsF
        have hsub : insert ctx.s (ctx.A c0) ⊆ ctx.P.filter fun v => ctx.d4 v = 0 :=
          insert_subset (mem_filter.mpr ⟨ctx.hFsub ctx.hsF, hs_d40⟩) fun v hv =>
            mem_filter.mpr ⟨ctx.hAsub c0 hv, (hA0_W0 v hv).1⟩
        have hc := card_le_card hsub; rw [card_insert_of_notMem hsnA0] at hc; omega
  · by_cases hH3 : ctx.Heavy.card = 3
    · -- Case 2: Heavy.card = 3, Light.card = 4!
      have hL4 : ctx.Light.card = 4 := by omega
      obtain ⟨hHsum, haH1⟩ := hH3_f hH3
      by_cases hRem : (ctx.Light \ Low).Nonempty
      · -- Light \ Low nonempty: sum_L W >= 4*W c0 - 4*Low.card >= 28!
        -- Plus H_sum >= 22 + sum_H |A| >= 2 => sumW >= 52!
        have hLlb := hsumL_of_Rem hRem
        rw [hL4] at hLlb
        have hLow_eq : Low.card + 7 = ctx.W c0 := by omega
        by_cases hP5 : 5 ≤ ctx.P.card
        · have := ctx.sumW_P5 hP5; omega
        · -- P = 4, sumW = 52, a_H = 1, sum_H |A| = 2, sum_L W = 28!
          have hP4eq : ctx.P.card = 4 := by omega
          have htight := htight_of_Low hLow_eq
          obtain ⟨cBig, hcBig⟩ := hRem
          have hcBigL := (mem_sdiff.mp hcBig).1
          have hWBig_ge : ctx.W c0 ≤ ctx.W cBig := by
            by_contra hlt; exact (mem_sdiff.mp hcBig).2 (mem_filter.mpr ⟨hcBigL, by omega⟩)
          have hWBig_le8 : ctx.W cBig ≤ 8 := by
            have := card_le_card (ctx.hAsub cBig); have := (mem_filter.mp hcBigL).2; dsimp only [W]; omega
          have hW0_8 : ctx.W c0 = 8 := by omega
          have hLow1 : Low.card = 1 := by omega
          obtain ⟨cLow, hcLow_eq⟩ := card_eq_one.mp hLow1
          have hcLow_m : cLow ∈ Low := hcLow_eq ▸ mem_singleton_self cLow
          have hcLowL := (mem_filter.mp hcLow_m).1
          -- Since sum_L W = 28 and the 3 colors in Light \ Low each have W >= 8, W cLow = 4!
          have hWLow_4 : ctx.W cLow = 4 := by
            have hu : (ctx.Light \ Low) ∪ Low = ctx.Light := sdiff_union_of_subset (filter_subset _ _)
            have hd : Disjoint (ctx.Light \ Low) Low := disjoint_sdiff_self_left
            have hsp : ∑ cL ∈ ctx.Light, ctx.W cL = ∑ cL ∈ ctx.Light \ Low, ctx.W cL + ctx.W cLow := by
              conv_lhs => rw [← hu]
              rw [sum_union hd, hcLow_eq, sum_singleton]
            have h3_24 : 24 ≤ ∑ cL ∈ ctx.Light \ Low, ctx.W cL := by
              calc 24 = 3 * 8 := by norm_num
                _ = (ctx.Light \ Low).card * 8 := by rw [card_sdiff_of_subset (filter_subset _ _), hL4, hLow1]
                _ = ∑ _cL ∈ ctx.Light \ Low, 8 := by simp
                _ ≤ _ := sum_le_sum fun cL hcL => by
                    by_contra hlt; exact (mem_sdiff.mp hcL).2 (mem_filter.mpr ⟨(mem_sdiff.mp hcL).1, by omega⟩)
            have hsub_big : ctx.A cBig ⊆ ctx.S cLow ∪ ctx.A cLow := fun v hvA => by
              by_cases hvS : v ∈ ctx.S cLow
              · exact mem_union_left _ hvS
              · by_cases hvAL : v ∈ ctx.A cLow
                · exact mem_union_right _ hvAL
                · exfalso
                  have hav := ctx.avail_light_ge2 (ctx.hAsub cBig hvA) (mem_filter.mp hcLowL).2 hvS
                  have hm := ctx.move1 hvA hvS hvAL (by omega); omega
            have hWLow_ge4 : 4 ≤ ctx.W cLow := by
              have hle := (card_le_card hsub_big).trans (card_union_le (ctx.S cLow) (ctx.A cLow))
              rw [← ctx.hw_def cLow] at hle
              have hWBig8 : 8 ≤ ctx.W cBig := by omega
              have := (mem_filter.mp hcBigL).2; dsimp only [W] at hWBig8 ⊢; omega
            omega
          -- If w cLow = 3 => a cLow = 0 => a_L <= 3 => a_H >= 2, contradicts a_H = 1!
          have hwLow_4 : ctx.w cLow = 4 := by
            by_contra hne
            have hwLow3 : ctx.w cLow = 3 := by have := ctx.hw_ge3 cLow; have := (mem_filter.mp hcLowL).2; omega
            have haLow0 : ctx.a cLow = 0 := by have := ctx.hw_ab cLow; omega
            have haL_le3 : ∑ cL ∈ ctx.Light, ctx.a cL ≤ 3 := by
              rw [← add_sum_erase ctx.Light ctx.a hcLowL, haLow0, zero_add]
              calc _ ≤ ∑ _cL ∈ ctx.Light.erase cLow, 1 := sum_le_sum fun cL hcL => by
                    have := ctx.hlight_sing cL (mem_filter.mp (mem_of_mem_erase hcL)).2; have := ctx.hcnt_ab cL; omega
                _ = 3 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hcLowL, hL4]
            have ha_sp : ∑ cL ∈ ctx.Light, ctx.a cL + ∑ cH ∈ ctx.Heavy, ctx.a cH = 5 := by
              rw [← sum_union hdLH, huLH]; exact ctx.hsum_a
            have haH1_eq : ∑ cH ∈ ctx.Heavy, ctx.a cH = 1 := by omega
            omega
          -- So w cLow = 4, A cLow = empty, A cBig = P ⊆ S cLow = BLow (a 4-block), while A c0 ∩ F = empty => F ≠ P => hF_blk gives F >= 5!
          have hALow_emp : ctx.A cLow = ∅ := by
            rw [← card_eq_zero]; dsimp only [W] at hWLow_4; omega
          have hABig_eqP : ctx.A cBig = ctx.P := eq_of_subset_of_card_le (ctx.hAsub cBig) (by
            have hWBig8 : 8 ≤ ctx.W cBig := by omega
            have := (mem_filter.mp hcBigL).2; dsimp only [W] at hWBig8; omega)
          have hP_sub_SLow : ctx.P ⊆ ctx.S cLow := fun v hvP => by
            by_contra hvS
            have hav := ctx.avail_light_ge2 hvP (by omega) hvS
            have hm := ctx.move1 (hABig_eqP.symm ▸ hvP) hvS (by rw [hALow_emp]; exact notMem_empty v) (by omega); omega
          obtain ⟨BLow, hBLeq⟩ := card_eq_one.mp (ctx.hlight_sing cLow (by omega))
          have hSL_eq : ctx.S cLow = BLow.1 := by rw [ctx.hS_def cLow, hBLeq, singleton_biUnion]
          have hBL4 : BLow.1.card = 4 := by rw [ctx.hw_def cLow, hSL_eq] at hwLow_4; exact hwLow_4
          have hBP_4 : (BLow.1 ∩ ctx.P).card = 4 := by
            have hEq : BLow.1 ∩ ctx.P = ctx.P := inter_eq_right.mpr (hSL_eq ▸ hP_sub_SLow)
            rw [hEq, hP4eq]
          obtain ⟨v0, hv0A0⟩ := card_pos.mp hA0_pos
          have hFneP : ctx.F.card ≠ ctx.P.card := fun h => by
            have hFeq : ctx.F = ctx.P := eq_of_subset_of_card_le ctx.hFsub (by omega)
            exact (htight v0 hv0A0).1 (hFeq.symm ▸ ctx.hAsub c0 hv0A0)
          rcases ctx.hF_blk BLow.1 (mem_filter.mpr ⟨(mem_filter.mp BLow.2).1, hBL4⟩) (by omega) with heq | hge
          · exact hFneP heq
          · have hFle4 : ctx.F.card ≤ 4 := (card_le_card ctx.hFsub).trans (by omega); omega
      · -- Heavy = 3, Low = Light (Low.card = 4, W c0 >= 11)!
        rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at hRem
        have hLow_eq : Low = ctx.Light := subset_antisymm (filter_subset _ _) hRem
        have hLow4 : Low.card = 4 := by rw [hLow_eq, hL4]
        have hW0_11 : 11 ≤ ctx.W c0 := by omega
        -- Every cH ∈ Heavy has 10 <= W cH!
        -- Wait: prove for BOTH c1, c2 ∈ Heavy.erase c0 that 10 <= W cH!
        -- Let SmallH := (Heavy.erase c0).filter (fun cH => W cH <= 9).
        -- First check every v ∈ A c0 is covered by all 4 Light colors + c0!
        have hv_Light_cov : ∀ cH ∈ ctx.Heavy, 10 ≤ ctx.W cH → ∀ v ∈ ctx.A cH, ∀ cL ∈ ctx.Light,
            ctx.W cL ≤ 9 → v ∈ ctx.S cL ∨ v ∈ ctx.A cL := fun cH hcHH hWH10 v hvA cL hcL hWL9 => by
          by_contra hne; push Not at hne
          have hwL4 := (mem_filter.mp hcL).2
          have hav := ctx.avail_light_ge2 (ctx.hAsub cH hvA) hwL4 hne.1
          have hm := ctx.moveH hvA hne.1 hne.2 (by omega) (mem_filter.mp hcHH).2 hwL4; omega
        -- First prove: every cH ∈ Heavy.erase c0 has 10 <= W cH!
        -- Why? Because for ANY v ∈ A c0, v ∈ S cL ∪ A cL for all 4 Light colors + c0 => need v + Hbonus_L(v) >= 5 => d2 v + Hbonus_L(v) >= 10!
        -- Wait: what if w cH = 10 or 11?
        --   If cH ∈ U: if w cH <= 10 then W cH >= W c0 >= 11; if w cH = 11 then |A cH| >= 1 => W cH >= 12!
        --   If cH ∉ U: w cH <= 10 (if w cH = 11 => W cH >= 11 >= 10 anyway!).
        --     Wait: if w cH = 10 => H_sum = 21 + a_H <= 26, and w c0 <= 10!
        --     Actually check d2 v + Hbonus_L(v) >= 10 + [v in F] for v ∈ A c0:
        --     If w cH <= 9: avail v cH >= 10 - 9 = 1 ALWAYS!
        --     If w cH = 10: if W cH <= 9, impossible since w cH = 10 <= W cH!!
        -- BOOM!! If W cH <= 9, then w cH <= W cH <= 9, so avail v cH >= 10 - 9 = 1 AUTOMATICALLY!!
        have hA0_avail_ge1 : ∀ v ∈ ctx.A c0, ∀ cH ∈ ctx.Heavy, ctx.w cH ≤ 9 → v ∉ ctx.S cH → 1 ≤ ctx.avail v cH :=
          fun v hvA cH hcHH hw9 hvnotS => by
            have hcovL : ∀ cL ∈ ctx.Light, v ∈ ctx.S cL ∨ v ∈ ctx.A cL := fun cL hcL => by
              have hWlt := (mem_filter.mp (hLow_eq.symm ▸ hcL)).2
              by_contra hne; push Not at hne
              have hav := ctx.avail_light_ge2 (ctx.hAsub c0 hvA) (mem_filter.mp hcL).2 hne.1
              have hm := ctx.moveH hvA hne.1 hne.2 (by omega) hw0_ge6 (mem_filter.mp hcL).2; omega
            have hL_SL : (ctx.Light.filter fun cL => v ∈ ctx.S cL).card ≤ ctx.Hbonus v cH := by
              have hsub : ctx.Light.filter (fun cL => v ∈ ctx.S cL) ⊆
                  univ.filter fun c' : Fin 7 => c' ≠ cH ∧ v ∈ ctx.S c' ∧
                    (ctx.w c' ≤ 4 ∨ ∃ A : ↑ctx.L3, ctx.c3 A = c' ∧ v ∈ A.1 ∧ ctx.w cH + A.1.card < ctx.w c') := fun cL hcL => by
                have hcLm := (mem_filter.mp hcL).1; have hwL := (mem_filter.mp hcLm).2
                exact mem_filter.mpr ⟨mem_univ cL, fun h => by subst h; have := (mem_filter.mp hcHH).2; omega, (mem_filter.mp hcL).2, Or.inl hwL⟩
              exact (card_le_card hsub).trans (ctx.Hbonus_ge_light_and_heavy v cH)
            have hL_AL : (ctx.Light.filter fun cL => v ∈ ctx.A cL).card + 1 ≤ ctx.need v := by
              rw [← ctx.hAdeg v (ctx.hAsub c0 hvA)]
              have hsub : insert c0 (ctx.Light.filter fun cL => v ∈ ctx.A cL) ⊆ univ.filter fun c : Fin 7 => v ∈ ctx.A c :=
                insert_subset (mem_filter.mpr ⟨mem_univ c0, hvA⟩) fun cL hcL => mem_filter.mpr ⟨mem_univ cL, (mem_filter.mp hcL).2⟩
              have hc0n : c0 ∉ ctx.Light.filter fun cL => v ∈ ctx.A cL := fun h => by
                have := (mem_filter.mp (mem_filter.mp h).1).2; omega
              have hc := card_le_card hsub; rw [card_insert_of_notMem hc0n] at hc; exact hc
            have h4le : 4 ≤ (ctx.Light.filter fun cL => v ∈ ctx.S cL).card + (ctx.Light.filter fun cL => v ∈ ctx.A cL).card := by
              have hcov : ctx.Light ⊆ (ctx.Light.filter fun cL => v ∈ ctx.S cL) ∪ (ctx.Light.filter fun cL => v ∈ ctx.A cL) :=
                fun cL hcL => by
                  rcases hcovL cL hcL with hS | hA
                  · exact mem_union_left _ (mem_filter.mpr ⟨hcL, hS⟩)
                  · exact mem_union_right _ (mem_filter.mpr ⟨hcL, hA⟩)
              have := (card_le_card hcov).trans (card_union_le _ _); omega
            have hnd := ctx.hneed_def v; rw [if_pos (ctx.hAsub c0 hvA)] at hnd
            change ctx.need v = if v ∈ ctx.F then ctx.d2 v - 6 else ctx.d2 v - 5 at hnd
            have hav := ctx.avail_ge_H hvnotS
            split_ifs at hnd <;> omega
        -- Check ALL cH ∈ Heavy have 10 <= W cH (if W cH <= 9, then w cH <= 9 and every v ∈ A c0 has v ∈ S cH ∨ v ∈ A cH!):
        have hAllH_ge10 : ∀ cH ∈ ctx.Heavy, 10 ≤ ctx.W cH := fun cH hcHH => by
          by_contra hlt
          have hWH9 : ctx.W cH ≤ 9 := by omega
          have hwH9 : ctx.w cH ≤ 9 := by dsimp only [W] at hWH9; omega
          have hcHU : cH ∉ U := fun hU => by
            by_cases hw10 : ctx.w cH ≤ 10
            · have := hc0_min cH (mem_filter.mpr ⟨hU, hw10⟩); omega
            · omega
          -- Every v ∈ A c0 lies in S cH ∨ A cH!
          have hA0_covH : ∀ v ∈ ctx.A c0, v ∈ ctx.S cH ∨ v ∈ ctx.A cH := fun v hvA => by
            by_contra hne; push Not at hne
            have hav := hA0_avail_ge1 v hvA cH hcHH hwH9 hne.1
            have hm := ctx.move1 hvA hne.1 hne.2 hav; omega
          -- Every v ∈ A c0 is covered by Light (4) + c0 (1) + cH (1) = 6 colors => d4 v = 0 (v ∈ W0) AND d2 v >= 10!
          have hA0_W0 : ∀ v ∈ ctx.A c0, ctx.d4 v = 0 ∧ 10 ≤ ctx.d2 v := fun v hvA => by
            have hneH0 : cH ≠ c0 := fun h => hcHU (h ▸ hc0U)
            have hsub6 : insert c0 (insert cH ctx.Light) ⊆ univ.filter fun c : Fin 7 => v ∈ ctx.S c ∨ v ∈ ctx.A c :=
              insert_subset (mem_filter.mpr ⟨mem_univ c0, Or.inr hvA⟩)
                (insert_subset (mem_filter.mpr ⟨mem_univ cH, hA0_covH v hvA⟩) fun cL hcL => by
                  have hWlt := (mem_filter.mp (hLow_eq.symm ▸ hcL)).2
                  refine mem_filter.mpr ⟨mem_univ cL, ?_⟩
                  by_contra hne; push Not at hne
                  have hav := ctx.avail_light_ge2 (ctx.hAsub c0 hvA) (mem_filter.mp hcL).2 hne.1
                  have hm := ctx.moveH hvA hne.1 hne.2 (by omega) hw0_ge6 (mem_filter.mp hcL).2; omega)
            have hHnL : cH ∉ ctx.Light := fun h => by have := (mem_filter.mp h).2; have := (mem_filter.mp hcHH).2; omega
            have hc0n : c0 ∉ insert cH ctx.Light := fun h => by
              rcases mem_insert.mp h with rfl | hL
              · exact hneH0 rfl
              · have := (mem_filter.mp hL).2; omega
            have h6le := card_le_card hsub6
            rw [card_insert_of_notMem hc0n, card_insert_of_notMem hHnL, hSA_card v (ctx.hAsub c0 hvA)] at h6le
            have hSA := hSA_eq v (ctx.hAsub c0 hvA); have := ctx.deg12 v
            split_ifs at hSA <;> exact ⟨by omega, by omega⟩
          -- If |A c0| >= 3 => |W0| >= 3, impossible! If |A c0| = 2 and W c0 = 11 => A c0 ∩ F = empty => s ∈ W0 too => |W0| >= 3!
          -- What if |A c0| = 2 and W c0 = 12 (w c0 = 10)? Wait: w c0 = 10, |A c0| = 2, W c0 = 12 => hW0_11 gives Low.card = 4:
          -- Even if |A c0| = 1 (w c0 = 10, W c0 = 11): hU_ge2_of_A1 gives c1 ∈ U, c1 ≠ c0, v0 ∈ A c1!
          -- Since cH ∉ U, c1 ≠ cH, so v0 is covered by Light (4) + c0 + c1 + cH = 7 colors => d4=d3=0 => v0 = s ∈ F, contradicts htight!
          have hW0_2 := ctx.two_W0P_add_P_le9
          by_cases hA0_1 : (ctx.A c0).card = 1
          · obtain ⟨v0, hv0eq⟩ := card_eq_one.mp hA0_1
            have hv0A : v0 ∈ ctx.A c0 := hv0eq ▸ mem_singleton_self v0
            obtain ⟨c1, hc1U, hne10, hsub1⟩ := hU_ge2_of_A1 c0 hc0U hA0_1
            have hv0A1 : v0 ∈ ctx.A c1 := hsub1 hv0A
            have hne1H : c1 ≠ cH := fun h => hcHU (h ▸ hc1U)
            have hneH0 : cH ≠ c0 := fun h => hcHU (h ▸ hc0U)
            have hsub7 : insert c0 (insert c1 (insert cH ctx.Light)) ⊆
                univ.filter fun c : Fin 7 => v0 ∈ ctx.S c ∨ v0 ∈ ctx.A c :=
              insert_subset (mem_filter.mpr ⟨mem_univ c0, Or.inr hv0A⟩)
                (insert_subset (mem_filter.mpr ⟨mem_univ c1, Or.inr hv0A1⟩)
                  (insert_subset (mem_filter.mpr ⟨mem_univ cH, hA0_covH v0 hv0A⟩) fun cL hcL => by
                    have hWlt := (mem_filter.mp (hLow_eq.symm ▸ hcL)).2
                    refine mem_filter.mpr ⟨mem_univ cL, ?_⟩
                    by_contra hne; push Not at hne
                    have hav := ctx.avail_light_ge2 (ctx.hAsub c0 hv0A) (mem_filter.mp hcL).2 hne.1
                    have hm := ctx.moveH hv0A hne.1 hne.2 (by omega) hw0_ge6 (mem_filter.mp hcL).2; omega))
            have hHnL : cH ∉ ctx.Light := fun h => by have := (mem_filter.mp h).2; have := (mem_filter.mp hcHH).2; omega
            have hc1n : c1 ∉ insert cH ctx.Light := fun h => by
              rcases mem_insert.mp h with rfl | hL; exact hne1H rfl; have := (mem_filter.mp hL).2; have := (mem_filter.mp (hU_H hc1U)).2; omega
            have hc0n : c0 ∉ insert c1 (insert cH ctx.Light) := fun h => by
              rcases mem_insert.mp h with rfl | h2; exact hne10 rfl
              rcases mem_insert.mp h2 with rfl | hL; exact hneH0 rfl; have := (mem_filter.mp hL).2; omega
            have h7le := card_le_card hsub7
            rw [card_insert_of_notMem hc0n, card_insert_of_notMem hc1n, card_insert_of_notMem hHnL,
                hSA_card v0 (ctx.hAsub c0 hv0A)] at h7le
            have hSA := hSA_eq v0 (ctx.hAsub c0 hv0A); have := ctx.deg12 v0
            have hv0_s : v0 = ctx.s := ctx.eq_s_of_d2_12 (ctx.hAsub c0 hv0A) (by split_ifs at hSA <;> omega)
            subst hv0_s; rw [if_pos ctx.hsF] at hSA; omega
          · by_cases hA0_3 : 3 ≤ (ctx.A c0).card
            · have hsub : ctx.A c0 ⊆ ctx.P.filter fun v => ctx.d4 v = 0 := fun v hv =>
                mem_filter.mpr ⟨ctx.hAsub c0 hv, (hA0_W0 v hv).1⟩
              have := hA0_3.trans (card_le_card hsub); omega
            · -- |A c0| = 2: if W c0 = 11 => A c0 ∩ F = empty => s ∈ W0 too => |W0| >= 3!
              -- If W c0 = 12 (w c0 = 10, |A c0| = 2): if s ∉ A c0 => |W0| >= 3!
              -- If s ∈ A c0 (and v2 ∈ A c0.erase s): s ∈ F and s covered by 6 colors => d2 s = 12 (need s = 6),
              -- v2 ∈ W0 (d2 v2 = 10, need v2 = 5), and wait: s ∈ A c0 means s has 6 colors covering it => s ∉ S c for ALL c,
              -- so s ∈ A c for 6 colors (all 4 Light + c0 + cH), so saved U s >= 5 (all 4 Light + cH, since cH ∉ U)!
              -- Plug saved U s >= 5 into master_score on c0 (w c0 = 10): 6 + 5 + 1 = 12 <= 10 + score U c0 s => score U c0 s >= 2!
              -- Meanwhile v2 has score U c0 v2 >= 6 + 4 - 10 = 0... wait: v2 ∈ S cH ∨ A cH!
              -- If v2 ∈ A cH: saved U v2 + Hbonus v2 c0 >= 5 => score U c0 v2 >= 1 => {score s >= 2, score v2 >= 1} => HALL!!
              -- If v2 ∈ S cH: d3 v2 = 1 (used by cH), so v2 ∉ S cL for all 4 Light => v2 ∈ A cL for all 4 Light (saved >= 4),
              -- need v2 = 5 => v2 ∈ A c0 + 4 Light => pastA U c0 v2 = 0 => avail v2 c0 >= 1 => score U c0 v2 >= 1 => HALL!!
              have hA0_2 : (ctx.A c0).card = 2 := by omega
              obtain ⟨v1, hv1A⟩ := card_pos.mp (by omega : 0 < (ctx.A c0).card)
              have hds10 : 10 ≤ ctx.d2 ctx.s := by
                have := ctx.hsmax v1 (ctx.hAsub c0 hv1A); change ctx.d2 v1 ≤ ctx.d2 ctx.s at this
                have := (hA0_W0 v1 hv1A).2; omega
              have hs_d40 : ctx.d4 ctx.s = 0 := by have := ctx.deg12 ctx.s; omega
              by_cases hsA0 : ctx.s ∈ ctx.A c0
              · have hw0_10 : ctx.w c0 = 10 := by
                  by_contra hne10
                  have hw0_9 : ctx.w c0 = 9 := by dsimp only [W] at hW0_11; omega
                  have hge1 : ∀ v ∈ ctx.A c0, 1 ≤ ctx.score U c0 v := fun v hv => by
                    have hms := ctx.master_score hc0U hv; have := hdb v hv; omega
                  have hs_ge2 : 2 ≤ ctx.score U c0 ctx.s := by
                    have hms := ctx.master_score hc0U hsA0; rw [if_pos ctx.hsF] at hms; have := hdb ctx.s hsA0; omega
                  exact hno c0 hc0U (Or.inl fun b => by
                    by_cases h2 : 2 ≤ b
                    · exact (card_le_card (filter_subset _ _)).trans (by omega)
                    · by_cases h1 : b = 1
                      · have hsub : (ctx.A c0).filter (fun v => ctx.score U c0 v ≤ b) ⊆ (ctx.A c0).erase ctx.s := fun v hv =>
                          mem_erase.mpr ⟨fun h => by subst h; have := (mem_filter.mp hv).2; omega, (mem_filter.mp hv).1⟩
                        have hc := card_le_card hsub; rw [card_erase_of_mem hsA0] at hc; omega
                      · have h0 : ((ctx.A c0).filter fun v => ctx.score U c0 v ≤ b).card = 0 := by
                          rw [card_eq_zero, eq_empty_iff_forall_notMem]
                          intro v hv; have := hge1 v (mem_filter.mp hv).1; have := (mem_filter.mp hv).2; omega
                        omega)
                have hW0_12 : ctx.W c0 = 12 := by dsimp only [W]; omega
                -- s ∈ A c0 ∩ F and s covered by 6 colors => d2 s = 12 => d4 s = d3 s = 0 => s ∈ A cL (all 4 Light) AND s ∈ A cH!
                have hneH0 : cH ≠ c0 := fun h => hcHU (h ▸ hc0U)
                have hs_dL3_0 : ctx.d4 ctx.s + ctx.d3 ctx.s = 0 := by
                  have hsub6 : insert c0 (insert cH ctx.Light) ⊆ univ.filter fun c : Fin 7 => ctx.s ∈ ctx.S c ∨ ctx.s ∈ ctx.A c :=
                    insert_subset (mem_filter.mpr ⟨mem_univ c0, Or.inr hsA0⟩)
                      (insert_subset (mem_filter.mpr ⟨mem_univ cH, hA0_covH ctx.s hsA0⟩) fun cL hcL => by
                        have hWlt := (mem_filter.mp (hLow_eq.symm ▸ hcL)).2
                        refine mem_filter.mpr ⟨mem_univ cL, ?_⟩
                        by_contra hne; push Not at hne
                        have hav := ctx.avail_light_ge2 (ctx.hFsub ctx.hsF) (mem_filter.mp hcL).2 hne.1
                        have hm := ctx.moveH hsA0 hne.1 hne.2 (by omega) hw0_ge6 (mem_filter.mp hcL).2; omega)
                  have hHnL : cH ∉ ctx.Light := fun h => by have := (mem_filter.mp h).2; have := (mem_filter.mp hcHH).2; omega
                  have hc0n : c0 ∉ insert cH ctx.Light := fun h => by
                    rcases mem_insert.mp h with rfl | hL; exact hneH0 rfl; have := (mem_filter.mp hL).2; omega
                  have h6le := card_le_card hsub6
                  rw [card_insert_of_notMem hc0n, card_insert_of_notMem hHnL, hSA_card ctx.s (ctx.hFsub ctx.hsF)] at h6le
                  have hSA := hSA_eq ctx.s (ctx.hFsub ctx.hsF); rw [if_pos ctx.hsF] at hSA; omega
                have hs_sav5 : 5 ≤ ctx.saved U ctx.s := by
                  have hsub5 : insert cH ctx.Light ⊆ univ.filter fun c : Fin 7 => c ∉ U ∧ ctx.s ∈ ctx.A c :=
                    insert_subset (mem_filter.mpr ⟨mem_univ cH, hcHU, by
                      rcases hA0_covH ctx.s hsA0 with hS | hA
                      · exfalso; have : 1 ≤ ctx.d4 ctx.s + ctx.d3 ctx.s := by
                          rw [← ctx.card_S_mem_eq_dL3 ctx.s]; exact card_pos.mpr ⟨cH, mem_filter.mpr ⟨mem_univ cH, hS⟩⟩
                        omega
                      · exact hA⟩) fun cL hcL => mem_filter.mpr ⟨mem_univ cL, hLight_out cL hcL, by
                        have hWlt := (mem_filter.mp (hLow_eq.symm ▸ hcL)).2
                        by_contra hnA
                        have hnS : ctx.s ∉ ctx.S cL := fun hS => by
                          have : 1 ≤ ctx.d4 ctx.s + ctx.d3 ctx.s := by
                            rw [← ctx.card_S_mem_eq_dL3 ctx.s]; exact card_pos.mpr ⟨cL, mem_filter.mpr ⟨mem_univ cL, hS⟩⟩
                          omega
                        have hav := ctx.avail_light_ge2 (ctx.hFsub ctx.hsF) (mem_filter.mp hcL).2 hnS
                        have hm := ctx.moveH hsA0 hnS hnA (by omega) hw0_ge6 (mem_filter.mp hcL).2; omega⟩
                  have hHnL : cH ∉ ctx.Light := fun h => by have := (mem_filter.mp h).2; have := (mem_filter.mp hcHH).2; omega
                  have hc := card_le_card hsub5; rw [card_insert_of_notMem hHnL, hL4] at hc; exact hc
                have hs_sc2 : 2 ≤ ctx.score U c0 ctx.s := by
                  have hms := ctx.master_score hc0U hsA0; rw [if_pos ctx.hsF] at hms; omega
                -- Every v ∈ A c0 has 1 <= score U c0 v!
                have hall_sc1 : ∀ v ∈ ctx.A c0, 1 ≤ ctx.score U c0 v := fun v hvA => by
                  by_cases hvs : v = ctx.s
                  · subst hvs; omega
                  · have hvnS_all : ∀ cL ∈ ctx.Light, v ∈ ctx.S cL ∨ v ∈ ctx.A cL := fun cL hcL => by
                      have hWlt := (mem_filter.mp (hLow_eq.symm ▸ hcL)).2
                      by_contra hne; push Not at hne
                      have hav := ctx.avail_light_ge2 (ctx.hAsub c0 hvA) (mem_filter.mp hcL).2 hne.1
                      have hm := ctx.moveH hvA hne.1 hne.2 (by omega) hw0_ge6 (mem_filter.mp hcL).2; omega
                    rcases hA0_covH v hvA with hvSH | hvAH
                    · -- v ∈ S cH, d4 v = 0, d2 v >= 10, v ≠ s => d2 v = 10, d3 v = 1 (used by cH!), so v ∈ A cL for all 4 Light!
                      -- Thus saved U v >= 4, need v <= 5 => pastA U c0 v = 0 => score U c0 v = avail >= 1!
                      have hdv10 : ctx.d2 v = 10 := by
                        have := (hA0_W0 v hvA).2; have := ctx.deg12 v
                        have hne12 : ctx.d2 v ≠ 12 := fun h => hvs (ctx.eq_s_of_d2_12 (ctx.hAsub c0 hvA) h)
                        omega
                      have hd3_1 : ctx.d3 v = 1 := by have := ctx.deg12 v; have := (hA0_W0 v hvA).1; omega
                      have hv_sav4 : 4 ≤ ctx.saved U v := by
                        have hsub4 : ctx.Light ⊆ univ.filter fun c : Fin 7 => c ∉ U ∧ v ∈ ctx.A c := fun cL hcL =>
                          mem_filter.mpr ⟨mem_univ cL, hLight_out cL hcL, by
                            rcases hvnS_all cL hcL with hS | hA
                            · exfalso
                              have hne : cL ≠ cH := fun h => by subst h; have := (mem_filter.mp hcL).2; have := (mem_filter.mp hcHH).2; omega
                              have h2le : 2 ≤ (univ.filter fun c : Fin 7 => v ∈ ctx.S c).card := by
                                have hsub : ({cL, cH} : Finset (Fin 7)) ⊆ univ.filter fun c => v ∈ ctx.S c :=
                                  insert_subset (mem_filter.mpr ⟨mem_univ cL, hS⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ cH, hvSH⟩))
                                exact (by rw [card_pair hne] : 2 ≤ ({cL, cH} : Finset (Fin 7)).card).trans (card_le_card hsub)
                              rw [ctx.card_S_mem_eq_dL3 v] at h2le; have := (hA0_W0 v hvA).1; omega
                            · exact hA⟩
                        exact (by omega : 4 ≤ ctx.Light.card).trans (card_le_card hsub4)
                      have hnd_le5 : ctx.need v ≤ 5 := by
                        have hnd := ctx.hneed_def v; rw [if_pos (ctx.hAsub c0 hvA)] at hnd
                        change ctx.need v = if v ∈ ctx.F then ctx.d2 v - 6 else ctx.d2 v - 5 at hnd
                        split_ifs at hnd <;> omega
                      have hps := ctx.pastA_add_saved hc0U hvA
                      have hloss := ctx.loss_eq_pastA U c0 v
                      have hav1 := (ctx.hAval c0 v hvA).2; change 1 ≤ ctx.avail v c0 at hav1
                      dsimp only [score]; rw [hloss]; omega
                    · -- v ∈ A cH (cH ∉ U) => Hbonus v c0 + saved U v >= 5 => score U c0 v >= 1!
                      have h5 : 5 ≤ ctx.Hbonus v c0 + ctx.saved U v := by
                        have h1 : (ctx.Light.filter fun cL => v ∈ ctx.S cL).card ≤ ctx.Hbonus v c0 := by
                          have hsub : ctx.Light.filter (fun cL => v ∈ ctx.S cL) ⊆
                              univ.filter fun c' : Fin 7 => c' ≠ c0 ∧ v ∈ ctx.S c' ∧
                                (ctx.w c' ≤ 4 ∨ ∃ A : ↑ctx.L3, ctx.c3 A = c' ∧ v ∈ A.1 ∧ ctx.w c0 + A.1.card < ctx.w c') := fun cL hcL =>
                            mem_filter.mpr ⟨mem_univ cL, fun h => by subst h; have := (mem_filter.mp (mem_filter.mp hcL).1).2; omega,
                              (mem_filter.mp hcL).2, Or.inl (mem_filter.mp (mem_filter.mp hcL).1).2⟩
                          exact (card_le_card hsub).trans (ctx.Hbonus_ge_light_and_heavy v c0)
                        have h2 : (ctx.Light.filter fun cL => v ∈ ctx.A cL).card + 1 ≤ ctx.saved U v := by
                          have hsub : insert cH (ctx.Light.filter fun cL => v ∈ ctx.A cL) ⊆
                              univ.filter fun c' : Fin 7 => c' ∉ U ∧ v ∈ ctx.A c' :=
                            insert_subset (mem_filter.mpr ⟨mem_univ cH, hcHU, hvAH⟩) fun cL hcL =>
                              mem_filter.mpr ⟨mem_univ cL, hLight_out cL (mem_filter.mp hcL).1, (mem_filter.mp hcL).2⟩
                          have hnot : cH ∉ ctx.Light.filter fun cL => v ∈ ctx.A cL := fun h => by
                            have := (mem_filter.mp (mem_filter.mp h).1).2; have := (mem_filter.mp hcHH).2; omega
                          have hc := card_le_card hsub; rw [card_insert_of_notMem hnot] at hc; exact hc
                        have hcov : ctx.Light ⊆ (ctx.Light.filter fun cL => v ∈ ctx.S cL) ∪ (ctx.Light.filter fun cL => v ∈ ctx.A cL) :=
                          fun cL hcL => by rcases hvnS_all cL hcL with hS | hA; exact mem_union_left _ (mem_filter.mpr ⟨hcL, hS⟩); exact mem_union_right _ (mem_filter.mpr ⟨hcL, hA⟩)
                        have := (card_le_card hcov).trans (card_union_le _ _); omega
                      have hms := ctx.master_score hc0U hvA; omega
                exact hno c0 hc0U (Or.inl fun b => by
                  by_cases hbr : 2 ≤ b
                  · exact (card_le_card (filter_subset _ _)).trans (by omega)
                  · by_cases hb0 : b = 0
                    · have h0 : ((ctx.A c0).filter fun v => ctx.score U c0 v ≤ b).card = 0 := by
                        rw [card_eq_zero, eq_empty_iff_forall_notMem]
                        intro v hv; have := hall_sc1 v (mem_filter.mp hv).1; have := (mem_filter.mp hv).2; omega
                      omega
                    · have hsub : (ctx.A c0).filter (fun v => ctx.score U c0 v ≤ b) ⊆ (ctx.A c0).erase ctx.s := fun v hv =>
                        mem_erase.mpr ⟨fun h => by subst h; have := (mem_filter.mp hv).2; omega, (mem_filter.mp hv).1⟩
                      have hc := card_le_card hsub; rw [card_erase_of_mem hsA0] at hc; omega)
              · have hsub : insert ctx.s (ctx.A c0) ⊆ ctx.P.filter fun v => ctx.d4 v = 0 :=
                  insert_subset (mem_filter.mpr ⟨ctx.hFsub ctx.hsF, hs_d40⟩) fun v hv =>
                    mem_filter.mpr ⟨ctx.hAsub c0 hv, (hA0_W0 v hv).1⟩
                have hc := card_le_card hsub; rw [card_insert_of_notMem hsA0] at hc; omega
        -- Now EVERY cH ∈ Heavy has 10 <= W cH (and W c0 >= 11), so sum_H W >= 31!
        have hsum_H_ge31 : 31 ≤ ∑ cH ∈ ctx.Heavy, ctx.W cH := by
          rw [← add_sum_erase ctx.Heavy ctx.W hc0H]
          have her : 20 ≤ ∑ cH ∈ ctx.Heavy.erase c0, ctx.W cH := by
            calc 20 = 2 * 10 := by norm_num
              _ = (ctx.Heavy.erase c0).card * 10 := by rw [card_erase_of_mem hc0H, hH3]
              _ = ∑ _cH ∈ ctx.Heavy.erase c0, 10 := by simp
              _ ≤ _ := sum_le_sum fun cH hcH => hAllH_ge10 cH (mem_of_mem_erase hcH)
          omega
        -- Also every Light cL has W cL <= 8! (If W cL >= 9, |A cL| >= 5, so other 3 Light have W >= 5 => sum_L W >= 24 => 31+24 = 55 > 52!)
        have hAllL_le8 : ∀ cL ∈ ctx.Light, ctx.W cL ≤ 8 := fun cL hcL => by
          by_contra h9
          have hAcL5 : 5 ≤ (ctx.A cL).card := by have := (mem_filter.mp hcL).2; dsimp only [W] at h9; omega
          have hother5 : ∀ cL' ∈ ctx.Light.erase cL, 5 ≤ ctx.W cL' := fun cL' hcL' => by
            by_cases h8 : 8 ≤ ctx.W cL'
            · omega
            · have hsub : ctx.A cL ⊆ ctx.S cL' ∪ ctx.A cL' := fun v hvA => by
                by_cases hvS : v ∈ ctx.S cL'
                · exact mem_union_left _ hvS
                · by_cases hvAL : v ∈ ctx.A cL'
                  · exact mem_union_right _ hvAL
                  · exfalso
                    have hav := ctx.avail_light_ge2 (ctx.hAsub cL hvA) (mem_filter.mp (mem_of_mem_erase hcL')).2 hvS
                    have hm := ctx.move1 hvA hvS hvAL (by omega); omega
              have hle := (card_le_card hsub).trans (card_union_le (ctx.S cL') (ctx.A cL'))
              rw [← ctx.hw_def cL'] at hle; exact hAcL5.trans hle
          have hsumL24 : 24 ≤ ∑ x ∈ ctx.Light, ctx.W x := by
            rw [← add_sum_erase ctx.Light ctx.W hcL]
            have her : 15 ≤ ∑ x ∈ ctx.Light.erase cL, ctx.W x := by
              calc 15 = (ctx.Light.erase cL).card * 5 := by rw [card_erase_of_mem hcL, hL4]
                _ = ∑ _x ∈ ctx.Light.erase cL, 5 := by simp
                _ ≤ _ := sum_le_sum hother5
            omega
          omega
        -- Let T := Heavy.biUnion A! Every v ∈ T is covered by all 4 Light colors + >= 1 Heavy color => 5 <= d4+d3+need!
        let T := ctx.Heavy.biUnion ctx.A
        have hTP : T ⊆ ctx.P := biUnion_subset.mpr fun cH _ => ctx.hAsub cH
        have hT_SA : ∀ v ∈ T, 4 + (ctx.Heavy.filter fun cH => v ∈ ctx.A cH).card ≤ ctx.d4 v + ctx.d3 v + ctx.need v := fun v hvT => by
          obtain ⟨cH, hcHH, hvAH⟩ := mem_biUnion.mp hvT
          have hsub : ctx.Light ∪ (ctx.Heavy.filter fun c => v ∈ ctx.A c) ⊆
              univ.filter fun c : Fin 7 => v ∈ ctx.S c ∨ v ∈ ctx.A c :=
            union_subset
              (fun cL hcL => mem_filter.mpr ⟨mem_univ cL, hv_Light_cov cH hcHH (hAllH_ge10 cH hcHH) v hvAH cL hcL (by have := hAllL_le8 cL hcL; omega)⟩)
              (fun c hc => mem_filter.mpr ⟨mem_univ c, Or.inr (mem_filter.mp hc).2⟩)
          have hd : Disjoint ctx.Light (ctx.Heavy.filter fun c => v ∈ ctx.A c) :=
            disjoint_left.mpr fun c h1 h2 => disjoint_left.mp hdLH h1 (mem_filter.mp h2).1
          have hc := card_le_card hsub
          rw [card_union_of_disjoint hd, hSA_card v (hTP hvT), hL4] at hc; exact hc
        -- By no_four_SA_ge5: T.card <= 3!
        have hT_le3 : T.card ≤ 3 := by
          by_contra h4
          exact ctx.no_four_SA_ge5 hP4 hTP (by omega) fun v hvT => by
            obtain ⟨cH, hcHH, hvAH⟩ := mem_biUnion.mp hvT
            have h1 : 1 ≤ (ctx.Heavy.filter fun c => v ∈ ctx.A c).card := card_pos.mpr ⟨cH, mem_filter.mpr ⟨hcHH, hvAH⟩⟩
            have := hT_SA v hvT; omega
        -- Every v ∈ T has HeavyA(v) <= 2 (if = 3, 7 colors cover v => d2 = 12 => v = s ∈ F, impossible!)
        have hT_HA_le2 : ∀ v ∈ T, (ctx.Heavy.filter fun cH => v ∈ ctx.A cH).card ≤ 2 := fun v hvT => by
          by_contra h3
          have h7 := hT_SA v hvT; have hSA := hSA_eq v (hTP hvT); have := ctx.deg12 v
          have hvs : v = ctx.s := ctx.eq_s_of_d2_12 (hTP hvT) (by split_ifs at hSA <;> omega)
          subst hvs; rw [if_pos ctx.hsF] at hSA; omega
        -- Sum HeavyA(v) over T equals sum_H |A| = sum_H W - H_sum >= 31 - (21 + a_H) = 10 - a_H >= 5!
        have hsum_HA_eq : ∑ v ∈ T, (ctx.Heavy.filter fun cH => v ∈ ctx.A cH).card = ∑ cH ∈ ctx.Heavy, (ctx.A cH).card := by
          calc ∑ v ∈ T, (ctx.Heavy.filter fun cH => v ∈ ctx.A cH).card
              = ∑ v ∈ T, ∑ cH ∈ ctx.Heavy, (if v ∈ ctx.A cH then 1 else 0) := sum_congr rfl fun v _ => by rw [sum_boole, Nat.cast_id]
            _ = ∑ cH ∈ ctx.Heavy, ∑ v ∈ T, (if v ∈ ctx.A cH then 1 else 0) := sum_comm
            _ = _ := sum_congr rfl fun cH hcHH => by
                rw [sum_boole, Nat.cast_id]; congr 1; ext v; simp only [mem_filter]
                exact ⟨fun h => h.2, fun hv => ⟨mem_biUnion.mpr ⟨cH, hcHH, hv⟩, hv⟩⟩
        have haH_le5 : ∑ cH ∈ ctx.Heavy, ctx.a cH ≤ 5 := by
          rw [← ctx.hsum_a]; exact sum_le_sum_of_subset (subset_univ _)
        have hHA_ge5 : 5 ≤ ∑ v ∈ T, (ctx.Heavy.filter fun cH => v ∈ ctx.A cH).card := by omega
        -- Every v ∈ T with HeavyA(v) = 2 has d4 v = 0 (v ∈ W0)!
        let T2 := T.filter fun v => (ctx.Heavy.filter fun cH => v ∈ ctx.A cH).card = 2
        have hT2_W0 : T2 ⊆ ctx.P.filter fun v => ctx.d4 v = 0 := fun v hv => by
          have hvT := (mem_filter.mp hv).1; have h2 := (mem_filter.mp hv).2
          have h6 := hT_SA v hvT; have hSA := hSA_eq v (hTP hvT)
          exact mem_filter.mpr ⟨hTP hvT, by split_ifs at hSA <;> omega⟩
        -- Count: sum_T HeavyA <= 2 * T2.card + 1 * (T.card - T2.card) = T.card + T2.card!
        have hsum_le_TT2 : ∑ v ∈ T, (ctx.Heavy.filter fun cH => v ∈ ctx.A cH).card ≤ T.card + T2.card := by
          have hsp : ∑ v ∈ T, (ctx.Heavy.filter fun cH => v ∈ ctx.A cH).card =
              ∑ v ∈ T2, (ctx.Heavy.filter fun cH => v ∈ ctx.A cH).card +
              ∑ v ∈ T \ T2, (ctx.Heavy.filter fun cH => v ∈ ctx.A cH).card := by
            conv_lhs => rw [← union_sdiff_of_subset (filter_subset (fun v => (ctx.Heavy.filter fun cH => v ∈ ctx.A cH).card = 2) T)]
            exact sum_union disjoint_sdiff_self_right
          have h1 : ∑ v ∈ T2, (ctx.Heavy.filter fun cH => v ∈ ctx.A cH).card ≤ 2 * T2.card := by
            calc _ ≤ ∑ _v ∈ T2, 2 := sum_le_sum fun v hv => by have := (mem_filter.mp hv).2; omega
              _ = _ := by simp [mul_comm]
          have h2 : ∑ v ∈ T \ T2, (ctx.Heavy.filter fun cH => v ∈ ctx.A cH).card ≤ (T \ T2).card := by
            calc _ ≤ ∑ _v ∈ T \ T2, 1 := sum_le_sum fun v hv => by
                  have hvT := (mem_sdiff.mp hv).1; have hne2 : (ctx.Heavy.filter fun cH => v ∈ ctx.A cH).card ≠ 2 :=
                    fun h => (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨hvT, h⟩)
                  have := hT_HA_le2 v hvT; omega
              _ = _ := by simp
          have hcs : (T \ T2).card = T.card - T2.card := card_sdiff_of_subset (filter_subset _ _)
          rw [hcs] at h2
          have hT2le : T2.card ≤ T.card := card_le_card (filter_subset _ _)
          omega
        -- So T2.card >= sum_HA - T.card >= 5 - 3 = 2!
        have hW0_2 := ctx.two_W0P_add_P_le9
        have hW0_ge_T2 : T2.card ≤ (ctx.P.filter fun v => ctx.d4 v = 0).card := card_le_card hT2_W0
        -- If a_H <= 4 => sum_HA >= 6 => T2.card >= 3 => |W0| >= 3, impossible!
        -- If a_H = 5 => TWO Heavy colors have a = 2 (|{a=2}| >= 2), while |W0| >= 2, |W1| >= 2 (P >= 4) => 3*2 + 2 + 2 = 10 > 9!
        have haH5 : ∑ cH ∈ ctx.Heavy, ctx.a cH = 5 := by omega
        have ha2_ge2 : 2 ≤ (univ.filter fun c : Fin 7 => ctx.a c = 2).card := by
          have h1 : ∑ cH ∈ ctx.Heavy, ctx.a cH ≤ 2 * (ctx.Heavy.filter fun c => ctx.a c = 2).card +
              (ctx.Heavy \ (ctx.Heavy.filter fun c => ctx.a c = 2)).card := by
            have hsp : ∑ cH ∈ ctx.Heavy, ctx.a cH =
                ∑ cH ∈ ctx.Heavy.filter (fun c => ctx.a c = 2), ctx.a cH +
                ∑ cH ∈ ctx.Heavy \ (ctx.Heavy.filter fun c => ctx.a c = 2), ctx.a cH := by
              conv_lhs => rw [← union_sdiff_of_subset (filter_subset (fun c => ctx.a c = 2) ctx.Heavy)]
              exact sum_union disjoint_sdiff_self_right
            have ha : ∑ cH ∈ ctx.Heavy.filter (fun c => ctx.a c = 2), ctx.a cH ≤ 2 * (ctx.Heavy.filter fun c => ctx.a c = 2).card := by
              calc _ ≤ ∑ _cH ∈ ctx.Heavy.filter (fun c => ctx.a c = 2), 2 := sum_le_sum fun c hc => by have := (mem_filter.mp hc).2; omega
                _ = _ := by simp [mul_comm]
            have hb : ∑ cH ∈ ctx.Heavy \ (ctx.Heavy.filter fun c => ctx.a c = 2), ctx.a cH ≤ (ctx.Heavy \ (ctx.Heavy.filter fun c => ctx.a c = 2)).card := by
              calc _ ≤ ∑ _cH ∈ ctx.Heavy \ (ctx.Heavy.filter fun c => ctx.a c = 2), 1 := sum_le_sum fun c hc => by
                    have hcH := (mem_sdiff.mp hc).1; have hne2 : ctx.a c ≠ 2 := fun h => (mem_sdiff.mp hc).2 (mem_filter.mpr ⟨hcH, h⟩)
                    have := ctx.ha_le2 c; omega
                _ = _ := by simp
            omega
          rw [card_sdiff_of_subset (filter_subset _ _), hH3] at h1
          have hle3 : (ctx.Heavy.filter fun c => ctx.a c = 2).card ≤ 3 := (card_le_card (filter_subset _ _)).trans (by omega)
          have hsub : ctx.Heavy.filter (fun c => ctx.a c = 2) ⊆ univ.filter fun c => ctx.a c = 2 :=
            fun c hc => mem_filter.mpr ⟨mem_univ c, (mem_filter.mp hc).2⟩
          exact (by omega : 2 ≤ (ctx.Heavy.filter fun c => ctx.a c = 2).card).trans (card_le_card hsub)
        have h9 := ctx.W0W1_a2_le9
        have hW0_univ : (ctx.P.filter fun v => ctx.d4 v = 0).card ≤ (univ.filter fun v : Fin 13 => ctx.d4 v = 0).card :=
          card_le_card fun v hv => mem_filter.mpr ⟨mem_univ v, (mem_filter.mp hv).2⟩
        have hW1_univ : (ctx.P.filter fun v => ctx.d4 v = 1).card ≤ (univ.filter fun v : Fin 13 => ctx.d4 v = 1).card :=
          card_le_card fun v hv => mem_filter.mpr ⟨mem_univ v, (mem_filter.mp hv).2⟩
        have hP_sp : (ctx.P.filter fun v => ctx.d4 v = 0).card + (ctx.P.filter fun v => ctx.d4 v = 1).card = ctx.P.card := by
          have hu : (ctx.P.filter fun v => ctx.d4 v = 0) ∪ (ctx.P.filter fun v => ctx.d4 v = 1) = ctx.P := by
            ext v; simp only [mem_union, mem_filter]; constructor
            · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
            · intro hv; have := ctx.P_q_le3 hv; by_cases h0 : ctx.d4 v = 0; exact Or.inl ⟨hv, h0⟩; exact Or.inr ⟨hv, by omega⟩
          have hd : Disjoint (ctx.P.filter fun v => ctx.d4 v = 0) (ctx.P.filter fun v => ctx.d4 v = 1) :=
            disjoint_left.mpr fun v h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
          rw [← card_union_of_disjoint hd, hu]
        omega
    -- Case 3: Heavy.card = 4, Light.card = 3! Every c ∈ Heavy has a+b=2, w = 6+a <= 8!
    · have hH4 : ctx.Heavy.card = 4 := by omega
      have hL3 : ctx.Light.card = 3 := by omega
      obtain ⟨hHsum, haH2, hHchar⟩ := hH4_f hH4
      have hU_ge_W0_4 : ∀ c ∈ U, ctx.W c0 ≤ ctx.W c := fun c hcU =>
        hc0_min c (mem_filter.mpr ⟨hcU, by have := (hHchar c (hU_H hcU)).2.2; omega⟩)
      have hW0_2 := ctx.two_W0P_add_P_le9
      -- Split on Low.card ∈ {0, 1, 2, 3}!
      by_cases hLow_le1 : Low.card ≤ 1
      · exact ctx.peel_U_sub_heavy_H4_Low01 hUsub hUne hP4 hno hU_H hH4 hL3 hP6 hF2 hsum52
          huLH hdLH hsum_all hsum_H_sp hLight_out hSA_eq hSA_card hU_ge2_of_A1 hHA_ge2 hall8
          hc0U hc0H hw0_ge6 hW0_ge8 hA0_pos hU_ge_W0_4 hHsum haH2 hHchar hdb hLow_add htight_of_Low hsumL_of_Rem hLow_le1
      · exact ctx.peel_U_sub_heavy_H4_Low23 hUsub hUne hP4 hno hU_H hH4 hL3 hP6 hF2 hsum52
          huLH hdLH hsum_all hsum_H_sp hLight_out hSA_eq hSA_card hU_ge2_of_A1 hHA_ge2 hall8
          hc0U hc0H hw0_ge6 hW0_ge8 hA0_pos hU_ge_W0_4 hHsum haH2 hHchar hdb hLow_add htight_of_Low hsumL_of_Rem (by change 2 ≤ Low.card; omega)

end CtxH2
end E19L1H1H2_H2
end

open Finset E19H43Core E19L1H1Core E19L1H1H2 E19L1H1H2_H2 in
set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  rcases hbranch with ⟨hP4, hUH | ⟨hULne, hall9⟩⟩
  · exact ctx.peel_U_sub_heavy hUsub hUne hP4 hno' hUH
  · exact ctx.peel_WL_ge9 hUsub hP4 hno' hULne hall9
