import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1

/-!
# Proof of `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H4.R1.H3.R1.H3.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3`

Closes `4 <= |P| <= 5, WL = 8 (K0)` peeling branch for `n = 13, n_4 = 5, n_3 = 6`.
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
-- Section 9: peel_WL_eq8_K0 for P.card <= 5 (n3 = 6, 4 <= P.card <= 5)
-- ============================================================================
set_option maxHeartbeats 1600000 in
lemma peel_WL_eq8_K0_Ple5 (ctx : CtxH2) {U : Finset (Fin 7)} (hUsub : U ⊆ ctx.Active)
    (hP4 : 4 ≤ ctx.P.card) (hP5le : ctx.P.card ≤ 5)
    (hno : ∀ c ∈ U, ¬ ctx.CanLast U c) (hall8L : ∀ c ∈ U ∩ ctx.Light, 8 ≤ ctx.W c)
    {c0 : Fin 7} (hc0U : c0 ∈ U) (hc0L : c0 ∈ ctx.Light) (hW0_8 : ctx.W c0 = 8)
    (hK0 : ∀ c ∈ ctx.Light, c ∉ U → 7 ≤ ctx.W c) : False := by
  have hw0_4 : ctx.w c0 ≤ 4 := (mem_filter.mp hc0L).2
  have hA0_ge4 : 4 ≤ (ctx.A c0).card := by dsimp only [W] at hW0_8; omega
  have hF2 : 2 ≤ ctx.F.card := ctx.hF_ge2 hP4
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
  let UL := U ∩ ctx.Light
  have hUL_sub : UL ⊆ ctx.Light := inter_subset_right
  have hUL_pos : 1 ≤ UL.card := card_pos.mpr ⟨c0, mem_inter.mpr ⟨hc0U, hc0L⟩⟩
  have hsumL_lb : 7 * ctx.Light.card + UL.card ≤ ∑ cL ∈ ctx.Light, ctx.W cL := by
    have hsp : ∑ cL ∈ ctx.Light, ctx.W cL = ∑ cL ∈ UL, ctx.W cL + ∑ cL ∈ ctx.Light \ UL, ctx.W cL := by
      conv_lhs => rw [← union_sdiff_of_subset hUL_sub]
      exact sum_union disjoint_sdiff_self_right
    have h1 : 8 * UL.card ≤ ∑ cL ∈ UL, ctx.W cL := by
      calc _ = ∑ _cL ∈ UL, 8 := by simp [mul_comm]
        _ ≤ _ := sum_le_sum fun c hc => hall8L c hc
    have h2 : 7 * (ctx.Light \ UL).card ≤ ∑ cL ∈ ctx.Light \ UL, ctx.W cL := by
      calc _ = ∑ _cL ∈ ctx.Light \ UL, 7 := by simp [mul_comm]
        _ ≤ _ := sum_le_sum fun c hc => hK0 c (mem_sdiff.mp hc).1 fun hU => (mem_sdiff.mp hc).2 (mem_inter.mpr ⟨hU, (mem_sdiff.mp hc).1⟩)
    have hcs : (ctx.Light \ UL).card = ctx.Light.card - UL.card := card_sdiff_of_subset hUL_sub
    have hle : UL.card ≤ ctx.Light.card := card_le_card hUL_sub
    omega
  have hsum52 : ∑ c : Fin 7, ctx.W c ≤ 52 := ctx.sumW_le52_of_P4 hP4
  -- Reusable Hall kill on any cL ∈ U with W cL = 8 if ∃ v1 ≠ v2 in A cL with score(v1) >= |A cL| and score(v2) >= |A cL| - 1!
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
  -- Helper: if ∃ cL ∈ Light \ UL (so cL ∉ U ∧ W cL >= 7) AND P = 4 => Hall on c0!
  have hno_outL_P4 : ctx.P.card = 4 → (ctx.Light \ UL).Nonempty → False := fun hP4eq ⟨cL, hcL⟩ => by
    have hcLm := (mem_sdiff.mp hcL).1
    have hcLU : cL ∉ U := fun hU => (mem_sdiff.mp hcL).2 (mem_inter.mpr ⟨hU, hcLm⟩)
    have hWL7 := hK0 cL hcLm hcLU
    have hAL3 : 3 ≤ (ctx.A cL).card := by have := (mem_filter.mp hcLm).2; dsimp only [W] at hWL7; omega
    have hA0_eqP : ctx.A c0 = ctx.P := eq_of_subset_of_card_le (ctx.hAsub c0) (by omega)
    have hLF_ne : (ctx.A cL ∩ ctx.F).Nonempty := by
      have hu := card_union_add_card_inter (ctx.A cL) ctx.F
      have hle := card_le_card (union_subset (ctx.hAsub cL) ctx.hFsub)
      exact card_pos.mp (by omega)
    obtain ⟨f1, hf1⟩ := hLF_ne
    have hf1L := (mem_inter.mp hf1).1; have hf1F := (mem_inter.mp hf1).2
    obtain ⟨f2, hf2⟩ := card_pos.mp (by rw [card_erase_of_mem hf1F]; omega : 0 < (ctx.F.erase f1).card)
    have hne21 : f2 ≠ f1 := (mem_erase.mp hf2).1; have hf2F := mem_of_mem_erase hf2
    have hsav1 : 1 ≤ ctx.saved U f1 := card_pos.mpr ⟨cL, mem_filter.mpr ⟨mem_univ cL, hcLU, hf1L⟩⟩
    have hsc1 : (ctx.A c0).card ≤ ctx.score U c0 f1 := by
      have hms := ctx.master_score hc0U (hA0_eqP.symm ▸ ctx.hFsub hf1F); rw [if_pos hf1F] at hms; dsimp only [W] at hW0_8; omega
    have hsc2 : (ctx.A c0).card - 1 ≤ ctx.score U c0 f2 := by
      have hms := ctx.master_score hc0U (hA0_eqP.symm ▸ ctx.hFsub hf2F); rw [if_pos hf2F] at hms; dsimp only [W] at hW0_8; omega
    exact hno_W8_2good c0 hc0U hW0_8 f1 (hA0_eqP.symm ▸ ctx.hFsub hf1F) f2 (hA0_eqP.symm ▸ ctx.hFsub hf2F) hne21.symm hsc1 hsc2
  -- Helper: if 2 <= (Light \ UL).card AND P = 5 => Hall on c0!
  have hno_two_outL_P5 : ctx.P.card = 5 → 2 ≤ (ctx.Light \ UL).card → False := fun hP5eq h2out => by
    obtain ⟨cL1, hcL1, cL2, hcL2, hne12⟩ := one_lt_card.mp (by omega : 1 < (ctx.Light \ UL).card)
    have hcL1m := (mem_sdiff.mp hcL1).1; have hcL2m := (mem_sdiff.mp hcL2).1
    have hcL1U : cL1 ∉ U := fun hU => (mem_sdiff.mp hcL1).2 (mem_inter.mpr ⟨hU, hcL1m⟩)
    have hcL2U : cL2 ∉ U := fun hU => (mem_sdiff.mp hcL2).2 (mem_inter.mpr ⟨hU, hcL2m⟩)
    have hAL1_3 : 3 ≤ (ctx.A cL1).card := by have hW1 := hK0 cL1 hcL1m hcL1U; have := (mem_filter.mp hcL1m).2; dsimp only [W] at hW1; omega
    have hAL2_3 : 3 ≤ (ctx.A cL2).card := by have hW2 := hK0 cL2 hcL2m hcL2U; have := (mem_filter.mp hcL2m).2; dsimp only [W] at hW2; omega
    let sL (v : Fin 13) : ℕ := ({cL1, cL2} : Finset (Fin 7)).filter (fun cL => v ∈ ctx.A cL) |>.card
    have hsL_le_sav : ∀ v : Fin 13, sL v ≤ ctx.saved U v := fun v =>
      card_le_card fun c hc => by
        have hcM := (mem_filter.mp hc).1; have hvA := (mem_filter.mp hc).2
        rcases mem_insert.mp hcM with hEq | h'
        · rw [hEq] at hvA ⊢; exact mem_filter.mpr ⟨mem_univ cL1, hcL1U, hvA⟩
        · rw [mem_singleton.mp h'] at hvA ⊢; exact mem_filter.mpr ⟨mem_univ cL2, hcL2U, hvA⟩
    have hsL_le2 : ∀ v : Fin 13, sL v ≤ 2 := fun v => (card_le_card (filter_subset _ _)).trans (by rw [card_pair hne12])
    have hsum_sL : (ctx.A c0 ∩ ctx.A cL1).card + (ctx.A c0 ∩ ctx.A cL2).card = ∑ v ∈ ctx.A c0, sL v := by
      symm
      calc ∑ v ∈ ctx.A c0, sL v
          = ∑ v ∈ ctx.A c0, ∑ cL ∈ ({cL1, cL2} : Finset (Fin 7)), if v ∈ ctx.A cL then 1 else 0 :=
            sum_congr rfl fun _ _ => by rw [sum_boole, Nat.cast_id]
        _ = ∑ cL ∈ ({cL1, cL2} : Finset (Fin 7)), ∑ v ∈ ctx.A c0, if v ∈ ctx.A cL then 1 else 0 := sum_comm
        _ = (ctx.A c0 ∩ ctx.A cL1).card + (ctx.A c0 ∩ ctx.A cL2).card := by
            rw [sum_pair hne12]
            congr 1 <;> rw [sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter]
    have h1_ge : (ctx.A c0).card - 2 ≤ (ctx.A c0 ∩ ctx.A cL1).card := by
      have hu := card_union_add_card_inter (ctx.A c0) (ctx.A cL1)
      have hle := card_le_card (union_subset (ctx.hAsub c0) (ctx.hAsub cL1)); omega
    have h2_ge : (ctx.A c0).card - 2 ≤ (ctx.A c0 ∩ ctx.A cL2).card := by
      have hu := card_union_add_card_inter (ctx.A c0) (ctx.A cL2)
      have hle := card_le_card (union_subset (ctx.hAsub c0) (ctx.hAsub cL2)); omega
    have hsum_ge : 2 * ((ctx.A c0).card - 2) ≤ ∑ v ∈ ctx.A c0, sL v := by omega
    by_cases hAF2 : 2 ≤ (ctx.A c0 ∩ ctx.F).card
    · by_cases hexF : ∃ f ∈ ctx.A c0 ∩ ctx.F, 1 ≤ sL f
      · obtain ⟨f1, hf1, hs1⟩ := hexF
        have hf1A := (mem_inter.mp hf1).1; have hf1F := (mem_inter.mp hf1).2
        obtain ⟨f2, hf2⟩ := card_pos.mp (by rw [card_erase_of_mem hf1]; omega : 0 < ((ctx.A c0 ∩ ctx.F).erase f1).card)
        have hne21 : f2 ≠ f1 := (mem_erase.mp hf2).1
        have hf2A := (mem_inter.mp (mem_of_mem_erase hf2)).1; have hf2F := (mem_inter.mp (mem_of_mem_erase hf2)).2
        have hsc1 : (ctx.A c0).card ≤ ctx.score U c0 f1 := by
          have hms := ctx.master_score hc0U hf1A; rw [if_pos hf1F] at hms; have := hsL_le_sav f1; dsimp only [W] at hW0_8; omega
        have hsc2 : (ctx.A c0).card - 1 ≤ ctx.score U c0 f2 := by
          have hms := ctx.master_score hc0U hf2A; rw [if_pos hf2F] at hms; dsimp only [W] at hW0_8; omega
        exact hno_W8_2good c0 hc0U hW0_8 f1 hf1A f2 hf2A hne21.symm hsc1 hsc2
      · push Not at hexF
        have hsp : ∑ v ∈ ctx.A c0, sL v = ∑ v ∈ ctx.A c0 ∩ ctx.F, sL v + ∑ v ∈ ctx.A c0 \ ctx.F, sL v := by
          conv_lhs => rw [← union_sdiff_of_subset (inter_subset_left (s₁ := ctx.A c0) (s₂ := ctx.F))]
          have hEq : ctx.A c0 \ (ctx.A c0 ∩ ctx.F) = ctx.A c0 \ ctx.F := by ext v; simp only [mem_sdiff, mem_inter]; tauto
          rw [sum_union disjoint_sdiff_self_right, hEq]
        have hF0 : ∑ v ∈ ctx.A c0 ∩ ctx.F, sL v = 0 := sum_eq_zero fun v hv => by have := hexF v hv; omega
        have hsd_card : (ctx.A c0 \ ctx.F).card = (ctx.A c0).card - (ctx.A c0 ∩ ctx.F).card := by
          have := card_sdiff_add_card_inter (ctx.A c0) ctx.F; omega
        -- At least one v1 ∈ A c0 \ F has sL v1 = 2 (score >= |A c0|), and f1 ∈ A c0 ∩ F has score >= |A c0| - 1!
        have hex2 : ∃ v1 ∈ ctx.A c0 \ ctx.F, 2 ≤ sL v1 := by
          by_contra hnone; push Not at hnone
          have hle1 : ∑ v ∈ ctx.A c0 \ ctx.F, sL v ≤ (ctx.A c0 \ ctx.F).card := by
            calc _ ≤ ∑ _v ∈ ctx.A c0 \ ctx.F, 1 := sum_le_sum fun v hv => by have := hnone v hv; omega
              _ = _ := by simp
          omega
        obtain ⟨v1, hv1, hs2⟩ := hex2
        have hv1A := (mem_sdiff.mp hv1).1; have hv1nF := (mem_sdiff.mp hv1).2
        obtain ⟨f1, hf1⟩ := card_pos.mp (by omega : 0 < (ctx.A c0 ∩ ctx.F).card)
        have hf1A := (mem_inter.mp hf1).1; have hf1F := (mem_inter.mp hf1).2
        have hsc1 : (ctx.A c0).card ≤ ctx.score U c0 v1 := by
          have hms := ctx.master_score hc0U hv1A; have := hsL_le_sav v1; dsimp only [W] at hW0_8; omega
        have hsc2 : (ctx.A c0).card - 1 ≤ ctx.score U c0 f1 := by
          have hms := ctx.master_score hc0U hf1A; rw [if_pos hf1F] at hms; dsimp only [W] at hW0_8; omega
        exact hno_W8_2good c0 hc0U hW0_8 v1 hv1A f1 hf1A (fun h => hv1nF (h ▸ hf1F)) hsc1 hsc2
    · -- (A c0 ∩ F).card = 1 => |A c0| = 4, |F| = 2, sum_sL >= 4!
      have hAF1 : (ctx.A c0 ∩ ctx.F).card = 1 := by
        have hu := card_union_add_card_inter (ctx.A c0) ctx.F
        have hle := card_le_card (union_subset (ctx.hAsub c0) ctx.hFsub); omega
      obtain ⟨f1, hf1_eq⟩ := card_eq_one.mp hAF1
      have hf1 : f1 ∈ ctx.A c0 ∩ ctx.F := hf1_eq ▸ mem_singleton_self f1
      have hf1A := (mem_inter.mp hf1).1; have hf1F := (mem_inter.mp hf1).2
      have hsp := add_sum_erase (ctx.A c0) sL hf1A
      by_cases hsf1 : 1 ≤ sL f1
      · -- f1 has score >= |A c0|, AND sum over A c0.erase f1 is >= 4 - 2 = 2, so some v2 has sL v2 >= 1 (score >= |A c0| - 1)!
        have hexv2 : ∃ v2 ∈ (ctx.A c0).erase f1, 1 ≤ sL v2 := by
          by_contra hnone; push Not at hnone
          have h0 : ∑ v ∈ (ctx.A c0).erase f1, sL v = 0 := sum_eq_zero fun v hv => by have := hnone v hv; omega
          have := hsL_le2 f1; omega
        obtain ⟨v2, hv2, hsv2⟩ := hexv2
        have hne21 := (mem_erase.mp hv2).1; have hv2A := mem_of_mem_erase hv2
        have hsc1 : (ctx.A c0).card ≤ ctx.score U c0 f1 := by
          have hms := ctx.master_score hc0U hf1A; rw [if_pos hf1F] at hms; have := hsL_le_sav f1; dsimp only [W] at hW0_8; omega
        have hsc2 : (ctx.A c0).card - 1 ≤ ctx.score U c0 v2 := by
          have hms := ctx.master_score hc0U hv2A; have := hsL_le_sav v2; dsimp only [W] at hW0_8; omega
        exact hno_W8_2good c0 hc0U hW0_8 f1 hf1A v2 hv2A hne21.symm hsc1 hsc2
      · -- sL f1 = 0 => sum over A c0.erase f1 (size 3) is >= 4 => some v1 has sL v1 >= 2 (score >= |A c0|), plus f1 has score >= |A c0| - 1!
        have hexv1 : ∃ v1 ∈ (ctx.A c0).erase f1, 2 ≤ sL v1 := by
          by_contra hnone; push Not at hnone
          have hle3 : ∑ v ∈ (ctx.A c0).erase f1, sL v ≤ ((ctx.A c0).erase f1).card := by
            calc _ ≤ ∑ _v ∈ (ctx.A c0).erase f1, 1 := sum_le_sum fun v hv => by have := hnone v hv; omega
              _ = _ := by simp
          rw [card_erase_of_mem hf1A] at hle3; omega
        obtain ⟨v1, hv1, hsv1⟩ := hexv1
        have hne1f := (mem_erase.mp hv1).1; have hv1A := mem_of_mem_erase hv1
        have hsc1 : (ctx.A c0).card ≤ ctx.score U c0 v1 := by
          have hms := ctx.master_score hc0U hv1A; have := hsL_le_sav v1; dsimp only [W] at hW0_8; omega
        have hsc2 : (ctx.A c0).card - 1 ≤ ctx.score U c0 f1 := by
          have hms := ctx.master_score hc0U hf1A; rw [if_pos hf1F] at hms; dsimp only [W] at hW0_8; omega
        exact hno_W8_2good c0 hc0U hW0_8 v1 hv1A f1 hf1A hne1f hsc1 hsc2
  -- Now split on Heavy.card ∈ {2, 3, 4}!
  by_cases hH2 : ctx.Heavy.card = 2
  · have := hH2_18 hH2; omega
  · by_cases hH3 : ctx.Heavy.card = 3
    · -- Heavy = 3, Light = 4: 21 + a_H + 28 + UL.card + sum_H |A| <= 52 (P=4) or 51 (P=5)!
      obtain ⟨hHsum, haH1⟩ := hH3_f hH3
      have hL4 : ctx.Light.card = 4 := by omega
      by_cases hP4eq : ctx.P.card = 4
      · -- UL.card <= 2 => (Light \ UL).card >= 2 => nonempty => hno_outL_P4!
        have hUL_le2 : UL.card ≤ 2 := by omega
        have hrem : (ctx.Light \ UL).Nonempty := card_pos.mp (by rw [card_sdiff_of_subset hUL_sub, hL4]; omega)
        exact hno_outL_P4 hP4eq hrem
      · -- P = 5: sumW <= 51 => UL.card = 1 => (Light \ UL).card = 3 >= 2 => hno_two_outL_P5!
        have hP5eq : ctx.P.card = 5 := by omega
        have hsum51 := ctx.sumW_P5 (by omega)
        have hUL1 : UL.card = 1 := by omega
        have hrem2 : 2 ≤ (ctx.Light \ UL).card := by rw [card_sdiff_of_subset hUL_sub, hL4, hUL1]; omega
        exact hno_two_outL_P5 hP5eq hrem2
    · -- Heavy = 4, Light = 3!
      have hH4 : ctx.Heavy.card = 4 := by omega
      have hL3 : ctx.Light.card = 3 := by omega
      obtain ⟨hHsum, haH2, hHchar⟩ := hH4_f hH4
      have hW0_2 := ctx.two_W0P_add_P_le9
      have hsw_nd := ctx.sumW_eq_need
      by_cases hP4eq : ctx.P.card = 4
      · -- Case P = 4, Heavy = 4, Light = 3:
        -- If Light \ UL nonempty => hno_outL_P4! So UL = Light (all 3 Light in U, W >= 8 => A cL = P, w cL = 4)!
        have hUL_eq3 : UL.card = 3 := by
          by_contra hne3
          have hle : UL.card ≤ 3 := (card_le_card hUL_sub).trans (by omega)
          have hrem : (ctx.Light \ UL).Nonempty := card_pos.mp (by rw [card_sdiff_of_subset hUL_sub, hL3]; omega)
          exact hno_outL_P4 hP4eq hrem
        have hUL_eqL : UL = ctx.Light := eq_of_subset_of_card_le hUL_sub (by omega)
        have hall_LP : ∀ cL ∈ ctx.Light, ctx.A cL = ctx.P ∧ ctx.w cL = 4 ∧ ctx.W cL = 8 := fun cL hcL => by
          have hcL_UL : cL ∈ UL := hUL_eqL.symm ▸ hcL
          have hW8 := hall8L cL hcL_UL
          have hAL4 : 4 ≤ (ctx.A cL).card := by have := (mem_filter.mp hcL).2; dsimp only [W] at hW8; omega
          have heqP : ctx.A cL = ctx.P := eq_of_subset_of_card_le (ctx.hAsub cL) (by omega)
          have hw4 : ctx.w cL = 4 := by have := (mem_filter.mp hcL).2; dsimp only [W] at hW8; rw [heqP, hP4eq] at hW8; omega
          exact ⟨heqP, hw4, by dsimp only [W]; rw [heqP, hP4eq, hw4]⟩
        have hsumL24 : ∑ cL ∈ ctx.Light, ctx.W cL = 24 := by
          calc _ = ∑ _cL ∈ ctx.Light, 8 := sum_congr rfl fun cL hcL => (hall_LP cL hcL).2.2
            _ = 24 := by rw [sum_const, smul_eq_mul, hL3]
        have haH_eq2 : ∑ cH ∈ ctx.Heavy, ctx.a cH = 2 := by
          have hwsp : ∑ cL ∈ ctx.Light, ctx.w cL + ∑ cH ∈ ctx.Heavy, ctx.w cH = 38 := by
            rw [← sum_union hdLH, huLH]; exact ctx.sum_w_eq_38
          have hLw12 : ∑ cL ∈ ctx.Light, ctx.w cL = 12 := by
            calc _ = ∑ _cL ∈ ctx.Light, 4 := sum_congr rfl fun cL hcL => (hall_LP cL hcL).2.1
              _ = 12 := by rw [sum_const, smul_eq_mul, hL3]
          omega
        have hHA_le2 : ∑ cH ∈ ctx.Heavy, (ctx.A cH).card ≤ 2 := by omega
        -- Every v ∈ P lies in A cL for all 3 Light => need v >= 3 => d2 v >= 8!
        have hall_nd3 : ∀ v ∈ ctx.P, 3 ≤ ctx.need v := fun v hvP => by
          rw [← ctx.hAdeg v hvP]
          have hsub : ctx.Light ⊆ univ.filter fun c => v ∈ ctx.A c := fun cL hcL =>
            mem_filter.mpr ⟨mem_univ cL, (hall_LP cL hcL).1.symm ▸ hvP⟩
          exact (by omega : 3 ≤ ctx.Light.card).trans (card_le_card hsub)
        -- Since |W0 ∩ P| <= 2 and P = 4, some v1 ∈ P has d4 v1 = 1 (so d3 v1 = 0, d2 v1 = 9)!
        have hexW1 : ∃ v1 ∈ ctx.P, ctx.d4 v1 = 1 ∧ ctx.d3 v1 = 0 ∧ ctx.d2 v1 = 9 := by
          have hu : (ctx.P.filter fun v => ctx.d4 v = 0) ∪ (ctx.P.filter fun v => ctx.d4 v = 1) = ctx.P := by
            ext v; simp only [mem_union, mem_filter]; constructor
            · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
            · intro hv; have := ctx.P_q_le3 hv; by_cases h0 : ctx.d4 v = 0; exact Or.inl ⟨hv, h0⟩; exact Or.inr ⟨hv, by omega⟩
          have hd : Disjoint (ctx.P.filter fun v => ctx.d4 v = 0) (ctx.P.filter fun v => ctx.d4 v = 1) :=
            disjoint_left.mpr fun v h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
          have h1pos : 1 ≤ (ctx.P.filter fun v => ctx.d4 v = 1).card := by have := card_union_of_disjoint hd; rw [hu, hP4eq] at this; omega
          obtain ⟨v1, hv1⟩ := card_pos.mp h1pos
          have hv1P := (mem_filter.mp hv1).1; have hd4 := (mem_filter.mp hv1).2
          have hnd3 := hall_nd3 v1 hv1P
          have hnd := ctx.hneed_def v1; rw [if_pos hv1P] at hnd
          have hd2_ge8 : 8 ≤ ctx.d2 v1 := by
            by_cases hF : v1 ∈ ctx.F
            · rw [if_pos hF] at hnd; change ctx.need v1 = ctx.d2 v1 - 6 at hnd; omega
            · rw [if_neg hF] at hnd; change ctx.need v1 = ctx.d2 v1 - 5 at hnd; omega
          have h12 := ctx.deg12 v1; have hq := ctx.P_q_le3 hv1P
          exact ⟨v1, hv1P, hd4, by omega, by omega⟩
        obtain ⟨v1, hv1P, _, hv1d3, hv1d2⟩ := hexW1
        -- By no_d3_0_of_empty_w6, ZERO w=6 Heavy colors have A = empty => both w=6 colors have |A| >= 1 => sum_H |A| = 2,
        -- EVERY w=6 Heavy color has |A| = 1 (W = 7), and EVERY w>=7 Heavy color has A = empty!
        have hw6_ne : ∀ cH ∈ ctx.Heavy, ctx.w cH = 6 → (ctx.A cH).Nonempty := fun cH _ hw6 => by
          by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
          exact ctx.no_d3_0_of_empty_w6 ((hall_LP c0 hc0L).1.symm ▸ hv1P) (by omega) hw6 hemp hv1d3 (by omega)
        have h2w6 := ctx.heavy4_two_w6_of_a2 hH4 haH_eq2
        have hHA_eq2 : ∑ cH ∈ ctx.Heavy, (ctx.A cH).card = 2 := by
          have hge : 2 ≤ ∑ cH ∈ ctx.Heavy, (ctx.A cH).card := by
            calc 2 ≤ (ctx.Heavy.filter fun c => ctx.w c = 6).card := h2w6
              _ = ∑ _c ∈ ctx.Heavy.filter fun c => ctx.w c = 6, 1 := by simp
              _ ≤ ∑ c ∈ ctx.Heavy.filter fun c => ctx.w c = 6, (ctx.A c).card :=
                  sum_le_sum fun c hc => card_pos.mpr (hw6_ne c (mem_filter.mp hc).1 (mem_filter.mp hc).2)
              _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)
          omega
        -- Every cH ∈ Heavy with A cH nonempty has W cH = 7!
        have hHne_W7 : ∀ cH ∈ ctx.Heavy, (ctx.A cH).Nonempty → ctx.W cH = 7 := fun cH hcHH hne => by
          obtain ⟨cH1, hcH1, cH2, hcH2, hne12⟩ := one_lt_card.mp (by omega : 1 < (ctx.Heavy.filter fun c => ctx.w c = 6).card)
          have hA1 : 1 ≤ (ctx.A cH1).card := card_pos.mpr (hw6_ne cH1 (mem_filter.mp hcH1).1 (mem_filter.mp hcH1).2)
          have hA2 : 1 ≤ (ctx.A cH2).card := card_pos.mpr (hw6_ne cH2 (mem_filter.mp hcH2).1 (mem_filter.mp hcH2).2)
          have hpair := sum_le_sum_of_subset (f := fun c => (ctx.A c).card) (insert_subset (mem_filter.mp hcH1).1 (singleton_subset_iff.mpr (mem_filter.mp hcH2).1))
          rw [sum_pair hne12] at hpair
          by_cases h1 : cH = cH1
          · subst h1; have := (mem_filter.mp hcH1).2; dsimp only [W]; omega
          · by_cases h2 : cH = cH2
            · subst h2; have := (mem_filter.mp hcH2).2; dsimp only [W]; omega
            · exfalso
              have h3 := sum_le_sum_of_subset (f := fun c => (ctx.A c).card)
                (insert_subset hcHH (insert_subset (mem_filter.mp hcH1).1 (singleton_subset_iff.mpr (mem_filter.mp hcH2).1)))
              rw [sum_insert (by simp [h1, h2]), sum_pair hne12] at h3
              have := card_pos.mpr hne; omega
        -- Therefore NO f ∈ F can lie in ANY Heavy A cH! (If cH ∉ U => Hall on c0; if cH ∈ U => W cH = 7 => stuck_W7_char!)
        have hF_noH : ∀ f ∈ ctx.F, ∀ cH ∈ ctx.Heavy, f ∉ ctx.A cH := fun f hfF cH hcHH hfAH => by
          by_cases hcHU : cH ∈ U
          · exact (ctx.stuck_W7_char hcHU (hHne_W7 cH hcHH ⟨f, hfAH⟩) (hno cH hcHU) f hfAH).2.1 hfF
          · obtain ⟨f2, hf2⟩ := card_pos.mp (by rw [card_erase_of_mem hfF]; omega : 0 < (ctx.F.erase f).card)
            have hne2f := (mem_erase.mp hf2).1; have hf2F := mem_of_mem_erase hf2
            have hsav : 1 ≤ ctx.saved U f := card_pos.mpr ⟨cH, mem_filter.mpr ⟨mem_univ cH, hcHU, hfAH⟩⟩
            have hsc1 : (ctx.A c0).card ≤ ctx.score U c0 f := by
              have hms := ctx.master_score hc0U ((hall_LP c0 hc0L).1.symm ▸ ctx.hFsub hfF); rw [if_pos hfF] at hms; dsimp only [W] at hW0_8; omega
            have hsc2 : (ctx.A c0).card - 1 ≤ ctx.score U c0 f2 := by
              have hms := ctx.master_score hc0U ((hall_LP c0 hc0L).1.symm ▸ ctx.hFsub hf2F); rw [if_pos hf2F] at hms; dsimp only [W] at hW0_8; omega
            exact hno_W8_2good c0 hc0U hW0_8 f ((hall_LP c0 hc0L).1.symm ▸ ctx.hFsub hfF) f2 ((hall_LP c0 hc0L).1.symm ▸ ctx.hFsub hf2F) hne2f.symm hsc1 hsc2
        -- Hence every f ∈ F has need f = 3 => d2 f = 9 => d4 f = 1, d3 f = 0! In particular d2 s = 9!
        have hF_nd3 : ∀ f ∈ ctx.F, ctx.need f = 3 ∧ ctx.d2 f = 9 ∧ ctx.d4 f = 1 := fun f hfF => by
          have hle3 : ctx.need f ≤ 3 := by
            rw [← ctx.hAdeg f (ctx.hFsub hfF)]
            have hsub : univ.filter (fun c => f ∈ ctx.A c) ⊆ ctx.Light := fun c hc => by
              rcases ctx.hw_split c with h4 | h6; exact mem_filter.mpr ⟨mem_univ c, h4⟩
              exact absurd (mem_filter.mp hc).2 (hF_noH f hfF c (mem_filter.mpr ⟨mem_univ c, h6⟩))
            exact (card_le_card hsub).trans (by omega)
          have hge3 := hall_nd3 f (ctx.hFsub hfF)
          have hnd := ctx.hneed_def f; rw [if_pos (ctx.hFsub hfF), if_pos hfF] at hnd
          change ctx.need f = ctx.d2 f - 6 at hnd
          have h12 := ctx.deg12 f; have hq := ctx.P_q_le3 (ctx.hFsub hfF)
          exact ⟨by omega, by omega, by omega⟩
        have hds9 : ctx.d2 ctx.s = 9 := (hF_nd3 ctx.s ctx.hsF).2.1
        -- Every v ∈ P \ F has d2 v <= 9 (hsmax) => need v <= 4! Since sum_P need = 14 and sum_F need = 3*|F|:
        -- 14 <= 3*|F| + 4*(4 - |F|) = 16 - |F| => |F| = 2, AND every v ∈ P \ F has need v = 4 => d2 v = 9 => d4 v = 1!
        have hsum_nd14 : ∑ v ∈ ctx.P, ctx.need v = 14 := by omega
        have hall_P_d41 : ctx.F.card = 2 ∧ ∀ v ∈ ctx.P, ctx.d4 v = 1 := by
          have hsp : ∑ v ∈ ctx.P, ctx.need v = ∑ v ∈ ctx.F, ctx.need v + ∑ v ∈ ctx.P \ ctx.F, ctx.need v := by
            conv_lhs => rw [← union_sdiff_of_subset ctx.hFsub]
            exact sum_union disjoint_sdiff_self_right
          have hFsum : ∑ v ∈ ctx.F, ctx.need v = 3 * ctx.F.card := by
            calc _ = ∑ _v ∈ ctx.F, 3 := sum_congr rfl fun v hv => (hF_nd3 v hv).1
              _ = _ := by simp [mul_comm]
          have hPF_le4 : ∀ v ∈ ctx.P \ ctx.F, ctx.need v ≤ 4 := fun v hv => by
            have hvP := (mem_sdiff.mp hv).1; have hvnF := (mem_sdiff.mp hv).2
            have hnd := ctx.hneed_def v; rw [if_pos hvP, if_neg hvnF] at hnd
            change ctx.need v = ctx.d2 v - 5 at hnd
            have := ctx.hsmax v hvP; change ctx.d2 v ≤ ctx.d2 ctx.s at this; omega
          have hPFsum : ∑ v ∈ ctx.P \ ctx.F, ctx.need v ≤ 4 * (ctx.P \ ctx.F).card := by
            calc _ ≤ ∑ _v ∈ ctx.P \ ctx.F, 4 := sum_le_sum hPF_le4
              _ = _ := by simp [mul_comm]
          have hcs : (ctx.P \ ctx.F).card = 4 - ctx.F.card := by rw [card_sdiff_of_subset ctx.hFsub, hP4eq]
          have hFle4 : ctx.F.card ≤ 4 := (card_le_card ctx.hFsub).trans (by omega)
          have hF2eq : ctx.F.card = 2 := by omega
          refine ⟨hF2eq, fun v hvP => ?_⟩
          by_cases hF : v ∈ ctx.F
          · exact (hF_nd3 v hF).2.2
          · have hnd4 : ctx.need v = 4 := by
              have hvm : v ∈ ctx.P \ ctx.F := mem_sdiff.mpr ⟨hvP, hF⟩
              have hle := hPF_le4 v hvm
              by_contra hne4
              have hsp2 := add_sum_erase (ctx.P \ ctx.F) ctx.need hvm
              have her : ∑ x ∈ (ctx.P \ ctx.F).erase v, ctx.need x ≤ 4 * ((ctx.P \ ctx.F).erase v).card := by
                calc _ ≤ ∑ _x ∈ (ctx.P \ ctx.F).erase v, 4 := sum_le_sum fun x hx => hPF_le4 x (mem_of_mem_erase hx)
                  _ = _ := by simp [mul_comm]
              rw [card_erase_of_mem hvm] at her; omega
            have hnd := ctx.hneed_def v; rw [if_pos hvP, if_neg hF] at hnd
            change ctx.need v = ctx.d2 v - 5 at hnd
            have h12 := ctx.deg12 v; have hq := ctx.P_q_le3 hvP; omega
        -- ALL 4 vertices of P have d4 = 1 and NONE lie in S cL (since A cL = P for all 3 Light)!
        -- So all 4 lie in the 2 Heavy 4-blocks => some 4-block B has |B ∩ P| >= 2 => hF_blk gives |F| >= 3!
        have hB4_le1 : ∀ B ∈ ctx.L.filter fun b => b.card = 4, (B ∩ ctx.P).card ≤ 1 := fun B hB => by
          by_contra h2
          rcases ctx.hF_blk B hB (by omega) with heq | hgt <;> omega
        have hsum_d4 : 4 = ∑ B ∈ ctx.L.filter fun b => b.card = 4, (B ∩ ctx.P).card := by
          have h1 : 4 = ∑ v ∈ ctx.P, ctx.d4 v := by
            calc 4 = ctx.P.card := hP4eq.symm
              _ = ∑ _v ∈ ctx.P, 1 := by simp
              _ = ∑ v ∈ ctx.P, ctx.d4 v := sum_congr rfl fun v hv => (hall_P_d41.2 v hv).symm
          calc 4 = ∑ v ∈ ctx.P, ctx.d4 v := h1
            _ = ∑ v ∈ ctx.P, ∑ B ∈ ctx.L.filter fun b => b.card = 4, if v ∈ B then 1 else 0 := sum_congr rfl fun v _ => by
                dsimp only [d4]; rw [sum_boole, Nat.cast_id]; congr 1; ext B; simp only [mem_filter]; tauto
            _ = ∑ B ∈ ctx.L.filter fun b => b.card = 4, ∑ v ∈ ctx.P, if v ∈ B then 1 else 0 := sum_comm
            _ = _ := sum_congr rfl fun B _ => by rw [sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter, inter_comm]
        -- Light 4-blocks (3 of them!) have (B ∩ P).card = 0!
        let B4H := (ctx.L.filter fun b => b.card = 4).filter fun B => ∃ h : B ∈ ctx.L3, ctx.c3 ⟨B, h⟩ ∈ ctx.Heavy
        have hB4_zero_L : ∀ B ∈ ctx.L.filter fun b => b.card = 4, B ∉ B4H → (B ∩ ctx.P).card = 0 := fun B hB hnotH => by
          rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro v hv
          have hvB := (mem_inter.mp hv).1; have hvP := (mem_inter.mp hv).2
          have hBL3 : B ∈ ctx.L3 := mem_filter.mpr ⟨(mem_filter.mp hB).1, by have := (mem_filter.mp hB).2; omega⟩
          have hcL : ctx.c3 ⟨B, hBL3⟩ ∈ ctx.Light := by
            rcases ctx.hw_split (ctx.c3 ⟨B, hBL3⟩) with h4 | h6; exact mem_filter.mpr ⟨mem_univ _, h4⟩
            exact absurd (mem_filter.mpr ⟨hB, hBL3, mem_filter.mpr ⟨mem_univ _, h6⟩⟩) hnotH
          have hvS : v ∈ ctx.S (ctx.c3 ⟨B, hBL3⟩) := by
            rw [ctx.hS_def]; exact mem_biUnion.mpr ⟨⟨B, hBL3⟩, mem_filter.mpr ⟨mem_attach _ _, rfl⟩, hvB⟩
          exact (ctx.hAval _ v ((hall_LP _ hcL).1.symm ▸ hvP)).1 hvS
        have hB4H_card : B4H.card ≤ 2 := by
          have hsub : B4H ⊆ (ctx.Heavy.biUnion fun cH => (ctx.L3.attach.filter fun A => ctx.c3 A = cH ∧ A.1.card = 4).image Subtype.val) := fun B hB => by
            obtain ⟨hB4, hBL3, hcHH⟩ := mem_filter.mp hB
            exact mem_biUnion.mpr ⟨ctx.c3 ⟨B, hBL3⟩, hcHH, mem_image.mpr ⟨⟨B, hBL3⟩, mem_filter.mpr ⟨mem_attach _ _, rfl, (mem_filter.mp hB4).2⟩, rfl⟩⟩
          have hle := (card_le_card hsub).trans card_biUnion_le
          have hsum_le : ∑ cH ∈ ctx.Heavy, ((ctx.L3.attach.filter fun A => ctx.c3 A = cH ∧ A.1.card = 4).image Subtype.val).card ≤ 2 := by
            calc _ ≤ ∑ cH ∈ ctx.Heavy, ctx.a cH := sum_le_sum fun cH _ => by rw [ctx.ha_def cH]; exact card_image_le
              _ = 2 := haH_eq2
          omega
        have hsum_le2 : ∑ B ∈ ctx.L.filter fun b => b.card = 4, (B ∩ ctx.P).card ≤ 2 := by
          have hB4H_sub : B4H ⊆ ctx.L.filter fun b => b.card = 4 := filter_subset _ _
          have hsp : ∑ B ∈ ctx.L.filter fun b => b.card = 4, (B ∩ ctx.P).card =
              ∑ B ∈ B4H, (B ∩ ctx.P).card + ∑ B ∈ (ctx.L.filter fun b => b.card = 4) \ B4H, (B ∩ ctx.P).card := by
            conv_lhs => rw [← union_sdiff_of_subset hB4H_sub]
            exact sum_union disjoint_sdiff_self_right
          have h0 : ∑ B ∈ (ctx.L.filter fun b => b.card = 4) \ B4H, (B ∩ ctx.P).card = 0 :=
            sum_eq_zero fun B hB => hB4_zero_L B (mem_sdiff.mp hB).1 (mem_sdiff.mp hB).2
          have h1 : ∑ B ∈ B4H, (B ∩ ctx.P).card ≤ B4H.card := by
            calc _ ≤ ∑ _B ∈ B4H, 1 := sum_le_sum fun B hB => hB4_le1 B (mem_filter.mp hB).1
              _ = _ := by simp
          omega
        omega
      · -- Case P = 5, Heavy = 4, Light = 3:
        have hP5eq : ctx.P.card = 5 := by omega
        have hsum51 := ctx.sumW_P5 (by omega)
        -- Block 1: If 24 <= sum_L W => kill uniformly (covers |UL| = 3 AND |UL|=2 with W>=9 or W_out>=8)!
        by_cases hsumL24 : 24 ≤ ∑ cL ∈ ctx.Light, ctx.W cL
        · -- a_H + sum_H |A| + (sum_L W - 24) <= 3, a_H >= 2!
          by_cases h20 : ∑ cH ∈ ctx.Heavy, ctx.a cH = 2 ∧ ∑ cH ∈ ctx.Heavy, (ctx.A cH).card = 0
          · have h2w6 : 2 ≤ (ctx.Heavy.filter fun c => ctx.w c = 6 ∧ ctx.A c = ∅).card := by
              have hsub : ctx.Heavy.filter (fun c => ctx.w c = 6) ⊆ ctx.Heavy.filter fun c => ctx.w c = 6 ∧ ctx.A c = ∅ :=
                fun c hc => mem_filter.mpr ⟨(mem_filter.mp hc).1, (mem_filter.mp hc).2, by
                  rw [← card_eq_zero]; have := single_le_sum (f := fun x => (ctx.A x).card) (fun _ _ => Nat.zero_le _) (mem_filter.mp hc).1; omega⟩
              exact (ctx.heavy4_two_w6_of_a2 hH4 h20.1).trans (card_le_card hsub)
            exact ctx.no_two_empty_w6_of_A3 hP4 (c0 := c0) (by omega) (by omega) h2w6
          · -- sumW = 51 => sum_P need = 13, sum_H |A| <= 1, and ∃ cH0 ∈ Heavy with w cH0 = 6 ∧ A cH0 = ∅!
            have hHA_le1 : ∑ cH ∈ ctx.Heavy, (ctx.A cH).card ≤ 1 := by omega
            have hsum_nd13 : ∑ v ∈ ctx.P, ctx.need v = 13 := by omega
            have hex_e6 : ∃ cH0 ∈ ctx.Heavy, ctx.w cH0 = 6 ∧ ctx.A cH0 = ∅ := by
              by_cases ha2 : ∑ cH ∈ ctx.Heavy, ctx.a cH = 2
              · have h2w6 := ctx.heavy4_two_w6_of_a2 hH4 ha2
                obtain ⟨c1, hc1, c2, hc2, hne12⟩ := one_lt_card.mp (by omega : 1 < (ctx.Heavy.filter fun c => ctx.w c = 6).card)
                have hpair := sum_le_sum_of_subset (f := fun c => (ctx.A c).card) (insert_subset (mem_filter.mp hc1).1 (singleton_subset_iff.mpr (mem_filter.mp hc2).1))
                rw [sum_pair hne12] at hpair
                by_cases hA1 : (ctx.A c1).card = 0
                · exact ⟨c1, (mem_filter.mp hc1).1, (mem_filter.mp hc1).2, card_eq_zero.mp hA1⟩
                · exact ⟨c2, (mem_filter.mp hc2).1, (mem_filter.mp hc2).2, card_eq_zero.mp (by omega)⟩
              · have ha3 : ∑ cH ∈ ctx.Heavy, ctx.a cH = 3 := by omega
                have hHA0 : ∑ cH ∈ ctx.Heavy, (ctx.A cH).card = 0 := by omega
                obtain ⟨c1, hc1⟩ := card_pos.mp (ctx.heavy4_one_w6_of_a3 hH4 ha3)
                have hA1 : (ctx.A c1).card = 0 := by
                  have := single_le_sum (f := fun c => (ctx.A c).card) (fun _ _ => Nat.zero_le _) (mem_filter.mp hc1).1; omega
                exact ⟨c1, (mem_filter.mp hc1).1, (mem_filter.mp hc1).2, card_eq_zero.mp hA1⟩
            obtain ⟨cH0, hcH0H, hwH0_6, hAH0_emp⟩ := hex_e6
            -- Every v ∈ A c0 has d3 v >= 1 (no_d3_0_of_empty_w6)!
            -- In fact, every v ∈ P with v ∈ A cL for ANY cL with 8 <= W cL has d3 v >= 1!
            -- Notice: for EVERY v ∈ P:
            --   if d4 v = 1 ∧ v ∈ A c0 => d3 v >= 1 => d2 v = 7 => need v <= 2 - [v ∈ F]!
            --   if d4 v = 0 => need v <= 3 + HeavyA(v), AND if v ∈ F then need v is EVEN (so <= 2 + 2*HeavyA(v))!
            --   if v ∉ A c0: A c0 has size >= 4, so at most 1 vertex u ∉ A c0!
            --     And if u ∉ A c0 has d3 u = 0 ∧ d4 u = 1: wait u could be in A c1, A c2 (need u <= 2 + HeavyA(u))!
            have hA0_d3 : ∀ v ∈ ctx.A c0, 1 ≤ ctx.d3 v := fun v hv => by
              by_contra h0
              have hd3_0 : ctx.d3 v = 0 := by omega
              have hd2_7 : 7 ≤ ctx.d2 v := by have := ctx.deg12 v; have := ctx.P_q_le3 (ctx.hAsub c0 hv); omega
              exact ctx.no_d3_0_of_empty_w6 hv (by omega) hwH0_6 hAH0_emp hd3_0 hd2_7
            have hH_slot : ∀ v ∈ ctx.P, ctx.need v ≤ 3 + (ctx.Heavy.filter fun cH => v ∈ ctx.A cH).card := fun v hvP => by
              rw [← ctx.hAdeg v hvP]
              have hsub : univ.filter (fun c => v ∈ ctx.A c) ⊆ ctx.Light ∪ (ctx.Heavy.filter fun cH => v ∈ ctx.A cH) := fun c hc => by
                rcases ctx.hw_split c with h4 | h6; exact mem_union_left _ (mem_filter.mpr ⟨mem_univ c, h4⟩)
                exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ c, h6⟩, (mem_filter.mp hc).2⟩)
              exact (card_le_card hsub).trans ((card_union_le _ _).trans (by omega))
            have hsum_H : ∑ v ∈ ctx.P, (ctx.Heavy.filter fun cH => v ∈ ctx.A cH).card = ∑ cH ∈ ctx.Heavy, (ctx.A cH).card := by
              calc _ = ∑ v ∈ ctx.P, ∑ cH ∈ ctx.Heavy, if v ∈ ctx.A cH then 1 else 0 := sum_congr rfl fun _ _ => by rw [sum_boole, Nat.cast_id]
                _ = ∑ cH ∈ ctx.Heavy, ∑ v ∈ ctx.P, if v ∈ ctx.A cH then 1 else 0 := sum_comm
                _ = _ := sum_congr rfl fun cH _ => by rw [sum_boole, Nat.cast_id]; congr 1; ext v; simp only [mem_filter, and_iff_right_iff_imp]; exact fun h => ctx.hAsub cH h
            -- Pointwise bound: for EVERY v ∈ P:
            --   need v <= 2 + (if d4 v = 0 then 1 else 0) + (if d4 v = 0 ∧ v ∈ F then 0 else ...)
            -- Even simpler! For EVERY v ∈ P:
            --   if v ∈ A c0 ∧ d4 v = 1: need v + [v ∈ F] <= 2!
            --   if v ∉ A c0: need v <= 2 + HeavyA(v) (since v ∉ A c0, at most 2 other Light colors!)!
            --   if d4 v = 0 ∧ v ∉ F: need v <= 3 + HeavyA(v)!
            --   if d4 v = 0 ∧ v ∈ F: need v is EVEN and <= 3 + HeavyA(v), so need v <= 2 + 2 * HeavyA(v)!
            -- Wait: check need v + [v ∈ F] <= 2 + [d4 v = 0] + HeavyA(v) for ALL v ∈ P!!
            -- Check all 4 cases:
            --   (1) v ∈ A c0, d4 v = 1: d3 v >= 1 => d2 v = 7 => need v + [v ∈ F] = 2 <= 2 + 0 + HeavyA(v)! YES!
            --   (2) v ∉ A c0, v ∉ F: need v <= 2 + HeavyA(v) => need v + 0 <= 2 + [d4=0] + HeavyA(v)! YES!
            --   (3) v ∉ A c0, v ∈ F:
            --       if d4 v = 0: need v is EVEN and <= 2 + HeavyA(v) => need v <= 2 => need v + 1 <= 3 = 2 + 1! YES!
            --       if d4 v = 1: need v <= 2 + HeavyA(v) => if need v <= 1 then 1+1=2<=2; if need v >= 2 then d2 v >= 8 => d3 v = 0 => need v = 3 => HeavyA(v) >= 1 => need v = 3, wait 3 + 1 = 4 > 2 + 0 + 1 = 3!
            --       AHA! Check that one subcase: v ∉ A c0, v ∈ F, d4 v = 1, d3 v = 0 (need v = 3)!
            --       If v ∉ A c0 and need v = 3, then v ∈ A c1 ∩ A c2 ∩ A cH (HeavyA(v) = 1)!
            --       And since sum_L W >= 24 and W c0 = 8, AT LEAST ONE of c1, c2 has W >= 8, so v ∈ A cL with W cL >= 8 => no_d3_0_of_empty_w6 KILLS d3 v = 0!!
            -- BOOM!! Let us prove hd3_of_need3: NO v ∈ P with d4 v = 1 can have d3 v = 0 ∧ 3 <= need v!
            have hpt : ∀ v ∈ ctx.P, ctx.need v + (if v ∈ ctx.F then 1 else 0) ≤
                2 + (if ctx.d4 v = 0 then 1 else 0) + 2 * (ctx.Heavy.filter fun cH => v ∈ ctx.A cH).card := fun v hvP => by
              by_cases h0 : ctx.d4 v = 0
              · rw [if_pos h0]
                by_cases hF : v ∈ ctx.F
                · rw [if_pos hF]
                  have hnd := ctx.hneed_def v; rw [if_pos hvP, if_pos hF] at hnd
                  change ctx.need v = ctx.d2 v - 6 at hnd
                  have h12 := ctx.deg12 v; have hH := hH_slot v hvP
                  have hHle1 : (ctx.Heavy.filter fun cH => v ∈ ctx.A cH).card ≤ 1 := by
                    have := single_le_sum (f := fun x => (ctx.Heavy.filter fun cH => x ∈ ctx.A cH).card) (fun _ _ => Nat.zero_le _) hvP; omega
                  omega
                · rw [if_neg hF]; have := hH_slot v hvP; omega
              · rw [if_neg h0]
                have hd4_1 : ctx.d4 v = 1 := by have := ctx.P_q_le3 hvP; omega
                by_cases hvA0 : v ∈ ctx.A c0
                · have hd3_1 := hA0_d3 v hvA0
                  have h12 := ctx.deg12 v; have hq := ctx.P_q_le3 hvP
                  have hnd := ctx.hneed_def v; rw [if_pos hvP] at hnd
                  by_cases hF : v ∈ ctx.F
                  · rw [if_pos hF] at hnd ⊢; change ctx.need v = ctx.d2 v - 6 at hnd; omega
                  · rw [if_neg hF] at hnd ⊢; change ctx.need v = ctx.d2 v - 5 at hnd; omega
                · -- v ∉ A c0 => LightA(v) <= 2!
                  have hLA2 : (ctx.Light.filter fun cL => v ∈ ctx.A cL).card ≤ 2 := by
                    have hsub : ctx.Light.filter (fun cL => v ∈ ctx.A cL) ⊆ ctx.Light.erase c0 := fun c hc =>
                      mem_erase.mpr ⟨fun h => hvA0 (h ▸ (mem_filter.mp hc).2), (mem_filter.mp hc).1⟩
                    exact (card_le_card hsub).trans (by rw [card_erase_of_mem hc0L, hL3])
                  have hnd_le_LH : ctx.need v ≤ (ctx.Light.filter fun cL => v ∈ ctx.A cL).card + (ctx.Heavy.filter fun cH => v ∈ ctx.A cH).card := by
                    rw [← ctx.hAdeg v hvP]
                    have hsub : univ.filter (fun c => v ∈ ctx.A c) ⊆ (ctx.Light.filter fun cL => v ∈ ctx.A cL) ∪ (ctx.Heavy.filter fun cH => v ∈ ctx.A cH) := fun c hc => by
                      rcases ctx.hw_split c with h4 | h6
                      · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ c, h4⟩, (mem_filter.mp hc).2⟩)
                      · exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ c, h6⟩, (mem_filter.mp hc).2⟩)
                    exact (card_le_card hsub).trans (card_union_le _ _)
                  have hnd_le : ctx.need v ≤ 2 + (ctx.Heavy.filter fun cH => v ∈ ctx.A cH).card := by omega
                  by_cases hF : v ∈ ctx.F
                  · rw [if_pos hF]
                    by_cases hd3 : ctx.d3 v = 0
                    · -- d4=1, d3=0 => d2=9 => need v = 3! Since LightA <= 2 and HeavyA <= 1 => LightA = 2 (v in BOTH other Light colors!),
                      -- and since sum_L W >= 24 and W c0 = 8, one of those 2 Light colors has W >= 8 => no_d3_0_of_empty_w6!
                      exfalso
                      have hnd := ctx.hneed_def v; rw [if_pos hvP, if_pos hF] at hnd
                      change ctx.need v = ctx.d2 v - 6 at hnd
                      have h12 := ctx.deg12 v
                      have hHle1 : (ctx.Heavy.filter fun cH => v ∈ ctx.A cH).card ≤ 1 := by
                        have := single_le_sum (f := fun x => (ctx.Heavy.filter fun cH => x ∈ ctx.A cH).card) (fun _ _ => Nat.zero_le _) hvP; omega
                      have hLA_eq2 : (ctx.Light.filter fun cL => v ∈ ctx.A cL).card = 2 := by omega
                      have hLA_eq_er : ctx.Light.filter (fun cL => v ∈ ctx.A cL) = ctx.Light.erase c0 :=
                        eq_of_subset_of_card_le (fun c hc => mem_erase.mpr ⟨fun h => hvA0 (h ▸ (mem_filter.mp hc).2), (mem_filter.mp hc).1⟩)
                          (by rw [card_erase_of_mem hc0L, hL3]; omega)
                      have hex8 : ∃ cL ∈ ctx.Light.erase c0, 8 ≤ ctx.W cL := by
                        by_contra hnone; push Not at hnone
                        have hsp := add_sum_erase ctx.Light ctx.W hc0L
                        have her : ∑ cL ∈ ctx.Light.erase c0, ctx.W cL ≤ 7 * (ctx.Light.erase c0).card := by
                          calc _ ≤ ∑ _cL ∈ ctx.Light.erase c0, 7 := sum_le_sum fun c hc => by have := hnone c hc; omega
                            _ = _ := by simp [mul_comm]
                        rw [card_erase_of_mem hc0L, hL3] at her; omega
                      obtain ⟨cL, hcLer, hWL8⟩ := hex8
                      have hvAL : v ∈ ctx.A cL := (mem_filter.mp (show cL ∈ ctx.Light.filter (fun cL => v ∈ ctx.A cL) from hLA_eq_er.symm ▸ hcLer)).2
                      exact ctx.no_d3_0_of_empty_w6 hvAL hWL8 hwH0_6 hAH0_emp hd3 (by omega)
                    · have h12 := ctx.deg12 v; have hq := ctx.P_q_le3 hvP
                      have hnd := ctx.hneed_def v; rw [if_pos hvP, if_pos hF] at hnd
                      change ctx.need v = ctx.d2 v - 6 at hnd; omega
                  · rw [if_neg hF]; omega
            have hs := sum_le_sum hpt
            rw [sum_add_distrib] at hs
            conv_rhs at hs => rw [sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, sum_boole, Nat.cast_id, ← mul_sum]
            have hF_eq : ∑ v ∈ ctx.P, (if v ∈ ctx.F then 1 else 0) = ctx.F.card := by
              rw [sum_boole, Nat.cast_id]; congr 1; ext v; simp only [mem_filter, and_iff_right_iff_imp]; exact fun h => ctx.hFsub h
            rw [hF_eq, hsum_H, hP5eq, hsum_nd13] at hs; omega
        · -- Now sum_L W <= 23! So UL.card <= 2!
          by_cases hUL1 : UL.card = 1
          · have hrem2 : 2 ≤ (ctx.Light \ UL).card := by rw [card_sdiff_of_subset hUL_sub, hL3, hUL1]
            exact hno_two_outL_P5 hP5eq hrem2
          · -- UL.card = 2, Light \ UL = {c2}, W c0 = 8, W c1 = 8, W c2 = 7, sum_L W = 23!
            have hUL2 : UL.card = 2 := by
              have hle : UL.card ≤ 3 := (card_le_card hUL_sub).trans (by omega); omega
            have hsumL23 : ∑ cL ∈ ctx.Light, ctx.W cL = 23 := by omega
            have hrem1 : (ctx.Light \ UL).card = 1 := by rw [card_sdiff_of_subset hUL_sub, hL3, hUL2]
            obtain ⟨c2, hc2_eq⟩ := card_eq_one.mp hrem1
            have hc2_m : c2 ∈ ctx.Light \ UL := hc2_eq ▸ mem_singleton_self c2
            have hc2L := (mem_sdiff.mp hc2_m).1
            have hc2U : c2 ∉ U := fun hU => (mem_sdiff.mp hc2_m).2 (mem_inter.mpr ⟨hU, hc2L⟩)
            have hW2_ge7 := hK0 c2 hc2L hc2U
            have hUL_er1 : (UL.erase c0).card = 1 := by rw [card_erase_of_mem (mem_inter.mpr ⟨hc0U, hc0L⟩), hUL2]
            obtain ⟨c1, hc1_eq⟩ := card_eq_one.mp hUL_er1
            have hc1_m : c1 ∈ UL.erase c0 := hc1_eq ▸ mem_singleton_self c1
            have hne10 : c1 ≠ c0 := (mem_erase.mp hc1_m).1
            have hc1UL := mem_of_mem_erase hc1_m
            have hc1U := (mem_inter.mp hc1UL).1; have hc1L := (mem_inter.mp hc1UL).2
            have hW1_ge8 := hall8L c1 hc1UL
            have hne20 : c2 ≠ c0 := fun h => hc2U (h ▸ hc0U)
            have hne21 : c2 ≠ c1 := fun h => hc2U (h ▸ hc1U)
            have hL_eq : ctx.Light = {c0, c1, c2} := (eq_of_subset_of_card_le
              (insert_subset hc0L (insert_subset hc1L (singleton_subset_iff.mpr hc2L)))
              (by rw [card_insert_of_notMem (by simp [hne10.symm, hne20.symm]), card_pair hne21.symm, hL3])).symm
            have hsumL_sp : ∑ cL ∈ ctx.Light, ctx.W cL = ctx.W c0 + ctx.W c1 + ctx.W c2 := by
              rw [hL_eq, sum_insert (by simp [hne10.symm, hne20.symm]), sum_pair hne21.symm]; omega
            have hW1_8 : ctx.W c1 = 8 := by omega
            have hW2_7 : ctx.W c2 = 7 := by omega
            have hA2_ge3 : 3 ≤ (ctx.A c2).card := by have := (mem_filter.mp hc2L).2; dsimp only [W] at hW2_7; omega
            have hHA_le2 : ∑ cH ∈ ctx.Heavy, (ctx.A cH).card ≤ 2 := by omega
            -- Helper: d2 s >= 9 (if d2 s <= 8 => sum_P need <= 2*5 + 2 - 2 = 10 => sumW <= 48 < 49!)
            have hds9 : 9 ≤ ctx.d2 ctx.s := by
              by_contra hlt
              have hpt : ∀ v ∈ ctx.P, ctx.need v + (if v ∈ ctx.F then 1 else 0) ≤ 2 + (if ctx.d4 v = 0 then 1 else 0) := fun v hvP => by
                have hnd := ctx.hneed_def v; rw [if_pos hvP] at hnd
                have hle := ctx.hsmax v hvP; change ctx.d2 v ≤ ctx.d2 ctx.s at hle
                have h12 := ctx.deg12 v; have hq := ctx.P_q_le3 hvP
                by_cases hF : v ∈ ctx.F
                · rw [if_pos hF] at hnd ⊢; change ctx.need v = ctx.d2 v - 6 at hnd
                  by_cases h0 : ctx.d4 v = 0
                  · rw [if_pos h0]; omega
                  · rw [if_neg h0]
                    have hd41 : ctx.d4 v = 1 := by omega
                    have hd31 : ctx.d3 v = 1 := by omega
                    omega
                · rw [if_neg hF] at hnd ⊢; change ctx.need v = ctx.d2 v - 5 at hnd
                  by_cases h0 : ctx.d4 v = 0
                  · rw [if_pos h0]; omega
                  · rw [if_neg h0]
                    have hd41 : ctx.d4 v = 1 := by omega
                    have hd31 : ctx.d3 v = 1 := by omega
                    omega
              have hs := sum_le_sum hpt
              rw [sum_add_distrib] at hs
              conv_rhs at hs => rw [sum_add_distrib, sum_const, smul_eq_mul, sum_boole, Nat.cast_id]
              have hF_eq : ∑ v ∈ ctx.P, (if v ∈ ctx.F then 1 else 0) = ctx.F.card := by
                rw [sum_boole, Nat.cast_id]; congr 1; ext v; simp only [mem_filter, and_iff_right_iff_imp]; exact fun h => ctx.hFsub h
              rw [hF_eq, hP5eq] at hs; omega
            have hnds3 : 3 ≤ ctx.need ctx.s := by
              have hnd := ctx.hneed_def ctx.s; rw [if_pos (ctx.hFsub ctx.hsF), if_pos ctx.hsF] at hnd
              change ctx.need ctx.s = ctx.d2 ctx.s - 6 at hnd; omega
            -- Key Helper: for ANY f ∈ F and ANY cL ∈ {c0, c1}:
            -- If f ∈ A cL ∧ (2 ≤ (A cL ∩ F).card ∨ ∃ v ∈ (A cL).erase f, 1 ≤ saved U v):
            -- then f ∉ A c2 AND ∀ cH ∈ Heavy, f ∉ A cH!
            have hno_F_c2H : ∀ cL ∈ ({c0, c1} : Finset (Fin 7)), ∀ f ∈ ctx.A cL, f ∈ ctx.F →
                (2 ≤ (ctx.A cL ∩ ctx.F).card ∨ ∃ v ∈ (ctx.A cL).erase f, 1 ≤ ctx.saved U v) →
                f ∉ ctx.A c2 ∧ ∀ cH ∈ ctx.Heavy, f ∉ ctx.A cH := fun cL hcL f hfAL hfF hcond => by
              have hcLU : cL ∈ U := by rcases mem_insert.mp hcL with rfl | h'; exact hc0U; rw [mem_singleton.mp h']; exact hc1U
              have hWL8 : ctx.W cL = 8 := by rcases mem_insert.mp hcL with rfl | h'; exact hW0_8; rw [mem_singleton.mp h']; exact hW1_8
              have hne_c2 : c2 ≠ cL := by rcases mem_insert.mp hcL with rfl | h'; exact hne20; rw [mem_singleton.mp h']; exact hne21
              have hbon0 : ctx.Hbonus f cL + ctx.saved U f = 0 := by
                by_contra hpos
                have hsc1 : (ctx.A cL).card ≤ ctx.score U cL f := by
                  have hms := ctx.master_score hcLU hfAL; rw [if_pos hfF] at hms; dsimp only [W] at hWL8; omega
                rcases hcond with h2F | ⟨v2, hv2, hs2⟩
                · obtain ⟨f2, hf2⟩ := card_pos.mp (by rw [card_erase_of_mem (mem_inter.mpr ⟨hfAL, hfF⟩)]; omega : 0 < ((ctx.A cL ∩ ctx.F).erase f).card)
                  have hne2f := (mem_erase.mp hf2).1
                  have hf2A := (mem_inter.mp (mem_of_mem_erase hf2)).1; have hf2F := (mem_inter.mp (mem_of_mem_erase hf2)).2
                  have hsc2 : (ctx.A cL).card - 1 ≤ ctx.score U cL f2 := by
                    have hms := ctx.master_score hcLU hf2A; rw [if_pos hf2F] at hms; dsimp only [W] at hWL8; omega
                  exact hno_W8_2good cL hcLU hWL8 f hfAL f2 hf2A hne2f.symm hsc1 hsc2
                · have hne2f := (mem_erase.mp hv2).1; have hv2A := mem_of_mem_erase hv2
                  have hsc2 : (ctx.A cL).card - 1 ≤ ctx.score U cL v2 := by
                    have hms := ctx.master_score hcLU hv2A; dsimp only [W] at hWL8; omega
                  exact hno_W8_2good cL hcLU hWL8 f hfAL v2 hv2A hne2f.symm hsc1 hsc2
              have hfnA2 : f ∉ ctx.A c2 := fun h => by
                have hpos : 1 ≤ ctx.saved U f := card_pos.mpr ⟨c2, mem_filter.mpr ⟨mem_univ c2, hc2U, h⟩⟩; omega
              refine ⟨hfnA2, fun cH hcHH hfAH => ?_⟩
              by_cases hcHU : cH ∈ U
              · have hWH8 : 8 ≤ ctx.W cH := by
                  have h7 := ctx.all_W_ge7 hno cH hcHU
                  by_contra hlt; exact (ctx.stuck_W7_char hcHU (by omega) (hno cH hcHU) f hfAH).2.1 hfF
                have hfS2 : f ∈ ctx.S c2 := by
                  by_contra hnS2
                  have hav := ctx.avail_light_ge2 (ctx.hFsub hfF) (mem_filter.mp hc2L).2 hnS2
                  have hm := ctx.moveH hfAH hnS2 hfnA2 (by omega) (mem_filter.mp hcHH).2 (mem_filter.mp hc2L).2; omega
                have hHb1 : 1 ≤ ctx.Hbonus f cL := by
                  have hpos : 1 ≤ (univ.filter fun c' : Fin 7 => c' ≠ cL ∧ f ∈ ctx.S c' ∧
                      (ctx.w c' ≤ 4 ∨ ∃ A : ↑ctx.L3, ctx.c3 A = c' ∧ f ∈ A.1 ∧ ctx.w cL + A.1.card < ctx.w c')).card :=
                    card_pos.mpr ⟨c2, mem_filter.mpr ⟨mem_univ c2, hne_c2, hfS2, Or.inl (mem_filter.mp hc2L).2⟩⟩
                  exact hpos.trans (ctx.Hbonus_ge_light_and_heavy f cL)
                omega
              · have hpos : 1 ≤ ctx.saved U f := card_pos.mpr ⟨cH, mem_filter.mpr ⟨mem_univ cH, hcHU, hfAH⟩⟩; omega
            -- Notice for ANY cL ∈ {c0, c1} and f ∈ A cL ∩ F, the condition holds AUTOMATICALLY!
            -- (Because |A cL| >= 4, |A c2| >= 3, P = 5 => |A cL ∩ A c2| >= 2 => either f ∈ A c2 (contradicts? No, |A cL.erase f ∩ A c2| >= 1)!)
            have hcond_auto : ∀ cL ∈ ({c0, c1} : Finset (Fin 7)), ∀ f ∈ ctx.A cL, f ∈ ctx.F →
                f ∉ ctx.A c2 ∧ ∀ cH ∈ ctx.Heavy, f ∉ ctx.A cH := by
              intro cL hcL f hfAL hfF
              have hAL4 : 4 ≤ (ctx.A cL).card := by
                rcases mem_insert.mp hcL with rfl | h'
                · exact hA0_ge4
                · rw [mem_singleton.mp h']; have := (mem_filter.mp hc1L).2; dsimp only [W] at hW1_8; omega
              have h1 : 1 ≤ ((ctx.A cL).erase f ∩ ctx.A c2).card := by
                have hu := card_union_add_card_inter ((ctx.A cL).erase f) (ctx.A c2)
                have hle := card_le_card (union_subset ((erase_subset f (ctx.A cL)).trans (ctx.hAsub cL)) (ctx.hAsub c2))
                rw [card_erase_of_mem hfAL] at hu; omega
              obtain ⟨v, hv⟩ := card_pos.mp h1
              exact hno_F_c2H cL hcL f hfAL hfF (Or.inr ⟨v, (mem_inter.mp hv).1,
                card_pos.mpr ⟨c2, mem_filter.mpr ⟨mem_univ c2, hc2U, (mem_inter.mp hv).2⟩⟩⟩)
            -- BOOM! If s ∈ A c0 ∨ s ∈ A c1, then s ∉ A c2 AND ∀ cH ∈ Heavy, s ∉ A cH => need s <= 2, contradicting hnds3!!
            have hsn0 : ctx.s ∉ ctx.A c0 := fun hs0 => by
              obtain ⟨hsn2, hsnH⟩ := hcond_auto c0 (mem_insert_self _ _) ctx.s hs0 ctx.hsF
              have hle2 : ctx.need ctx.s ≤ 2 := by
                rw [← ctx.hAdeg ctx.s (ctx.hFsub ctx.hsF)]
                have hsub : univ.filter (fun c => ctx.s ∈ ctx.A c) ⊆ {c0, c1} := fun c hc => by
                  rcases ctx.hw_split c with h4 | h6
                  · have hcL : c ∈ ctx.Light := mem_filter.mpr ⟨mem_univ c, h4⟩; rw [hL_eq] at hcL
                    rcases mem_insert.mp hcL with hEq | h'; exact mem_insert.mpr (Or.inl hEq)
                    rcases mem_insert.mp h' with hEq | h''; exact mem_insert_of_mem (mem_singleton.mpr hEq)
                    rw [mem_singleton.mp h''] at hc; exact absurd (mem_filter.mp hc).2 hsn2
                  · exact absurd (mem_filter.mp hc).2 (hsnH c (mem_filter.mpr ⟨mem_univ c, h6⟩))
                exact (card_le_card hsub).trans (by rw [card_pair hne10.symm])
              omega
            have hsn1 : ctx.s ∉ ctx.A c1 := fun hs1 => by
              obtain ⟨hsn2, hsnH⟩ := hcond_auto c1 (mem_insert_of_mem (mem_singleton_self _)) ctx.s hs1 ctx.hsF
              have hle2 : ctx.need ctx.s ≤ 2 := by
                rw [← ctx.hAdeg ctx.s (ctx.hFsub ctx.hsF)]
                have hsub : univ.filter (fun c => ctx.s ∈ ctx.A c) ⊆ {c0, c1} := fun c hc => by
                  rcases ctx.hw_split c with h4 | h6
                  · have hcL : c ∈ ctx.Light := mem_filter.mpr ⟨mem_univ c, h4⟩; rw [hL_eq] at hcL
                    rcases mem_insert.mp hcL with hEq | h'; exact mem_insert.mpr (Or.inl hEq)
                    rcases mem_insert.mp h' with hEq | h''; exact mem_insert_of_mem (mem_singleton.mpr hEq)
                    rw [mem_singleton.mp h''] at hc; exact absurd (mem_filter.mp hc).2 hsn2
                  · exact absurd (mem_filter.mp hc).2 (hsnH c (mem_filter.mpr ⟨mem_univ c, h6⟩))
                exact (card_le_card hsub).trans (by rw [card_pair hne10.symm])
              omega
            -- Now s ∉ A c0 and s ∉ A c1 => A c0 = P.erase s, A c1 = P.erase s!
            have hA0_eq : ctx.A c0 = ctx.P.erase ctx.s := eq_of_subset_of_card_le
              (fun v hv => mem_erase.mpr ⟨fun h => hsn0 (h ▸ hv), ctx.hAsub c0 hv⟩)
              (by rw [card_erase_of_mem (ctx.hFsub ctx.hsF), hP5eq]; omega)
            have hA1_eq : ctx.A c1 = ctx.P.erase ctx.s := eq_of_subset_of_card_le
              (fun v hv => mem_erase.mpr ⟨fun h => hsn1 (h ▸ hv), ctx.hAsub c1 hv⟩)
              (by have := (mem_filter.mp hc1L).2; dsimp only [W] at hW1_8; rw [card_erase_of_mem (ctx.hFsub ctx.hsF), hP5eq]; omega)
            -- Pick f2 ∈ F.erase s! Then f2 ∈ A c0 ∩ A c1 => f2 ∉ A c2 AND f2 ∉ A cH (all Heavy) => need f2 = 2 => d2 f2 = 8 => d4 f2 = 0!
            obtain ⟨f2, hf2_m⟩ := card_pos.mp (by rw [card_erase_of_mem ctx.hsF]; omega : 0 < (ctx.F.erase ctx.s).card)
            have hnef2s := (mem_erase.mp hf2_m).1; have hf2F := mem_of_mem_erase hf2_m
            have hf2A0 : f2 ∈ ctx.A c0 := hA0_eq.symm ▸ mem_erase.mpr ⟨hnef2s, ctx.hFsub hf2F⟩
            have hf2A1 : f2 ∈ ctx.A c1 := hA1_eq.symm ▸ mem_erase.mpr ⟨hnef2s, ctx.hFsub hf2F⟩
            obtain ⟨hf2n2, hf2nH⟩ := hcond_auto c0 (mem_insert_self _ _) f2 hf2A0 hf2F
            have hf2_d40 : ctx.d4 f2 = 0 := by
              have hnd2 : ctx.need f2 = 2 := by
                have hle2 : ctx.need f2 ≤ 2 := by
                  rw [← ctx.hAdeg f2 (ctx.hFsub hf2F)]
                  have hsub : univ.filter (fun c => f2 ∈ ctx.A c) ⊆ {c0, c1} := fun c hc => by
                    rcases ctx.hw_split c with h4 | h6
                    · have hcL : c ∈ ctx.Light := mem_filter.mpr ⟨mem_univ c, h4⟩; rw [hL_eq] at hcL
                      rcases mem_insert.mp hcL with hEq | h'; exact mem_insert.mpr (Or.inl hEq)
                      rcases mem_insert.mp h' with hEq | h''; exact mem_insert_of_mem (mem_singleton.mpr hEq)
                      rw [mem_singleton.mp h''] at hc; exact absurd (mem_filter.mp hc).2 hf2n2
                    · exact absurd (mem_filter.mp hc).2 (hf2nH c (mem_filter.mpr ⟨mem_univ c, h6⟩))
                  exact (card_le_card hsub).trans (by rw [card_pair hne10.symm])
                have hge2 : 2 ≤ ctx.need f2 := by
                  rw [← ctx.hAdeg f2 (ctx.hFsub hf2F)]
                  have hsub : ({c0, c1} : Finset (Fin 7)) ⊆ univ.filter fun c => f2 ∈ ctx.A c :=
                    insert_subset (mem_filter.mpr ⟨mem_univ c0, hf2A0⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ c1, hf2A1⟩))
                  exact (by rw [card_pair hne10.symm] : 2 ≤ ({c0, c1} : Finset (Fin 7)).card).trans (card_le_card hsub)
                omega
              have hnd := ctx.hneed_def f2; rw [if_pos (ctx.hFsub hf2F), if_pos hf2F] at hnd
              change ctx.need f2 = ctx.d2 f2 - 6 at hnd; have := ctx.deg12 f2; have := ctx.P_q_le3 (ctx.hFsub hf2F); omega
            -- Meanwhile s uses >= 2 Heavy A-slots (since s ∉ A c0, s ∉ A c1 => LightA(s) <= 1, need s >= 3)!
            have hsH2 : 2 ≤ (ctx.Heavy.filter fun cH => ctx.s ∈ ctx.A cH).card := by
              have hsp : (ctx.Light.filter fun cL => ctx.s ∈ ctx.A cL).card + (ctx.Heavy.filter fun cH => ctx.s ∈ ctx.A cH).card = ctx.need ctx.s := by
                rw [← ctx.hAdeg ctx.s (ctx.hFsub ctx.hsF)]
                have hu : (ctx.Light.filter fun c => ctx.s ∈ ctx.A c) ∪ (ctx.Heavy.filter fun c => ctx.s ∈ ctx.A c) = univ.filter fun c => ctx.s ∈ ctx.A c := by
                  ext c; simp only [mem_union, mem_filter, mem_univ, true_and]; constructor
                  · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
                  · intro h; rcases ctx.hw_split c with h4 | h6; exact Or.inl ⟨mem_filter.mpr ⟨mem_univ c, h4⟩, h⟩; exact Or.inr ⟨mem_filter.mpr ⟨mem_univ c, h6⟩, h⟩
                have hd : Disjoint (ctx.Light.filter fun c => ctx.s ∈ ctx.A c) (ctx.Heavy.filter fun c => ctx.s ∈ ctx.A c) :=
                  disjoint_left.mpr fun c h1 h2 => disjoint_left.mp hdLH (mem_filter.mp h1).1 (mem_filter.mp h2).1
                rw [← card_union_of_disjoint hd, hu]
              have hL1 : (ctx.Light.filter fun cL => ctx.s ∈ ctx.A cL).card ≤ 1 := by
                have hsub : ctx.Light.filter (fun cL => ctx.s ∈ ctx.A cL) ⊆ {c2} := fun c hc => by
                  have hcL := (mem_filter.mp hc).1; rw [hL_eq] at hcL
                  rcases mem_insert.mp hcL with hEq | h'; rw [hEq] at hc; exact absurd (mem_filter.mp hc).2 hsn0
                  rcases mem_insert.mp h' with hEq | h''; rw [hEq] at hc; exact absurd (mem_filter.mp hc).2 hsn1
                  exact h''
                exact (card_le_card hsub).trans (by rw [card_singleton])
              omega
            -- And A c2.erase s (size >= 2) is disjoint from F (since any f ∈ F.erase s lies in A c0 => f ∉ A c2)!
            -- Since f2 ∈ W0 (already 1 of <= 2 W0 vertices!), at least 1 vertex v1 ∈ (A c2).erase s has d4 v1 = 1!
            -- Then v1 ∈ A c0 ∩ A c1 ∩ A c2 \ F => need v1 >= 3, d4 v1 = 1 => need v1 = 4 => >= 1 Heavy slot at v1!
            -- Total Heavy slots >= 2 (at s) + 1 (at v1) = 3 > 2 = hHA_le2!
            have hA2er_ge2 : 2 ≤ ((ctx.A c2).erase ctx.s).card := by
              by_cases hs2 : ctx.s ∈ ctx.A c2
              · rw [card_erase_of_mem hs2]; omega
              · rw [erase_eq_of_notMem hs2]; omega
            have hA2er_disjF : ∀ v ∈ (ctx.A c2).erase ctx.s, v ∉ ctx.F := fun v hv hvF => by
              have hne := (mem_erase.mp hv).1; have hvA2 := mem_of_mem_erase hv
              have hvA0 : v ∈ ctx.A c0 := hA0_eq.symm ▸ mem_erase.mpr ⟨hne, ctx.hFsub hvF⟩
              exact (hcond_auto c0 (mem_insert_self _ _) v hvA0 hvF).1 hvA2
            have hW1_pos : 1 ≤ (((ctx.A c2).erase ctx.s).filter fun v => ctx.d4 v = 1).card := by
              let Q := (ctx.A c2).erase ctx.s
              have hu : (Q.filter fun v => ctx.d4 v = 0) ∪ (Q.filter fun v => ctx.d4 v = 1) = Q := by
                ext v; simp only [mem_union, mem_filter]; constructor
                · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
                · intro hv; have := ctx.P_q_le3 (ctx.hAsub c2 (mem_of_mem_erase hv)); by_cases h0 : ctx.d4 v = 0; exact Or.inl ⟨hv, h0⟩; exact Or.inr ⟨hv, by omega⟩
              have hd : Disjoint (Q.filter fun v => ctx.d4 v = 0) (Q.filter fun v => ctx.d4 v = 1) :=
                disjoint_left.mpr fun v h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
              have h0le : 1 + (Q.filter fun v => ctx.d4 v = 0).card ≤ 2 := by
                have hsub : insert f2 (Q.filter fun v => ctx.d4 v = 0) ⊆ ctx.P.filter fun v => ctx.d4 v = 0 :=
                  insert_subset (mem_filter.mpr ⟨ctx.hFsub hf2F, hf2_d40⟩) fun v hv =>
                    mem_filter.mpr ⟨ctx.hAsub c2 (mem_of_mem_erase (mem_filter.mp hv).1), (mem_filter.mp hv).2⟩
                have hn : f2 ∉ Q.filter fun v => ctx.d4 v = 0 := fun h => hA2er_disjF f2 (mem_filter.mp h).1 hf2F
                have := card_le_card hsub; rw [card_insert_of_notMem hn] at this; omega
              have := card_union_of_disjoint hd; rw [hu] at this; change 2 ≤ Q.card at hA2er_ge2
              change 1 ≤ (Q.filter fun v => ctx.d4 v = 1).card; omega
            obtain ⟨v1, hv1⟩ := card_pos.mp hW1_pos
            have hv1er := (mem_filter.mp hv1).1; have hv1d4 := (mem_filter.mp hv1).2
            have hnev1s := (mem_erase.mp hv1er).1; have hv1A2 := mem_of_mem_erase hv1er
            have hv1P := ctx.hAsub c2 hv1A2; have hv1nF := hA2er_disjF v1 hv1er
            have hv1A0 : v1 ∈ ctx.A c0 := hA0_eq.symm ▸ mem_erase.mpr ⟨hnev1s, hv1P⟩
            have hv1A1 : v1 ∈ ctx.A c1 := hA1_eq.symm ▸ mem_erase.mpr ⟨hnev1s, hv1P⟩
            have hv1_nd3 : 3 ≤ ctx.need v1 := by
              rw [← ctx.hAdeg v1 hv1P]
              have hsub : ({c0, c1, c2} : Finset (Fin 7)) ⊆ univ.filter fun c => v1 ∈ ctx.A c :=
                insert_subset (mem_filter.mpr ⟨mem_univ c0, hv1A0⟩)
                  (insert_subset (mem_filter.mpr ⟨mem_univ c1, hv1A1⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ c2, hv1A2⟩)))
              have hc3 := card_le_card hsub; rw [card_insert_of_notMem (by simp [hne10.symm, hne20.symm]), card_pair hne21.symm] at hc3; exact hc3
            have hv1_nd4 : ctx.need v1 = 4 := by
              have hnd := ctx.hneed_def v1; rw [if_pos hv1P, if_neg hv1nF] at hnd
              change ctx.need v1 = ctx.d2 v1 - 5 at hnd; have := ctx.deg12 v1; have := ctx.P_q_le3 hv1P; omega
            have hv1H1 : 1 ≤ (ctx.Heavy.filter fun cH => v1 ∈ ctx.A cH).card := by
              have hsp : (ctx.Light.filter fun cL => v1 ∈ ctx.A cL).card + (ctx.Heavy.filter fun cH => v1 ∈ ctx.A cH).card = ctx.need v1 := by
                rw [← ctx.hAdeg v1 hv1P]
                have hu : (ctx.Light.filter fun c => v1 ∈ ctx.A c) ∪ (ctx.Heavy.filter fun c => v1 ∈ ctx.A c) = univ.filter fun c => v1 ∈ ctx.A c := by
                  ext c; simp only [mem_union, mem_filter, mem_univ, true_and]; constructor
                  · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
                  · intro h; rcases ctx.hw_split c with h4 | h6; exact Or.inl ⟨mem_filter.mpr ⟨mem_univ c, h4⟩, h⟩; exact Or.inr ⟨mem_filter.mpr ⟨mem_univ c, h6⟩, h⟩
                have hd : Disjoint (ctx.Light.filter fun c => v1 ∈ ctx.A c) (ctx.Heavy.filter fun c => v1 ∈ ctx.A c) :=
                  disjoint_left.mpr fun c h1 h2 => disjoint_left.mp hdLH (mem_filter.mp h1).1 (mem_filter.mp h2).1
                rw [← card_union_of_disjoint hd, hu]
              have hL3le : (ctx.Light.filter fun cL => v1 ∈ ctx.A cL).card ≤ 3 := (card_le_card (filter_subset _ _)).trans (by omega)
              omega
            have hsum_pair : (ctx.Heavy.filter fun cH => ctx.s ∈ ctx.A cH).card + (ctx.Heavy.filter fun cH => v1 ∈ ctx.A cH).card ≤
                ∑ cH ∈ ctx.Heavy, (ctx.A cH).card := by
              have htot : ∑ v ∈ ({ctx.s, v1} : Finset (Fin 13)), (ctx.Heavy.filter fun cH => v ∈ ctx.A cH).card ≤
                  ∑ cH ∈ ctx.Heavy, (ctx.A cH).card := by
                calc _ = ∑ v ∈ ({ctx.s, v1} : Finset (Fin 13)), ∑ cH ∈ ctx.Heavy, if v ∈ ctx.A cH then 1 else 0 :=
                      sum_congr rfl fun _ _ => by rw [sum_boole, Nat.cast_id]
                  _ = ∑ cH ∈ ctx.Heavy, ∑ v ∈ ({ctx.s, v1} : Finset (Fin 13)), if v ∈ ctx.A cH then 1 else 0 := sum_comm
                  _ ≤ _ := sum_le_sum fun cH _ => by rw [sum_boole, Nat.cast_id]; exact card_le_card fun v hv => (mem_filter.mp hv).2
              rw [sum_pair hnev1s.symm] at htot; exact htot
            omega

end CtxH2
end E19L1H1H2_H2
end

open Finset E19H43Core E19L1H1Core E19L1H1H2 E19L1H1H2_H2 in
set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  obtain ⟨hP4, hP5, hall8L, ⟨c0, hc0UL, hW0_8⟩, hK0⟩ := hbranch
  exact ctx.peel_WL_eq8_K0_Ple5 hUsub hP4 hP5 hno' hall8L
    (mem_inter.mp hc0UL).1 (mem_inter.mp hc0UL).2 hW0_8 hK0
