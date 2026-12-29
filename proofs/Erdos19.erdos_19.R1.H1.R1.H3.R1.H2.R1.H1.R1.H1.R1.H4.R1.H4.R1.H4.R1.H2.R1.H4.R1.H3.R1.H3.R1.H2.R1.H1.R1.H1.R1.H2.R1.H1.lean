import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1

/-!
# Proof of `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H4.R1.H3.R1.H3.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1`

Closes `|L_3| = 10` (`n_3 = 5`, `sum w = 35`) of `L1.R1.H1.R1.H2.R1`.
-/

section

open Finset E19H43Core E19L1H1Core E19L1H1H2
open scoped Classical

namespace E19L1H1H2_H1

structure CtxH2 where
  L : Finset (Finset (Fin 13))
  hsize : ∀ a ∈ L, 2 ≤ a.card
  hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1
  hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e
  hW12 : 12 ≤ ((L.filter fun b => 3 ≤ b.card).biUnion id).card
  hb4 : ∀ b ∈ L, b.card ≤ 4
  hn4 : (L.filter fun b => b.card = 4).card = 5
  hn3_eq : (L.filter fun b => b.card = 3).card = 5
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
  hsum_b : ∑ c : Fin 7, b c = 5
  hw_ge3 : ∀ c, 3 ≤ w c
  hw_split : ∀ c, w c ≤ 4 ∨ 6 ≤ w c
  hH_le3 : (univ.filter fun c : Fin 7 => 6 ≤ w c).card ≤ 3
  hL_ge4 : 4 ≤ (univ.filter fun c : Fin 7 => w c ≤ 4).card
  h11_le1 : (univ.filter fun c : Fin 7 => 11 ≤ w c).card ≤ 1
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
  hP_le7 : P.card ≤ 7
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
  hsumW_P6 : P.card = 6 → ∑ c : Fin 7, (w c + (A c).card) ≤ 50
  hsumW_P7 : P.card = 7 → ∑ c : Fin 7, (w c + (A c).card) ≤ 48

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

lemma light_ge4 (ctx : CtxH2) : 4 ≤ ctx.Light.card := ctx.hL_ge4
lemma heavy_le3 (ctx : CtxH2) : ctx.Heavy.card ≤ 3 := ctx.hH_le3
lemma sumW_P4 (ctx : CtxH2) (h : ctx.P.card = 4) : ∑ c : Fin 7, ctx.W c ≤ 52 := ctx.hsumW_P4 h
lemma sumW_P5 (ctx : CtxH2) (h : 5 ≤ ctx.P.card) : ∑ c : Fin 7, ctx.W c ≤ 51 := ctx.hsumW_P5 h
lemma sumW_P6 (ctx : CtxH2) (h : ctx.P.card = 6) : ∑ c : Fin 7, ctx.W c ≤ 50 := ctx.hsumW_P6 h
lemma sumW_P7 (ctx : CtxH2) (h : ctx.P.card = 7) : ∑ c : Fin 7, ctx.W c ≤ 48 := ctx.hsumW_P7 h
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

def Hbonus (ctx : CtxH2) (v : Fin 13) (c : Fin 7) : ℕ :=
  (ctx.L.filter fun b => 3 ≤ b.card ∧ v ∈ b ∧ (b ∩ ctx.S c).Nonempty).card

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

lemma light_add_heavy (ctx : CtxH2) : ctx.Light.card + ctx.Heavy.card = 7 := by
  have hu : ctx.Light ∪ ctx.Heavy = univ := by
    ext c; simp only [Light, Heavy, mem_union, mem_filter, mem_univ, true_and, iff_true]
    exact ctx.hw_split c
  have hd : Disjoint ctx.Light ctx.Heavy := disjoint_left.mpr fun c h1 h2 => by
    have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  rw [← card_union_of_disjoint hd, hu, card_univ, Fintype.card_fin]

lemma all_W_ge7 (ctx : CtxH2) {U : Finset (Fin 7)}
    (hno : ∀ c ∈ U, ¬ ctx.CanLast U c) : ∀ c ∈ U, 7 ≤ ctx.W c := fun c hcU =>
  ctx.W_ge_7_of_stuck hcU (hno c hcU)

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

lemma sumW_le52_of_P4_old (ctx : CtxH2) (hP4 : 4 ≤ ctx.P.card) :
    ∑ c : Fin 7, ctx.W c ≤ 52 := by
  by_cases h4 : ctx.P.card = 4
  · exact ctx.sumW_P4 h4
  · have := ctx.sumW_P5 (by omega); omega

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

lemma W_le_13 (ctx : CtxH2) (c : Fin 7) : ctx.W c ≤ 13 := by
  have hd : Disjoint (ctx.S c) (ctx.A c) := disjoint_right.mpr fun v hvA => (ctx.hAval c v hvA).1
  have hc := (card_le_card (subset_univ (ctx.S c ∪ ctx.A c))).trans (by rw [card_univ, Fintype.card_fin])
  rw [card_union_of_disjoint hd, ← ctx.hw_def c] at hc; exact hc

lemma Hbonus_le_dL3 (ctx : CtxH2) (v : Fin 13) (c : Fin 7) :
    ctx.Hbonus v c ≤ ctx.d4 v + ctx.d3 v := by
  rw [← ctx.dL3_eq v]
  exact card_le_card fun b hb => by
    obtain ⟨hbL, hb3, hvb, _⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨hbL, hb3, hvb⟩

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


lemma sumW_le52_of_P4 (ctx : CtxH2) (hP4 : 4 ≤ ctx.P.card) : ∑ c : Fin 7, ctx.W c ≤ 52 := by
  by_cases h4 : ctx.P.card = 4
  · exact ctx.sumW_P4 h4
  · have := ctx.sumW_P5 (by omega); omega

lemma w_le11_of_active (ctx : CtxH2) {c : Fin 7} (hc : c ∈ ctx.Active) : ctx.w c ≤ 11 := by
  obtain ⟨v, hvA⟩ := (mem_filter.mp hc).2
  obtain ⟨hvS, hav1⟩ := ctx.hAval c v hvA
  change 1 ≤ ctx.avail v c at hav1
  obtain ⟨e, he⟩ := card_pos.mp (by omega : 0 < ctx.avail v c)
  obtain ⟨he2v, hdisj⟩ := mem_filter.mp he
  obtain ⟨_, he2, hve⟩ := mem_filter.mp he2v
  have hsub : e ⊆ univ \ ctx.S c := fun x hx => mem_sdiff.mpr ⟨mem_univ x, disjoint_left.mp hdisj hx⟩
  have hle := card_le_card hsub
  rw [he2, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, ← ctx.hw_def c] at hle
  omega

lemma eq_s_of_d2_12 (ctx : CtxH2) {v : Fin 13} (hvP : v ∈ ctx.P) (h12 : ctx.d2 v = 12) : v = ctx.s := by
  by_contra hne
  have hds12 : ctx.d2 ctx.s = 12 := by
    have h1 := ctx.hsmax v hvP; change ctx.d2 v ≤ ctx.d2 ctx.s at h1; have := ctx.deg12 ctx.s; omega
  have hsub : ctx.L3.biUnion id ⊆ (univ.erase v).erase ctx.s := fun x hx => by
    obtain ⟨blk, hblk, hxblk⟩ := mem_biUnion.mp hx
    refine mem_erase.mpr ⟨fun hxs => ?_, mem_erase.mpr ⟨fun hxv => ?_, mem_univ x⟩⟩
    · subst hxs
      have hpos : 1 ≤ ctx.d4 ctx.s + ctx.d3 ctx.s := by
        have := ctx.hb4 blk (mem_filter.mp hblk).1; have := (mem_filter.mp hblk).2
        by_cases h4 : blk.card = 4
        · have : 1 ≤ ctx.d4 ctx.s := card_pos.mpr ⟨blk, mem_filter.mpr ⟨(mem_filter.mp hblk).1, h4, hxblk⟩⟩; omega
        · have : 1 ≤ ctx.d3 ctx.s := card_pos.mpr ⟨blk, mem_filter.mpr ⟨(mem_filter.mp hblk).1, by omega, hxblk⟩⟩; omega
      have := ctx.deg12 ctx.s; omega
    · subst hxv
      have hpos : 1 ≤ ctx.d4 x + ctx.d3 x := by
        have := ctx.hb4 blk (mem_filter.mp hblk).1; have := (mem_filter.mp hblk).2
        by_cases h4 : blk.card = 4
        · have : 1 ≤ ctx.d4 x := card_pos.mpr ⟨blk, mem_filter.mpr ⟨(mem_filter.mp hblk).1, h4, hxblk⟩⟩; omega
        · have : 1 ≤ ctx.d3 x := card_pos.mpr ⟨blk, mem_filter.mpr ⟨(mem_filter.mp hblk).1, by omega, hxblk⟩⟩; omega
      have := ctx.deg12 x; omega
  have hc := card_le_card hsub
  rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm hne, mem_univ ctx.s⟩),
    card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin] at hc
  have hW12 : 12 ≤ (ctx.L3.biUnion id).card := ctx.hW12; omega

lemma W0W1_a2_le9 (ctx : CtxH2) :
    3 * (univ.filter fun v : Fin 13 => ctx.d4 v = 0).card +
    (univ.filter fun v : Fin 13 => ctx.d4 v = 1).card +
    (univ.filter fun c : Fin 7 => ctx.a c = 2).card ≤ 9 := by
  have h := magic_w0_w1_a2_bound ctx.L ctx.hsize ctx.hlin ctx.hcov ctx.hb4 ctx.hn4 ctx.c3 ctx.hc3
  have ha : (univ.filter fun c : Fin 7 => ctx.a c = 2) =
      (univ.filter fun c : Fin 7 => ((ctx.L.filter fun b => 3 ≤ b.card).attach.filter fun A => ctx.c3 A = c ∧ A.1.card = 4).card = 2) := by
    ext c; simp only [mem_filter, mem_univ, true_and, ctx.ha_def c]
  rw [ha]; exact h

lemma sum_w_eq_35 (ctx : CtxH2) : ∑ c : Fin 7, ctx.w c = 35 := by
  calc ∑ c : Fin 7, ctx.w c = ∑ c : Fin 7, (4 * ctx.a c + 3 * ctx.b c) := sum_congr rfl fun c _ => ctx.hw_ab c
    _ = 4 * ∑ c : Fin 7, ctx.a c + 3 * ∑ c : Fin 7, ctx.b c := by rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    _ = 35 := by rw [ctx.hsum_a, ctx.hsum_b]

lemma heavy_profile_5 (ctx : CtxH2) :
    1 ≤ ctx.Heavy.card ∧
    (ctx.Heavy.card = 1 → 12 ≤ ∑ c ∈ ctx.Heavy, ctx.w c) ∧
    (ctx.Heavy.card = 2 → 15 ≤ ∑ c ∈ ctx.Heavy, ctx.w c) ∧
    (ctx.Heavy.card = 3 → 19 ≤ ∑ c ∈ ctx.Heavy, ctx.w c ∧ ∀ c ∈ ctx.Heavy, ctx.w c ≤ 8) := by
  have hu : ctx.Light ∪ ctx.Heavy = univ := by
    ext c; simp only [Light, Heavy, mem_union, mem_filter, mem_univ, true_and, iff_true]; exact ctx.hw_split c
  have hd : Disjoint ctx.Light ctx.Heavy := disjoint_left.mpr fun c h1 h2 => by
    have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hsum : ∑ c ∈ ctx.Light, ctx.w c + ∑ c ∈ ctx.Heavy, ctx.w c = 35 := by
    rw [← sum_union hd, hu]; exact ctx.sum_w_eq_35
  have hL_le : ∑ c ∈ ctx.Light, ctx.w c ≤ 4 * ctx.Light.card := by
    calc _ ≤ ∑ _c ∈ ctx.Light, 4 := sum_le_sum fun c hc => (mem_filter.mp hc).2
      _ = 4 * ctx.Light.card := by simp [mul_comm]
  have hL_le_a : ∑ c ∈ ctx.Light, ctx.w c ≤ 3 * ctx.Light.card + 5 := by
    have haL : ∑ c ∈ ctx.Light, ctx.a c ≤ 5 := by
      have := sum_le_sum_of_subset (f := ctx.a) (subset_univ ctx.Light)
      rw [ctx.hsum_a] at this; exact this
    have habL : ∑ c ∈ ctx.Light, (ctx.a c + ctx.b c) = ctx.Light.card := by
      calc _ = ∑ _c ∈ ctx.Light, 1 := sum_congr rfl fun c hc => by
            have := ctx.hlight_sing c (mem_filter.mp hc).2; have := ctx.hcnt_ab c; omega
        _ = ctx.Light.card := by simp
    have hwL : ∑ c ∈ ctx.Light, ctx.w c = 3 * ∑ c ∈ ctx.Light, (ctx.a c + ctx.b c) + ∑ c ∈ ctx.Light, ctx.a c := by
      rw [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun c _ => by have := ctx.hw_ab c; omega
    omega
  have hLH7 := ctx.light_add_heavy
  have hH_ge1 : 1 ≤ ctx.Heavy.card := by
    by_contra h0
    have hL7 : ctx.Light.card = 7 := by omega
    have hH0 : ctx.Heavy = ∅ := card_eq_zero.mp (by omega)
    rw [hH0, sum_empty] at hsum; omega
  refine ⟨hH_ge1, fun h1 => by omega, fun h2 => by omega, fun h3 => ⟨by omega, ?_⟩⟩
  intro c hcH
  have hcnt_sum : ∑ x : Fin 7, (ctx.a x + ctx.b x) = 10 := by rw [sum_add_distrib, ctx.hsum_a, ctx.hsum_b]
  have hH2 : ∀ x ∈ ctx.Heavy, 2 ≤ ctx.a x + ctx.b x := fun x hx => by
    have := (mem_filter.mp hx).2; have := ctx.hw_ab x; omega
  have hL1 : ∀ x ∈ ctx.Light, 1 ≤ ctx.a x + ctx.b x := fun x _ => by
    have := ctx.hw_ab x; have := ctx.hw_ge3 x; omega
  have hsum_er : 8 ≤ ∑ x ∈ univ.erase c, (ctx.a x + ctx.b x) := by
    have hsp : ∑ x ∈ univ.erase c, (ctx.a x + ctx.b x) =
        ∑ x ∈ ctx.Heavy.erase c, (ctx.a x + ctx.b x) + ∑ x ∈ ctx.Light, (ctx.a x + ctx.b x) := by
      have hu2 : ctx.Heavy.erase c ∪ ctx.Light = univ.erase c := by
        ext x; simp only [mem_union, mem_erase, mem_univ, and_true]
        constructor
        · rintro (⟨hne, _⟩ | hxL)
          · exact hne
          · intro hEq; subst hEq; exact disjoint_left.mp hd hxL hcH
        · intro hne
          rcases mem_union.mp (hu.symm ▸ mem_univ x) with hxL | hxH
          · exact Or.inr hxL
          · exact Or.inl ⟨hne, hxH⟩
      have hd2 : Disjoint (ctx.Heavy.erase c) ctx.Light :=
        disjoint_left.mpr fun x h1 h2 => disjoint_left.mp hd h2 (mem_of_mem_erase h1)
      rw [← sum_union hd2, hu2]
    have hA : 2 * (ctx.Heavy.erase c).card ≤ ∑ x ∈ ctx.Heavy.erase c, (ctx.a x + ctx.b x) := by
      calc _ = ∑ _x ∈ ctx.Heavy.erase c, 2 := by simp [mul_comm]
        _ ≤ _ := sum_le_sum fun x hx => hH2 x (mem_of_mem_erase hx)
    have hB : ctx.Light.card ≤ ∑ x ∈ ctx.Light, (ctx.a x + ctx.b x) := by
      calc _ = ∑ _x ∈ ctx.Light, 1 := by simp
        _ ≤ _ := sum_le_sum hL1
    rw [card_erase_of_mem hcH, h3] at hA; omega
  have hsp := add_sum_erase univ (fun x => ctx.a x + ctx.b x) (mem_univ c)
  have hcab : ctx.a c + ctx.b c ≤ 2 := by omega
  have := ctx.hw_ab c; have := ctx.ha_le2 c; omega

lemma peel_all_w11 (ctx : CtxH2) {U : Finset (Fin 7)} (hUne : U.Nonempty)
    (hall11 : ∀ c ∈ U, ctx.w c = 11) : ∃ c ∈ U, ctx.CanLast U c := by
  obtain ⟨c, hcU⟩ := hUne
  refine ⟨c, hcU, Or.inr (Or.inl ⟨hall11 c hcU, fun v hvA => ?_⟩)⟩
  have hU1 : U = {c} := by
    ext c'; simp only [mem_singleton]; constructor
    · intro hc'U
      by_contra hne
      have h2le : 2 ≤ (univ.filter fun x : Fin 7 => 11 ≤ ctx.w x).card := by
        have hsub : ({c, c'} : Finset (Fin 7)) ⊆ univ.filter fun x => 11 ≤ ctx.w x :=
          insert_subset (mem_filter.mpr ⟨mem_univ c, by have := hall11 c hcU; omega⟩)
            (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ c', by have := hall11 c' hc'U; omega⟩))
        have := card_le_card hsub; rw [card_pair (Ne.symm hne)] at this; exact this
      have := ctx.h11_le1; omega
    · rintro rfl; exact hcU
  have hp0 : ctx.pastA U c v = 0 := by
    rw [pastA, hU1, card_eq_zero, eq_empty_iff_forall_notMem]
    intro x hx; have := mem_singleton.mp (mem_filter.mp hx).1; exact (mem_filter.mp hx).2.1 this
  rw [ctx.loss_eq_pastA, hp0, add_zero]
  exact (ctx.hAval c v hvA).2

set_option maxHeartbeats 800000 in
lemma peel_P_le3 (ctx : CtxH2) {U : Finset (Fin 7)} (hUsub : U ⊆ ctx.Active)
    (hUne : U.Nonempty) (hP3 : ctx.P.card ≤ 3) : ∃ c ∈ U, ctx.CanLast U c := by
  by_contra hno; push Not at hno
  by_cases hall11 : ∀ c ∈ U, ctx.w c = 11
  · obtain ⟨c, hcU, hcl⟩ := ctx.peel_all_w11 hUne hall11; exact hno c hcU hcl
  push Not at hall11
  obtain ⟨c0, hc0U, hc0_ne11⟩ := hall11
  have hnoLight : ∀ c ∈ U, 6 ≤ ctx.w c := fun c hcU => by
    rcases ctx.hw_split c with hw4 | hw6
    · exfalso
      have hW7 : 7 ≤ ctx.W c := ctx.W_ge_7_of_stuck hcU (hno c hcU)
      have hAle3 : (ctx.A c).card ≤ 3 := (card_le_card (ctx.hAsub c)).trans hP3
      have hW_eq7 : ctx.W c = 7 := by dsimp only [W] at hW7 ⊢; omega
      have hA_eqP : ctx.A c = ctx.P := eq_of_subset_of_card_le (ctx.hAsub c) (by dsimp only [W] at hW_eq7; omega)
      have hsA : ctx.s ∈ ctx.A c := hA_eqP ▸ ctx.hFsub ctx.hsF
      exact (ctx.stuck_W7_char hcU hW_eq7 (hno c hcU) ctx.s hsA).2.1 ctx.hsF
    · exact hw6
  have hL_out : ∀ c_L ∈ ctx.Light, c_L ∉ U ∧ ctx.W c_L ≤ 7 := fun c_L hcL => by
    have hw4 : ctx.w c_L ≤ 4 := (mem_filter.mp hcL).2
    have hnotU : c_L ∉ U := fun h => by have := hnoLight c_L h; omega
    have hAle3 : (ctx.A c_L).card ≤ 3 := (card_le_card (ctx.hAsub c_L)).trans hP3
    exact ⟨hnotU, by dsimp only [W]; omega⟩
  have hc0_H : 6 ≤ ctx.w c0 := hnoLight c0 hc0U
  have hc0_le10 : ctx.w c0 ≤ 10 := by have := ctx.w_le11_of_active (hUsub hc0U); omega
  have hW0_ge7 : 7 ≤ ctx.W c0 := ctx.W_ge_7_of_stuck hc0U (hno c0 hc0U)
  by_cases hW0_7 : ctx.W c0 = 7
  · obtain ⟨v, hvA⟩ := (mem_filter.mp (hUsub hc0U)).2
    have hst := ctx.stuck_W7_char hc0U hW0_7 (hno c0 hc0U) v hvA
    obtain ⟨cL, hcL⟩ := card_pos.mp (by have := ctx.light_ge4; omega : 0 < ctx.Light.card)
    have hwL4 : ctx.w cL ≤ 4 := (mem_filter.mp hcL).2
    have hLnotU : cL ∉ U := (hL_out cL hcL).1
    have hvSL : v ∉ ctx.S cL := by
      intro hvS
      have h1 : 1 ≤ (univ.filter fun c' : Fin 7 => c' ≠ c0 ∧ v ∈ ctx.S c' ∧
          (ctx.w c' ≤ 4 ∨ ∃ A : ↑ctx.L3, ctx.c3 A = c' ∧ v ∈ A.1 ∧ ctx.w c0 + A.1.card < ctx.w c')).card :=
        card_pos.mpr ⟨cL, mem_filter.mpr ⟨mem_univ cL, fun h => hLnotU (h ▸ hc0U), hvS, Or.inl hwL4⟩⟩
      have h2 := ctx.Hbonus_ge_light_and_heavy v c0; omega
    have hvAL : v ∉ ctx.A cL := by
      intro hvA'
      have hpos : 1 ≤ ctx.saved U v := card_pos.mpr ⟨cL, mem_filter.mpr ⟨mem_univ cL, hLnotU, hvA'⟩⟩
      omega
    have havL : 1 ≤ ctx.avail v cL := by have := ctx.avail_light_ge2 (ctx.hAsub c0 hvA) hwL4 hvSL; omega
    have hWL7 : 7 ≤ ctx.W cL := by
      have hm := (ctx.hmove c0 cL v hvA hvSL hvAL havL).2.1 hc0_H hwL4
      dsimp only [W] at hW0_7 ⊢; omega
    have hAL_eqP : ctx.A cL = ctx.P := eq_of_subset_of_card_le (ctx.hAsub cL) (by dsimp only [W] at hWL7; omega)
    exact hvAL (hAL_eqP ▸ ctx.hAsub c0 hvA)
  · have hW0_8 : 8 ≤ ctx.W c0 := by omega
    have hdb : ∀ v ∈ ctx.A c0, ctx.Light.card ≤ ctx.Hbonus v c0 + ctx.saved U v := fun v hvA => by
      have hsub : ctx.Light ⊆ univ.filter fun c' : Fin 7 => c' ∉ U ∧ ctx.w c' ≤ 4 ∧
          (ctx.W c' + 2 ≤ ctx.W c0 ∨ (6 ≤ ctx.w c0 ∧ ctx.W c' + 1 ≤ ctx.W c0)) := fun cL hcL =>
        mem_filter.mpr ⟨mem_univ cL, (hL_out cL hcL).1, (mem_filter.mp hcL).2, Or.inr ⟨hc0_H, by have := (hL_out cL hcL).2; omega⟩⟩
      exact (card_le_card hsub).trans (ctx.double_bonus_of_light_out hc0U hvA)
    have hA0_le3 : (ctx.A c0).card ≤ 3 := (card_le_card (ctx.hAsub c0)).trans hP3
    have hLadd : ctx.Light.card + 7 ≤ ctx.W c0 := by
      by_contra hlt
      refine hno c0 hc0U (Or.inl fun b => ?_)
      by_cases hbr : (ctx.A c0).card ≤ b
      · exact (card_le_card (filter_subset _ _)).trans hbr
      · have h0 : ((ctx.A c0).filter fun v => ctx.score U c0 v ≤ b).card = 0 := by
          rw [card_eq_zero, eq_empty_iff_forall_notMem]
          intro v hv
          have h1 := ctx.master_score hc0U (mem_filter.mp hv).1
          have h2 := hdb v (mem_filter.mp hv).1
          have h4 := (mem_filter.mp hv).2; dsimp only [W] at hlt; omega
        omega
    obtain ⟨hH1, hH1_12, _, hH3_f⟩ := ctx.heavy_profile_5
    have hLH7 := ctx.light_add_heavy
    have hHle3 := ctx.heavy_le3
    have hL_le5 : ctx.Light.card ≤ 5 := by
      by_contra hgt
      have hHeq1 : ctx.Heavy.card = 1 := by omega
      have hHc0 : ctx.Heavy = {c0} :=
        (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ c0, hc0_H⟩)) (by rw [card_singleton]; exact hHeq1.le)).symm
      have h12 := hH1_12 hHeq1
      rw [hHc0, sum_singleton] at h12; omega
    by_cases hL4 : ctx.Light.card = 4
    · -- Heavy.card = 3 => w c0 <= 8 => W c0 = 11, w c0 = 8, |A c0| = 3 = P => s ∈ A c0 ∩ F gives (2, 2, 3) staircase!
      have hH3 : ctx.Heavy.card = 3 := by omega
      have hw0_8 : ctx.w c0 ≤ 8 := (hH3_f hH3).2 c0 (mem_filter.mpr ⟨mem_univ c0, hc0_H⟩)
      have hW0_11 : ctx.W c0 = 11 := by dsimp only [W] at hLadd ⊢; omega
      have hA0_eqP : ctx.A c0 = ctx.P := eq_of_subset_of_card_le (ctx.hAsub c0) (by dsimp only [W] at hW0_11; omega)
      have hsA : ctx.s ∈ ctx.A c0 := hA0_eqP ▸ ctx.hFsub ctx.hsF
      refine hno c0 hc0U (Or.inl fun b => ?_)
      by_cases hbr : (ctx.A c0).card ≤ b
      · exact (card_le_card (filter_subset _ _)).trans hbr
      · by_cases hb2 : b = 2
        · have hsub : (ctx.A c0).filter (fun v => ctx.score U c0 v ≤ b) ⊆ (ctx.A c0).erase ctx.s := fun v hv => by
            refine mem_erase.mpr ⟨fun h => ?_, (mem_filter.mp hv).1⟩
            subst h
            have h1 := ctx.master_score hc0U hsA; rw [if_pos ctx.hsF] at h1
            have h2 := hdb ctx.s hsA; have h4 := (mem_filter.mp hv).2
            dsimp only [W] at hW0_11; omega
          have hc := card_le_card hsub; rw [card_erase_of_mem hsA] at hc; dsimp only [W] at hW0_11; omega
        · have h0 : ((ctx.A c0).filter fun v => ctx.score U c0 v ≤ b).card = 0 := by
            rw [card_eq_zero, eq_empty_iff_forall_notMem]
            intro v hv
            have h1 := ctx.master_score hc0U (mem_filter.mp hv).1
            have h2 := hdb v (mem_filter.mp hv).1; have h4 := (mem_filter.mp hv).2
            dsimp only [W] at hW0_11; omega
          omega
    · -- Light.card = 5 => Heavy.card = 2 => 12 <= W c0 <= 13, w c0 in {9, 10}!
      have hL5 : ctx.Light.card = 5 := by omega
      have hH2 : ctx.Heavy.card = 2 := by omega
      have hW0_12 : 12 ≤ ctx.W c0 := by omega
      have hc0H : c0 ∈ ctx.Heavy := mem_filter.mpr ⟨mem_univ c0, hc0_H⟩
      have her1 : (ctx.Heavy.erase c0).card = 1 := by rw [card_erase_of_mem hc0H, hH2]
      obtain ⟨c1, hc1_eq⟩ := card_eq_one.mp her1
      have hc1_mem : c1 ∈ ctx.Heavy.erase c0 := hc1_eq ▸ mem_singleton_self c1
      have hc1_ne : c1 ≠ c0 := (mem_erase.mp hc1_mem).1
      have hc1_H : c1 ∈ ctx.Heavy := mem_of_mem_erase hc1_mem
      have hHeq : ctx.Heavy = {c0, c1} := by
        ext c; simp only [mem_insert, mem_singleton]; constructor
        · intro hc; by_cases h : c = c0; exact Or.inl h; exact Or.inr (mem_singleton.mp (hc1_eq ▸ mem_erase.mpr ⟨h, hc⟩))
        · rintro (rfl | rfl); exact hc0H; exact hc1_H
      have hA0_tight : ∀ v ∈ ctx.A c0, ctx.d4 v = 0 ∧ 2 * ctx.d4 v + ctx.d3 v + (if v ∈ ctx.F then 1 else 0) + ctx.pastA U c0 v ≤ 1 := fun v hvA => by
        have hd5 : 5 ≤ ctx.Hbonus v c0 + ctx.saved U v := by have := hdb v hvA; omega
        have hHb := ctx.Hbonus_le_dL3 v c0
        have hps := ctx.pastA_add_saved hc0U hvA
        have hnd := ctx.hneed_def v; rw [if_pos (ctx.hAsub c0 hvA)] at hnd
        change ctx.need v = if v ∈ ctx.F then ctx.d2 v - 6 else ctx.d2 v - 5 at hnd
        have h12 := ctx.deg12 v
        split_ifs at hnd ⊢ <;> omega
      have hw1_le8_of_w0_10 : ctx.w c0 = 10 → (∀ c, ctx.a c ≤ 1) → ctx.w c1 ≤ 8 := fun hw10 ha1 => by
        have ha0_1 : ctx.a c0 = 1 := by have := ctx.hw_ab c0; have := ha1 c0; omega
        have hb0_2 : ctx.b c0 = 2 := by have := ctx.hw_ab c0; omega
        have hsum_wL : ∑ c ∈ ctx.Light, ctx.w c + (ctx.w c0 + ctx.w c1) = 35 := by
          have hu : ctx.Light ∪ ctx.Heavy = univ := by
            ext c; simp only [Light, Heavy, mem_union, mem_filter, mem_univ, true_and, iff_true]; exact ctx.hw_split c
          have hd : Disjoint ctx.Light ctx.Heavy := disjoint_left.mpr fun c h1 h2 => by
            have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
          have := ctx.sum_w_eq_35
          rw [← hu, sum_union hd, hHeq, sum_pair hc1_ne.symm] at this; exact this
        have hsum_bH : ctx.b c0 + ctx.b c1 + ∑ c ∈ ctx.Light, ctx.b c = 5 := by
          have hu : ctx.Light ∪ ctx.Heavy = univ := by
            ext c; simp only [Light, Heavy, mem_union, mem_filter, mem_univ, true_and, iff_true]; exact ctx.hw_split c
          have hd : Disjoint ctx.Light ctx.Heavy := disjoint_left.mpr fun c h1 h2 => by
            have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
          have := ctx.hsum_b
          rw [← hu, sum_union hd, hHeq, sum_pair hc1_ne.symm] at this; omega
        have hsum_aH : ctx.a c0 + ctx.a c1 + ∑ c ∈ ctx.Light, ctx.a c = 5 := by
          have hu : ctx.Light ∪ ctx.Heavy = univ := by
            ext c; simp only [Light, Heavy, mem_union, mem_filter, mem_univ, true_and, iff_true]; exact ctx.hw_split c
          have hd : Disjoint ctx.Light ctx.Heavy := disjoint_left.mpr fun c h1 h2 => by
            have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
          have := ctx.hsum_a
          rw [← hu, sum_union hd, hHeq, sum_pair hc1_ne.symm] at this; omega
        have hLab : ∑ c ∈ ctx.Light, (ctx.a c + ctx.b c) = 5 := by
          calc _ = ∑ _c ∈ ctx.Light, 1 := sum_congr rfl fun c hc => by
                have := ctx.hlight_sing c (mem_filter.mp hc).2; have := ctx.hcnt_ab c; omega
            _ = 5 := by simp [hL5]
        rw [sum_add_distrib] at hLab
        have := ctx.hw_ab c1; have := ha1 c1; omega
      by_cases hsA : ctx.s ∈ ctx.A c0
      · -- s ∈ A c0! By hA0_tight, d4 s = 0, d3 s = 0, d2 s = 12, pastA s = 0!
        have hst := hA0_tight ctx.s hsA
        rw [if_pos ctx.hsF] at hst
        have hds12 : ctx.d2 ctx.s = 12 := by have := ctx.deg12 ctx.s; omega
        by_cases hW0_12eq : ctx.W c0 = 12
        · refine hno c0 hc0U (Or.inl fun b => ?_)
          by_cases hbr : (ctx.A c0).card ≤ b
          · exact (card_le_card (filter_subset _ _)).trans hbr
          · by_cases hbe : b = (ctx.A c0).card - 1
            · have hsub : (ctx.A c0).filter (fun v => ctx.score U c0 v ≤ b) ⊆ (ctx.A c0).erase ctx.s := fun v hv => by
                refine mem_erase.mpr ⟨fun h => ?_, (mem_filter.mp hv).1⟩
                subst h
                have h1 := ctx.master_score hc0U hsA; rw [if_pos ctx.hsF] at h1
                have h2 := hdb ctx.s hsA; have h4 := (mem_filter.mp hv).2
                dsimp only [W] at hW0_12eq; omega
              have hc := card_le_card hsub; rw [card_erase_of_mem hsA] at hc; omega
            · have h0 : ((ctx.A c0).filter fun v => ctx.score U c0 v ≤ b).card = 0 := by
                rw [card_eq_zero, eq_empty_iff_forall_notMem]
                intro v hv
                have h1 := ctx.master_score hc0U (mem_filter.mp hv).1
                have h2 := hdb v (mem_filter.mp hv).1; have h4 := (mem_filter.mp hv).2
                dsimp only [W] at hW0_12eq; omega
              omega
        · -- W c0 = 13 => w c0 = 10, |A c0| = 3 = P => all 3 vertices in W0 => a c <= 1 => w c1 <= 8!
          have hW0_13 : ctx.W c0 = 13 := by have := ctx.W_le_13 c0; omega
          have hw0_10 : ctx.w c0 = 10 := by dsimp only [W] at hW0_13; omega
          have hA0_eqP : ctx.A c0 = ctx.P := eq_of_subset_of_card_le (ctx.hAsub c0) (by dsimp only [W] at hW0_13; omega)
          have hW0_3 : 3 ≤ (univ.filter fun v : Fin 13 => ctx.d4 v = 0).card :=
            (by dsimp only [W] at hW0_13; omega : 3 ≤ (ctx.A c0).card).trans
              (card_le_card fun v hv => mem_filter.mpr ⟨mem_univ v, (hA0_tight v hv).1⟩)
          have ha1 : ∀ c, ctx.a c ≤ 1 := fun c => by
            by_contra hgt
            have ha2 : ctx.a c = 2 := by have := ctx.ha_le2 c; omega
            have h1 : 1 ≤ (univ.filter fun x : Fin 7 => ctx.a x = 2).card := card_pos.mpr ⟨c, mem_filter.mpr ⟨mem_univ c, ha2⟩⟩
            have := ctx.W0W1_a2_le9; omega
          have hw1_8 : ctx.w c1 ≤ 8 := hw1_le8_of_w0_10 hw0_10 ha1
          have hW1_11 : ctx.W c1 ≤ 11 := by
            have hA1_3 : (ctx.A c1).card ≤ 3 := (card_le_card (ctx.hAsub c1)).trans hP3
            dsimp only [W]; omega
          have hsNotS1 : ctx.s ∉ ctx.S c1 := fun h => by
            have hpos : 1 ≤ (univ.filter fun c : Fin 7 => ctx.s ∈ ctx.S c).card :=
              card_pos.mpr ⟨c1, mem_filter.mpr ⟨mem_univ c1, h⟩⟩
            rw [ctx.card_S_mem_eq_dL3 ctx.s] at hpos; omega
          have hsNotA1 : ctx.s ∉ ctx.A c1 := fun h => by
            have hsav5 : 5 ≤ ctx.saved U ctx.s := by
              have := hdb ctx.s hsA; have := ctx.Hbonus_le_dL3 ctx.s c0; omega
            have hnd := ctx.hneed_def ctx.s; rw [if_pos (ctx.hAsub c0 hsA), if_pos ctx.hsF] at hnd
            change ctx.need ctx.s = ctx.d2 ctx.s - 6 at hnd
            have hps := ctx.pastA_add_saved hc0U hsA
            by_cases hc1U : c1 ∈ U
            · have hp1 : 1 ≤ ctx.pastA U c0 ctx.s := card_pos.mpr ⟨c1, mem_filter.mpr ⟨hc1U, hc1_ne, h⟩⟩
              omega
            · have hsav6 : 6 ≤ ctx.saved U ctx.s := by
                have hsub : insert c1 ctx.Light ⊆ univ.filter fun c' : Fin 7 => c' ∉ U ∧ ctx.s ∈ ctx.A c' := by
                  intro c' hc'
                  rcases mem_insert.mp hc' with rfl | hc'L
                  · exact mem_filter.mpr ⟨mem_univ c', hc1U, h⟩
                  · have hL := hL_out c' hc'L
                    have hsnotS' : ctx.s ∉ ctx.S c' := fun hsS => by
                      have hpos : 1 ≤ (univ.filter fun c : Fin 7 => ctx.s ∈ ctx.S c).card :=
                        card_pos.mpr ⟨c', mem_filter.mpr ⟨mem_univ c', hsS⟩⟩
                      rw [ctx.card_S_mem_eq_dL3 ctx.s] at hpos; omega
                    by_contra hnotA'
                    have hnotA2 : ctx.s ∉ ctx.A c' := fun hA' => hnotA' (mem_filter.mpr ⟨mem_univ c', hL.1, hA'⟩)
                    have hav' := ctx.avail_light_ge2 (ctx.hAsub c0 hsA) (mem_filter.mp hc'L).2 hsnotS'
                    have hm := ctx.moveH hsA hsnotS' hnotA2 (by omega) hc0_H (mem_filter.mp hc'L).2; omega
                have hc1nL : c1 ∉ ctx.Light := fun hL => by
                  have := (mem_filter.mp hL).2; have := (mem_filter.mp hc1_H).2; omega
                have hcard := card_le_card hsub
                rw [card_insert_of_notMem hc1nL, hL5] at hcard; exact hcard
              omega
          have hav1 : 1 ≤ ctx.avail ctx.s c1 := by have := ctx.avail_ge_H hsNotS1; omega
          have hm := ctx.move1 hsA hsNotS1 hsNotA1 hav1; omega
      · -- s ∉ A c0 => |A c0| = 2, w c0 = 10, W c0 = 12, P = insert s (A c0), all 3 in W0 => w c1 <= 8!
        have hA0_2 : (ctx.A c0).card = 2 := by
          have hsub : ctx.A c0 ⊆ ctx.P.erase ctx.s := fun v hv => mem_erase.mpr ⟨fun h => hsA (h ▸ hv), ctx.hAsub c0 hv⟩
          have hc := card_le_card hsub; rw [card_erase_of_mem (ctx.hFsub ctx.hsF)] at hc
          dsimp only [W] at hW0_12; omega
        have hw0_10 : ctx.w c0 = 10 := by dsimp only [W] at hW0_12; omega
        have hW0_12eq : ctx.W c0 = 12 := by dsimp only [W]; omega
        obtain ⟨v0, hv0A⟩ := (mem_filter.mp (hUsub hc0U)).2
        have hv0t := hA0_tight v0 hv0A
        have hd2v0 : 10 ≤ ctx.d2 v0 := by have := ctx.deg12 v0; split_ifs at hv0t <;> omega
        have hd4s0 : ctx.d4 ctx.s = 0 := by
          have h1 := ctx.hsmax v0 (ctx.hAsub c0 hv0A); change ctx.d2 v0 ≤ ctx.d2 ctx.s at h1
          have := ctx.deg12 ctx.s; omega
        have hW0_3 : 3 ≤ (univ.filter fun v : Fin 13 => ctx.d4 v = 0).card := by
          have hsub : insert ctx.s (ctx.A c0) ⊆ univ.filter fun v : Fin 13 => ctx.d4 v = 0 :=
            insert_subset (mem_filter.mpr ⟨mem_univ ctx.s, hd4s0⟩)
              (fun v hv => mem_filter.mpr ⟨mem_univ v, (hA0_tight v hv).1⟩)
          have := card_le_card hsub; rw [card_insert_of_notMem hsA, hA0_2] at this; exact this
        have ha1 : ∀ c, ctx.a c ≤ 1 := fun c => by
          by_contra hgt
          have ha2 : ctx.a c = 2 := by have := ctx.ha_le2 c; omega
          have h1 : 1 ≤ (univ.filter fun x : Fin 7 => ctx.a x = 2).card := card_pos.mpr ⟨c, mem_filter.mpr ⟨mem_univ c, ha2⟩⟩
          have := ctx.W0W1_a2_le9; omega
        have hw1_8 : ctx.w c1 ≤ 8 := hw1_le8_of_w0_10 hw0_10 ha1
        have hv0_not_F : v0 ∉ ctx.F := fun hv0F => by
          have := hv0t.2; rw [if_pos hv0F] at this
          have hd2_12 : ctx.d2 v0 = 12 := by have := ctx.deg12 v0; omega
          exact hsA ((ctx.eq_s_of_d2_12 (ctx.hAsub c0 hv0A) hd2_12) ▸ hv0A)
        have hv0_d3_1 : ctx.d3 v0 = 1 := by
          by_contra hne
          have hd30 : ctx.d3 v0 = 0 := by have := hv0t.2; rw [if_neg hv0_not_F] at this; omega
          have hd2_12 : ctx.d2 v0 = 12 := by have := ctx.deg12 v0; omega
          exact hsA ((ctx.eq_s_of_d2_12 (ctx.hAsub c0 hv0A) hd2_12) ▸ hv0A)
        have hv0_allL : ∀ cL ∈ ctx.Light, v0 ∈ ctx.S cL ∨ v0 ∈ ctx.A cL := fun cL hcL => by
          by_contra hneither; push Not at hneither
          have hav := ctx.avail_light_ge2 (ctx.hAsub c0 hv0A) (mem_filter.mp hcL).2 hneither.1
          have hm := ctx.moveH hv0A hneither.1 hneither.2 (by omega) hc0_H (mem_filter.mp hcL).2
          have := (hL_out cL hcL).2; omega
        have hv0_LS_add_LA : (ctx.Light.filter fun cL => v0 ∈ ctx.S cL).card +
            (ctx.Light.filter fun cL => v0 ∈ ctx.A cL).card = 5 := by
          have hu : (ctx.Light.filter fun cL => v0 ∈ ctx.S cL) ∪ (ctx.Light.filter fun cL => v0 ∈ ctx.A cL) = ctx.Light := by
            ext cL; simp only [mem_union, mem_filter]
            exact ⟨fun h => by rcases h with h | h <;> exact h.1, fun hcL => by rcases hv0_allL cL hcL with h | h; exact Or.inl ⟨hcL, h⟩; exact Or.inr ⟨hcL, h⟩⟩
          have hd : Disjoint (ctx.Light.filter fun cL => v0 ∈ ctx.S cL) (ctx.Light.filter fun cL => v0 ∈ ctx.A cL) :=
            disjoint_left.mpr fun cL h1 h2 => (ctx.hAval cL v0 (mem_filter.mp h2).2).1 (mem_filter.mp h1).2
          rw [← card_union_of_disjoint hd, hu, hL5]
        have hv0_LS_le1 : (ctx.Light.filter fun cL => v0 ∈ ctx.S cL).card ≤ 1 := by
          have hsub : ctx.Light.filter (fun cL => v0 ∈ ctx.S cL) ⊆ univ.filter fun c : Fin 7 => v0 ∈ ctx.S c :=
            fun c hc => mem_filter.mpr ⟨mem_univ c, (mem_filter.mp hc).2⟩
          have := (card_le_card hsub).trans (by rw [ctx.card_S_mem_eq_dL3 v0]; omega : (univ.filter fun c : Fin 7 => v0 ∈ ctx.S c).card ≤ 1)
          exact this
        have hv0_LA_le4 : (ctx.Light.filter fun cL => v0 ∈ ctx.A cL).card ≤ 4 := by
          have hsub : insert c0 (ctx.Light.filter fun cL => v0 ∈ ctx.A cL) ⊆ univ.filter fun c : Fin 7 => v0 ∈ ctx.A c :=
            insert_subset (mem_filter.mpr ⟨mem_univ c0, hv0A⟩) (fun c hc => mem_filter.mpr ⟨mem_univ c, (mem_filter.mp hc).2⟩)
          have hc0n : c0 ∉ ctx.Light.filter fun cL => v0 ∈ ctx.A cL := fun h => by
            have := (mem_filter.mp (mem_filter.mp h).1).2; omega
          have hc := card_le_card hsub
          rw [card_insert_of_notMem hc0n, ctx.hAdeg v0 (ctx.hAsub c0 hv0A)] at hc
          have hnd := ctx.hneed_def v0; rw [if_pos (ctx.hAsub c0 hv0A), if_neg hv0_not_F] at hnd
          change ctx.need v0 = ctx.d2 v0 - 5 at hnd; have := ctx.deg12 v0; omega
        have hv0_LS_1 : (ctx.Light.filter fun cL => v0 ∈ ctx.S cL).card = 1 := by omega
        have hv0_LA_4 : (ctx.Light.filter fun cL => v0 ∈ ctx.A cL).card = 4 := by omega
        have hv0_notS1 : v0 ∉ ctx.S c1 := fun hS1 => by
          have hc1n : c1 ∉ ctx.Light.filter fun cL => v0 ∈ ctx.S cL := fun h => by
            have := (mem_filter.mp (mem_filter.mp h).1).2; have := (mem_filter.mp hc1_H).2; omega
          have hsub : insert c1 (ctx.Light.filter fun cL => v0 ∈ ctx.S cL) ⊆ univ.filter fun c : Fin 7 => v0 ∈ ctx.S c :=
            insert_subset (mem_filter.mpr ⟨mem_univ c1, hS1⟩) (fun c hc => mem_filter.mpr ⟨mem_univ c, (mem_filter.mp hc).2⟩)
          have hc := card_le_card hsub
          rw [card_insert_of_notMem hc1n, hv0_LS_1, ctx.card_S_mem_eq_dL3 v0] at hc; omega
        have hv0_notA1 : v0 ∉ ctx.A c1 := fun hA1 => by
          have hc1n : c1 ∉ insert c0 (ctx.Light.filter fun cL => v0 ∈ ctx.A cL) := fun h => by
            rcases mem_insert.mp h with rfl | hL
            · exact hc1_ne rfl
            · have := (mem_filter.mp (mem_filter.mp hL).1).2; have := (mem_filter.mp hc1_H).2; omega
          have hc0n : c0 ∉ ctx.Light.filter fun cL => v0 ∈ ctx.A cL := fun h => by
            have := (mem_filter.mp (mem_filter.mp h).1).2; omega
          have hsub : insert c1 (insert c0 (ctx.Light.filter fun cL => v0 ∈ ctx.A cL)) ⊆ univ.filter fun c : Fin 7 => v0 ∈ ctx.A c :=
            insert_subset (mem_filter.mpr ⟨mem_univ c1, hA1⟩)
              (insert_subset (mem_filter.mpr ⟨mem_univ c0, hv0A⟩) (fun c hc => mem_filter.mpr ⟨mem_univ c, (mem_filter.mp hc).2⟩))
          have hc := card_le_card hsub
          rw [card_insert_of_notMem hc1n, card_insert_of_notMem hc0n, hv0_LA_4, ctx.hAdeg v0 (ctx.hAsub c0 hv0A)] at hc
          have hnd := ctx.hneed_def v0; rw [if_pos (ctx.hAsub c0 hv0A), if_neg hv0_not_F] at hnd
          change ctx.need v0 = ctx.d2 v0 - 5 at hnd; have := ctx.deg12 v0; omega
        have hav1 : 1 ≤ ctx.avail v0 c1 := by have := ctx.avail_ge_H hv0_notS1; omega
        have hm := ctx.move1 hv0A hv0_notS1 hv0_notA1 hav1
        have hA1_le2 : (ctx.A c1).card ≤ 2 := by
          have hsub : ctx.A c1 ⊆ ctx.P.erase v0 := fun x hx => mem_erase.mpr ⟨fun h => hv0_notA1 (h ▸ hx), ctx.hAsub c1 hx⟩
          have hc := card_le_card hsub; rw [card_erase_of_mem (ctx.hAsub c0 hv0A)] at hc; omega
        dsimp only [W] at hm hW0_12eq; omega

lemma sumW_eq_need (ctx : CtxH2) : ∑ c : Fin 7, ctx.W c = 35 + ∑ v ∈ ctx.P, ctx.need v := by
  have h1 : ∑ c : Fin 7, ctx.W c = ∑ c : Fin 7, ctx.w c + ∑ c : Fin 7, (ctx.A c).card := by
    dsimp only [W]; exact sum_add_distrib
  have h2 : ∑ c : Fin 7, (ctx.A c).card = ∑ v ∈ ctx.P, ctx.need v := by
    calc ∑ c : Fin 7, (ctx.A c).card
        = ∑ c : Fin 7, ∑ v ∈ ctx.P, (if v ∈ ctx.A c then 1 else 0) :=
          sum_congr rfl fun c _ => by
            rw [sum_boole, Nat.cast_id]; congr 1; ext v; simp only [mem_filter]
            exact ⟨fun hv => ⟨ctx.hAsub c hv, hv⟩, fun h => h.2⟩
      _ = ∑ v ∈ ctx.P, ∑ c : Fin 7, (if v ∈ ctx.A c then 1 else 0) := sum_comm
      _ = ∑ v ∈ ctx.P, ctx.need v := sum_congr rfl fun v hv => by
            rw [sum_boole, Nat.cast_id]; exact ctx.hAdeg v hv
  rw [h1, ctx.sum_w_eq_35, h2]

lemma sumW_le_of_d2s (ctx : CtxH2) {k : ℕ} (hk : 6 ≤ k) (hds : ctx.d2 ctx.s ≤ k) :
    ∑ c : Fin 7, ctx.W c + ctx.F.card ≤ 35 + (k - 5) * ctx.P.card := by
  rw [ctx.sumW_eq_need]
  have hFsum : ctx.F.card = ∑ v ∈ ctx.P, (if v ∈ ctx.F then 1 else 0) := by
    rw [sum_boole, Nat.cast_id]; congr 1; ext v; simp only [mem_filter]
    exact ⟨fun hv => ⟨ctx.hFsub hv, hv⟩, fun h => h.2⟩
  rw [hFsum, add_assoc, ← sum_add_distrib]
  have hle : ∑ v ∈ ctx.P, (ctx.need v + if v ∈ ctx.F then 1 else 0) ≤ ∑ _v ∈ ctx.P, (k - 5) :=
    sum_le_sum fun v hv => by
      have hnd := ctx.hneed_def v; rw [if_pos hv] at hnd
      change ctx.need v = if v ∈ ctx.F then ctx.d2 v - 6 else ctx.d2 v - 5 at hnd
      have hdv := ctx.hsmax v hv; change ctx.d2 v ≤ ctx.d2 ctx.s at hdv
      have hd6 := ctx.P_d2_ge6 hv
      split_ifs at hnd ⊢ <;> omega
  simp only [sum_const, smul_eq_mul, mul_comm] at hle; omega

lemma two_W0P_add_P_le9 (ctx : CtxH2) :
    2 * (ctx.P.filter fun v => ctx.d4 v = 0).card + ctx.P.card ≤ 9 := by
  have hP_split : (ctx.P.filter fun v => ctx.d4 v = 0).card + (ctx.P.filter fun v => ctx.d4 v = 1).card = ctx.P.card := by
    have hu : (ctx.P.filter fun v => ctx.d4 v = 0) ∪ (ctx.P.filter fun v => ctx.d4 v = 1) = ctx.P := by
      ext v; simp only [mem_union, mem_filter]; constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hv; have := ctx.P_q_le3 hv; by_cases h0 : ctx.d4 v = 0; exact Or.inl ⟨hv, h0⟩; exact Or.inr ⟨hv, by omega⟩
    have hd : Disjoint (ctx.P.filter fun v => ctx.d4 v = 0) (ctx.P.filter fun v => ctx.d4 v = 1) :=
      disjoint_left.mpr fun v h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    rw [← card_union_of_disjoint hd, hu]
  have hW0_le : (ctx.P.filter fun v => ctx.d4 v = 0).card ≤ (univ.filter fun v : Fin 13 => ctx.d4 v = 0).card :=
    card_le_card fun v hv => mem_filter.mpr ⟨mem_univ v, (mem_filter.mp hv).2⟩
  have hW1_le : (ctx.P.filter fun v => ctx.d4 v = 1).card ≤ (univ.filter fun v : Fin 13 => ctx.d4 v = 1).card :=
    card_le_card fun v hv => mem_filter.mpr ⟨mem_univ v, (mem_filter.mp hv).2⟩
  have h9 := ctx.W0W1_a2_le9; omega

lemma F_ge3_of_P7 (ctx : CtxH2) (hP7 : ctx.P.card = 7) : 3 ≤ ctx.F.card := by
  have hW01 : (ctx.P.filter fun v => ctx.d4 v = 0).card ≤ 1 := by have := ctx.two_W0P_add_P_le9; omega
  have hD4P : 6 ≤ ∑ v ∈ ctx.P, ctx.d4 v := by
    have h1 : (ctx.P.filter fun v => ctx.d4 v = 1).card ≤ ∑ v ∈ ctx.P, ctx.d4 v := by
      calc _ = ∑ _v ∈ ctx.P.filter fun v => ctx.d4 v = 1, 1 := by simp
        _ ≤ ∑ v ∈ ctx.P.filter fun v => ctx.d4 v = 1, ctx.d4 v := sum_le_sum fun v hv => by have := (mem_filter.mp hv).2; omega
        _ ≤ ∑ v ∈ ctx.P, ctx.d4 v := sum_le_sum_of_subset (filter_subset _ _)
    have hP_split : (ctx.P.filter fun v => ctx.d4 v = 0).card + (ctx.P.filter fun v => ctx.d4 v = 1).card = ctx.P.card := by
      have hu : (ctx.P.filter fun v => ctx.d4 v = 0) ∪ (ctx.P.filter fun v => ctx.d4 v = 1) = ctx.P := by
        ext v; simp only [mem_union, mem_filter]; constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro hv; have := ctx.P_q_le3 hv; by_cases h0 : ctx.d4 v = 0; exact Or.inl ⟨hv, h0⟩; exact Or.inr ⟨hv, by omega⟩
      have hd : Disjoint (ctx.P.filter fun v => ctx.d4 v = 0) (ctx.P.filter fun v => ctx.d4 v = 1) :=
        disjoint_left.mpr fun v h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
      rw [← card_union_of_disjoint hd, hu]
    omega
  let L4 := ctx.L.filter fun b => b.card = 4
  have hdc : ∑ b ∈ L4, (b ∩ ctx.P).card = ∑ v ∈ ctx.P, ctx.d4 v := by
    calc ∑ b ∈ L4, (b ∩ ctx.P).card = ∑ b ∈ L4, ∑ v ∈ ctx.P, (if v ∈ b then 1 else 0) :=
          sum_congr rfl fun b _ => by rw [sum_boole, Nat.cast_id]; congr 1; ext v; simp [and_comm]
      _ = ∑ v ∈ ctx.P, ∑ b ∈ L4, (if v ∈ b then 1 else 0) := sum_comm
      _ = ∑ v ∈ ctx.P, ctx.d4 v := sum_congr rfl fun v _ => by
          rw [sum_boole, Nat.cast_id]; dsimp only [d4]; congr 1; ext b; simp [L4, and_assoc]
  have hex2 : ∃ b ∈ L4, 2 ≤ (b ∩ ctx.P).card := by
    by_contra hall; push Not at hall
    have : ∑ b ∈ L4, (b ∩ ctx.P).card ≤ ∑ _b ∈ L4, 1 := sum_le_sum fun b hb => by have := hall b hb; omega
    simp only [sum_const, smul_eq_mul] at this
    have hL4_5 : L4.card = 5 := ctx.hn4; omega
  obtain ⟨b, hbL4, hb2⟩ := hex2
  rcases ctx.hF_blk b hbL4 hb2 with heq | hge <;> omega

lemma heavy3_sum_w_eq (ctx : CtxH2) (hH3 : ctx.Heavy.card = 3) :
    ∑ c ∈ ctx.Heavy, ctx.w c = 18 + ∑ c ∈ ctx.Heavy, ctx.a c ∧ 1 ≤ ∑ c ∈ ctx.Heavy, ctx.a c := by
  have hu : ctx.Light ∪ ctx.Heavy = univ := by
    ext c; simp only [Light, Heavy, mem_union, mem_filter, mem_univ, true_and, iff_true]; exact ctx.hw_split c
  have hd : Disjoint ctx.Light ctx.Heavy := disjoint_left.mpr fun c h1 h2 => by
    have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hL4 : ctx.Light.card = 4 := by have := ctx.light_add_heavy; omega
  have hcnt_sum : ∑ c : Fin 7, (ctx.a c + ctx.b c) = 10 := by rw [sum_add_distrib, ctx.hsum_a, ctx.hsum_b]
  have hLab : ∑ c ∈ ctx.Light, (ctx.a c + ctx.b c) = 4 := by
    calc _ = ∑ _c ∈ ctx.Light, 1 := sum_congr rfl fun c hc => by
          have := ctx.hlight_sing c (mem_filter.mp hc).2; have := ctx.hcnt_ab c; omega
      _ = 4 := by simp [hL4]
  have hHab : ∑ c ∈ ctx.Heavy, (ctx.a c + ctx.b c) = 6 := by
    rw [← hu, sum_union hd] at hcnt_sum; omega
  have hwH : ∑ c ∈ ctx.Heavy, ctx.w c = 3 * ∑ c ∈ ctx.Heavy, (ctx.a c + ctx.b c) + ∑ c ∈ ctx.Heavy, ctx.a c := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun c _ => by have := ctx.hw_ab c; omega
  have haL_le4 : ∑ c ∈ ctx.Light, ctx.a c ≤ 4 := by
    calc _ ≤ ∑ c ∈ ctx.Light, (ctx.a c + ctx.b c) := sum_le_sum fun c _ => by omega
      _ = 4 := hLab
  have ha_split : ∑ c ∈ ctx.Light, ctx.a c + ∑ c ∈ ctx.Heavy, ctx.a c = 5 := by
    rw [← sum_union hd, hu]; exact ctx.hsum_a
  omega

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

lemma heavy3_ab_eq2 (ctx : CtxH2) (hH3 : ctx.Heavy.card = 3) (c : Fin 7) (hcH : c ∈ ctx.Heavy) :
    ctx.a c + ctx.b c = 2 ∧ ctx.w c ≤ 8 := by
  have hu : ctx.Light ∪ ctx.Heavy = univ := by
    ext x; simp only [Light, Heavy, mem_union, mem_filter, mem_univ, true_and, iff_true]; exact ctx.hw_split x
  have hd : Disjoint ctx.Light ctx.Heavy := disjoint_left.mpr fun x h1 h2 => by
    have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hL4 : ctx.Light.card = 4 := by have := ctx.light_add_heavy; omega
  have hcnt_sum : ∑ x : Fin 7, (ctx.a x + ctx.b x) = 10 := by rw [sum_add_distrib, ctx.hsum_a, ctx.hsum_b]
  have hLab : ∑ x ∈ ctx.Light, (ctx.a x + ctx.b x) = 4 := by
    calc _ = ∑ _x ∈ ctx.Light, 1 := sum_congr rfl fun x hx => by
          have := ctx.hlight_sing x (mem_filter.mp hx).2; have := ctx.hcnt_ab x; omega
      _ = 4 := by simp [hL4]
  have hHab : ∑ x ∈ ctx.Heavy, (ctx.a x + ctx.b x) = 6 := by rw [← hu, sum_union hd] at hcnt_sum; omega
  have hge2 : ∀ x ∈ ctx.Heavy, 2 ≤ ctx.a x + ctx.b x := fun x hx => by
    have := (mem_filter.mp hx).2; have := ctx.hw_ab x; omega
  have hsp := add_sum_erase ctx.Heavy (fun x => ctx.a x + ctx.b x) hcH
  have her : 2 * (ctx.Heavy.erase c).card ≤ ∑ x ∈ ctx.Heavy.erase c, (ctx.a x + ctx.b x) := by
    calc _ = ∑ _x ∈ ctx.Heavy.erase c, 2 := by simp [mul_comm]
      _ ≤ _ := sum_le_sum fun x hx => hge2 x (mem_of_mem_erase hx)
  rw [card_erase_of_mem hcH, hH3] at her
  have hc2 := hge2 c hcH; have hw := ctx.hw_ab c
  exact ⟨by omega, by omega⟩

lemma heavy3_w_eq6_add_a (ctx : CtxH2) (hH3 : ctx.Heavy.card = 3) (c : Fin 7) (hcH : c ∈ ctx.Heavy) :
    ctx.w c = 6 + ctx.a c := by
  have h2 := (ctx.heavy3_ab_eq2 hH3 c hcH).1
  have hw := ctx.hw_ab c; omega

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

lemma no_d2_ge8_empty_H3_a1 (ctx : CtxH2) (hH3 : ctx.Heavy.card = 3)
    (haH1 : ∑ c ∈ ctx.Heavy, ctx.a c = 1)
    {c0 : Fin 7} {v : Fin 13} (hvA : v ∈ ctx.A c0) (hW0_9 : 9 ≤ ctx.W c0)
    (hd2_8 : 8 ≤ ctx.d2 v) (hH_empty : ∀ cH ∈ ctx.Heavy, ctx.A cH = ∅) : False := by
  have hv_in_allH : ∀ cH ∈ ctx.Heavy, v ∈ ctx.S cH := fun cH hcH => by
    by_contra hv_notS
    have hw_eq := ctx.heavy3_w_eq6_add_a hH3 cH hcH
    have ha_le1 : ctx.a cH ≤ 1 := by
      have := single_le_sum (f := ctx.a) (fun _ _ => Nat.zero_le _) hcH; omega
    have hw_le7 : ctx.w cH ≤ 7 := by omega
    have hav : 1 ≤ ctx.avail v cH := by have := ctx.avail_ge_H hv_notS; omega
    have hAH := hH_empty cH hcH
    have hv_notA : v ∉ ctx.A cH := by rw [hAH]; exact notMem_empty v
    have hm := ctx.move1 hvA hv_notS hv_notA hav
    have hWH : ctx.W cH = ctx.w cH := by dsimp only [W]; rw [hAH, card_empty, add_zero]
    omega
  have h3le : 3 ≤ ctx.d4 v + ctx.d3 v := by
    rw [← ctx.card_S_mem_eq_dL3 v, ← hH3]
    exact card_le_card fun cH hcH => mem_filter.mpr ⟨mem_univ cH, hv_in_allH cH hcH⟩
  have h12 := ctx.deg12 v; omega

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

lemma heavy3_two_w6_of_a1 (ctx : CtxH2) (hH3 : ctx.Heavy.card = 3)
    (haH1 : ∑ c ∈ ctx.Heavy, ctx.a c = 1) :
    (ctx.Heavy.filter fun c => ctx.w c = 6).card = 2 := by
  have h1 : (ctx.Heavy.filter fun c => 1 ≤ ctx.a c).card = 1 := by
    have hle : (ctx.Heavy.filter fun c => 1 ≤ ctx.a c).card ≤ ∑ c ∈ ctx.Heavy, ctx.a c := by
      calc _ = ∑ _c ∈ ctx.Heavy.filter (fun c => 1 ≤ ctx.a c), 1 := by simp
        _ ≤ ∑ c ∈ ctx.Heavy.filter (fun c => 1 ≤ ctx.a c), ctx.a c := sum_le_sum fun c hc => (mem_filter.mp hc).2
        _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)
    have hpos : 1 ≤ (ctx.Heavy.filter fun c => 1 ≤ ctx.a c).card := by
      by_contra h0
      have hall0 : ∀ c ∈ ctx.Heavy, ctx.a c = 0 := fun c hc => by
        by_contra hne; exact h0 (card_pos.mpr ⟨c, mem_filter.mpr ⟨hc, by omega⟩⟩)
      have := sum_eq_zero hall0; omega
    omega
  have hu : (ctx.Heavy.filter fun c => ctx.w c = 6) ∪ (ctx.Heavy.filter fun c => 1 ≤ ctx.a c) = ctx.Heavy := by
    ext c; simp only [mem_union, mem_filter]; constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hc; have hw := ctx.heavy3_w_eq6_add_a hH3 c hc
      by_cases h0 : ctx.a c = 0; exact Or.inl ⟨hc, by omega⟩; exact Or.inr ⟨hc, by omega⟩
  have hd : Disjoint (ctx.Heavy.filter fun c => ctx.w c = 6) (ctx.Heavy.filter fun c => 1 ≤ ctx.a c) :=
    disjoint_left.mpr fun c h1 h2 => by
      have hw := ctx.heavy3_w_eq6_add_a hH3 c (mem_filter.mp h1).1
      have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hsp := card_union_of_disjoint hd; rw [hu, hH3] at hsp; omega

lemma heavy3_one_w6_of_a2 (ctx : CtxH2) (hH3 : ctx.Heavy.card = 3)
    (haH2 : ∑ c ∈ ctx.Heavy, ctx.a c = 2) :
    1 ≤ (ctx.Heavy.filter fun c => ctx.w c = 6).card := by
  by_contra h0
  have hall1 : ∀ c ∈ ctx.Heavy, 1 ≤ ctx.a c := fun c hc => by
    have hw := ctx.heavy3_w_eq6_add_a hH3 c hc
    by_contra hlt; exact h0 (card_pos.mpr ⟨c, mem_filter.mpr ⟨hc, by omega⟩⟩)
  have hge3 : 3 ≤ ∑ c ∈ ctx.Heavy, ctx.a c := by
    calc 3 = ∑ _c ∈ ctx.Heavy, 1 := by simp [hH3]
      _ ≤ _ := sum_le_sum hall1
  omega

lemma no_two_empty_w6_of_A3 (ctx : CtxH2) (hH3 : ctx.Heavy.card = 3)
    (haH1 : ∑ c ∈ ctx.Heavy, ctx.a c = 1) (hP4 : 4 ≤ ctx.P.card)
    {c0 : Fin 7} (hW0_8 : 8 ≤ ctx.W c0) (hA0_3 : 3 ≤ (ctx.A c0).card)
    (hw6_empty : ∀ cH ∈ ctx.Heavy, ctx.w cH = 6 → ctx.A cH = ∅) : False := by
  have h2 := ctx.heavy3_two_w6_of_a1 hH3 haH1
  obtain ⟨cH1, hcH1, cH2, hcH2, hne⟩ := one_lt_card.mp (by omega : 1 < (ctx.Heavy.filter fun c => ctx.w c = 6).card)
  have hW0_2 := ctx.two_W0P_add_P_le9
  have hsubW0 : ctx.A c0 ⊆ ctx.P.filter fun v => ctx.d4 v = 0 := fun v hv => by
    refine mem_filter.mpr ⟨ctx.hAsub c0 hv, ?_⟩
    by_contra hne0
    have hd4 : ctx.d4 v = 1 := by have := ctx.P_q_le3 (ctx.hAsub c0 hv); omega
    exact ctx.no_d4_1_of_two_empty_w6 hne hW0_8 (mem_filter.mp hcH1).2 (hw6_empty cH1 (mem_filter.mp hcH1).1 (mem_filter.mp hcH1).2)
      (mem_filter.mp hcH2).2 (hw6_empty cH2 (mem_filter.mp hcH2).1 (mem_filter.mp hcH2).2) hv hd4
  have hc3 := hA0_3.trans (card_le_card hsubW0); omega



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
  have hsum51 : ∑ c : Fin 7, ctx.W c ≤ 51 := ctx.sumW_P5 hP5
  have hP7 := ctx.hP_le7
  have hUL_disjF : ∀ c ∈ U ∩ ctx.Light, ∀ f ∈ ctx.F, f ∉ ctx.A c := fun c hc f hfF hfA =>
    (ctx.stuck_W7_char (mem_inter.mp hc).1 (hUL7 c hc) (hno c (mem_inter.mp hc).1) f hfA).2.1 hfF
  obtain ⟨v_any, hv_any⟩ := card_pos.mp (by omega : 0 < (ctx.A c0).card)
  have hLout_ge6 : ∀ cL ∈ ctx.Light, cL ∉ U → 6 ≤ ctx.W cL ∧ (ctx.W cL = 6 → ∀ f ∈ ctx.F, f ∉ ctx.A cL) := fun cL hcL hcLU => by
    have hvSL : v_any ∉ ctx.S cL := hA0_notSL v_any hv_any cL hcL
    have hvAL : v_any ∉ ctx.A cL := fun hA => by
      have hpos : 1 ≤ ctx.saved U v_any := card_pos.mpr ⟨cL, mem_filter.mpr ⟨mem_univ cL, hcLU, hA⟩⟩
      have := (hst0 v_any hv_any).2.2.1; omega
    have havL : 1 ≤ ctx.avail v_any cL := by
      have := ctx.avail_light_ge2 (ctx.hAsub c0 hv_any) (mem_filter.mp hcL).2 hvSL; omega
    have hge6 : 6 ≤ ctx.W cL := by have := ctx.move1 hv_any hvSL hvAL havL; omega
    refine ⟨hge6, fun hW6 f hfF hfA => ?_⟩
    have hWnf0 : ctx.Wnf c0 = 7 := by
      have hsd : ctx.A c0 \ ctx.F = ctx.A c0 := sdiff_eq_left.mpr hA0_disjF
      dsimp only [Wnf]; rw [hsd]; exact hW0_7
    have hnf := ctx.moveNF hv_any hvSL hvAL havL hw0_4 (mem_filter.mp hcL).2 (by omega) (hst0 v_any hv_any).2.1
    have hlt : (ctx.A cL \ ctx.F).card < (ctx.A cL).card :=
      card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset, fun hEq => by
        have : f ∈ ctx.A cL \ ctx.F := hEq.symm ▸ hfA
        exact (mem_sdiff.mp this).2 hfF⟩)
    dsimp only [Wnf, W] at hnf hW6 hWnf0; omega
  have hswap_in_S : ∀ cL ∈ ctx.Light, cL ∉ U → ctx.Wnf cL ≤ 5 →
      ∀ c ∈ U ∩ ctx.Light, ∀ f ∈ ctx.A cL, f ∈ ctx.F → f ∈ ctx.S c := fun cL hcL hcLU hWnf5 c hcUL f hfA hfF => by
    by_contra hfnotS
    have hcU := (mem_inter.mp hcUL).1; have hcL_m := (mem_inter.mp hcUL).2
    have hWc7 := hUL7 c hcUL
    have hstc := ctx.stuck_W7_char hcU hWc7 (hno c hcU)
    have hAc_pos : 0 < (ctx.A c).card := by have := (mem_filter.mp hcL_m).2; dsimp only [W] at hWc7; omega
    obtain ⟨vc, hvcA⟩ := card_pos.mp hAc_pos
    have hvc_notSL : vc ∉ ctx.S cL := fun hvS => by
      have hne : cL ≠ c := fun h => hcLU (h ▸ hcU)
      have h1 : 1 ≤ (univ.filter fun c' : Fin 7 => c' ≠ c ∧ vc ∈ ctx.S c' ∧
          (ctx.w c' ≤ 4 ∨ ∃ A : ↑ctx.L3, ctx.c3 A = c' ∧ vc ∈ A.1 ∧ ctx.w c + A.1.card < ctx.w c')).card :=
        card_pos.mpr ⟨cL, mem_filter.mpr ⟨mem_univ cL, hne, hvS, Or.inl (mem_filter.mp hcL).2⟩⟩
      have h2 := ctx.Hbonus_ge_light_and_heavy vc c; have := (hstc vc hvcA).1; omega
    have hvc_notAL : vc ∉ ctx.A cL := fun hA => by
      have hpos : 1 ≤ ctx.saved U vc := card_pos.mpr ⟨cL, mem_filter.mpr ⟨mem_univ cL, hcLU, hA⟩⟩
      have := (hstc vc hvcA).2.2.1; omega
    have hav_vc : 1 ≤ ctx.avail vc cL := by
      have := ctx.avail_light_ge2 (ctx.hAsub c hvcA) (mem_filter.mp hcL).2 hvc_notSL; omega
    have hf_notAc : f ∉ ctx.A c := hUL_disjF c hcUL f hfF
    have hav_fc : 1 ≤ ctx.avail f c := by
      have := ctx.avail_light_ge2 (ctx.hFsub hfF) (mem_filter.mp hcL_m).2 hfnotS; omega
    have hsw := ctx.swap2NF (mem_filter.mp hcL_m).2 (mem_filter.mp hcL).2 hvcA (hstc vc hvcA).2.1 hvc_notSL hvc_notAL hav_vc
      hfA hfF hfnotS hf_notAc hav_fc
    have hWnf_c : ctx.Wnf c = 7 := by
      have hsd : ctx.A c \ ctx.F = ctx.A c := sdiff_eq_left.mpr (disjoint_left.mpr fun x hxA hxF => (hstc x hxA).2.1 hxF)
      dsimp only [Wnf]; rw [hsd]; exact hWc7
    omega
  have hsumW_vf : ∀ v ∈ ctx.A c0, ∀ f ∈ ctx.F,
      (∑ c ∈ ctx.Heavy, ctx.w c) + 6 * ctx.Light.card + ctx.need v + ctx.need f ≤ ∑ c : Fin 7, ctx.W c := fun v hvA f hfF => by
    have hvnF : v ∉ ctx.F := (hst0 v hvA).2.1
    have hvf : v ≠ f := fun h => hvnF (h ▸ hfF)
    have hpt : ∀ c : Fin 7,
        (if c ∈ ctx.Heavy then ctx.w c else 6) + (if v ∈ ctx.A c then 1 else 0) + (if f ∈ ctx.A c then 1 else 0) ≤ ctx.W c := fun c => by
      by_cases hcH : c ∈ ctx.Heavy
      · rw [if_pos hcH]
        have h2 : (if v ∈ ctx.A c then 1 else 0) + (if f ∈ ctx.A c then 1 else 0) ≤ (ctx.A c).card := by
          split_ifs with h1 h2 h3
          · have hsub : ({v, f} : Finset (Fin 13)) ⊆ ctx.A c := insert_subset h1 (singleton_subset_iff.mpr h2)
            have := card_le_card hsub; rw [card_pair hvf] at this; exact this
          · exact card_pos.mpr ⟨v, h1⟩
          · exact card_pos.mpr ⟨f, h3⟩
          · omega
        dsimp only [W]; omega
      · rw [if_neg hcH]
        have hcL : c ∈ ctx.Light := by
          rcases ctx.hw_split c with h4 | h6
          · exact mem_filter.mpr ⟨mem_univ c, h4⟩
          · exact absurd (mem_filter.mpr ⟨mem_univ c, h6⟩) hcH
        by_cases hcU : c ∈ U
        · have hW7 := hUL7 c (mem_inter.mpr ⟨hcU, hcL⟩)
          have hfn : f ∉ ctx.A c := hUL_disjF c (mem_inter.mpr ⟨hcU, hcL⟩) f hfF
          rw [if_neg hfn]; split_ifs <;> omega
        · have hvn : v ∉ ctx.A c := fun hA => by
            have hpos : 1 ≤ ctx.saved U v := card_pos.mpr ⟨c, mem_filter.mpr ⟨mem_univ c, hcU, hA⟩⟩
            have := (hst0 v hvA).2.2.1; omega
          rw [if_neg hvn]
          obtain ⟨h6, h6nf⟩ := hLout_ge6 c hcL hcU
          split_ifs with hfA
          · have hne6 : ctx.W c ≠ 6 := fun h => h6nf h f hfF hfA
            omega
          · omega
    have hsum_pt := sum_le_sum fun c (_ : c ∈ (univ : Finset (Fin 7))) => hpt c
    rw [sum_add_distrib, sum_add_distrib] at hsum_pt
    have hbase : ∑ c : Fin 7, (if c ∈ ctx.Heavy then ctx.w c else 6) = (∑ c ∈ ctx.Heavy, ctx.w c) + 6 * ctx.Light.card := by
      have hu : ctx.Light ∪ ctx.Heavy = univ := by
        ext c; simp only [Light, Heavy, mem_union, mem_filter, mem_univ, true_and, iff_true]; exact ctx.hw_split c
      have hd : Disjoint ctx.Light ctx.Heavy := disjoint_left.mpr fun c h1 h2 => by
        have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
      conv_lhs => rw [← hu]
      rw [sum_union hd]
      have h1 : ∑ c ∈ ctx.Light, (if c ∈ ctx.Heavy then ctx.w c else 6) = 6 * ctx.Light.card := by
        calc _ = ∑ _c ∈ ctx.Light, 6 := sum_congr rfl fun c hc => if_neg (disjoint_left.mp hd hc)
          _ = 6 * ctx.Light.card := by simp [mul_comm]
      have h2 : ∑ c ∈ ctx.Heavy, (if c ∈ ctx.Heavy then ctx.w c else 6) = ∑ c ∈ ctx.Heavy, ctx.w c :=
        sum_congr rfl fun c hc => if_pos hc
      omega
    have hv_sum : ∑ c : Fin 7, (if v ∈ ctx.A c then 1 else 0) = ctx.need v := by
      rw [sum_boole, Nat.cast_id]; exact ctx.hAdeg v (ctx.hAsub c0 hvA)
    have hf_sum : ∑ c : Fin 7, (if f ∈ ctx.A c then 1 else 0) = ctx.need f := by
      rw [sum_boole, Nat.cast_id]; exact ctx.hAdeg f (ctx.hFsub hfF)
    omega
  have hA0_dL3_leH : ∀ v ∈ ctx.A c0, ctx.d4 v + ctx.d3 v ≤ ctx.Heavy.card := fun v hvA => by
    rw [← ctx.card_S_mem_eq_dL3 v]
    exact card_le_card fun c hc => by
      rcases ctx.hw_split c with h4 | h6
      · exact absurd (mem_filter.mp hc).2 (hA0_notSL v hvA c (mem_filter.mpr ⟨mem_univ c, h4⟩))
      · exact mem_filter.mpr ⟨mem_univ c, h6⟩
  have hA0_need_pos : ∀ v ∈ ctx.A c0, 1 ≤ ctx.need v := fun v hvA => by
    rw [← ctx.hAdeg v (ctx.hAsub c0 hvA)]
    exact card_pos.mpr ⟨c0, mem_filter.mpr ⟨mem_univ c0, hvA⟩⟩
  have hns_eq : ctx.need ctx.s = ctx.d2 ctx.s - 6 := by
    have hnd := ctx.hneed_def ctx.s; rw [if_pos (ctx.hFsub ctx.hsF), if_pos ctx.hsF] at hnd; exact hnd
  have hds_ge6 : 6 ≤ ctx.d2 ctx.s := ctx.P_d2_ge6 (ctx.hFsub ctx.hsF)
  obtain ⟨hH_ge1, hH1_12, hH2_15, hH3_f⟩ := ctx.heavy_profile_5
  have hLH7 := ctx.light_add_heavy
  have hH_le3 := ctx.heavy_le3
  by_cases hH1 : ctx.Heavy.card = 1
  · have hL6 : ctx.Light.card = 6 := by omega
    have hH12 := hH1_12 hH1
    have hvf := hsumW_vf v_any hv_any ctx.s ctx.hsF
    have hnv1 := hA0_need_pos v_any hv_any
    by_cases hds7 : ctx.d2 ctx.s ≤ 7
    · have hle := ctx.sumW_le_of_d2s (k := 7) (by omega) hds7
      omega
    · by_cases hds8 : ctx.d2 ctx.s = 8
      · have hle := ctx.sumW_le_of_d2s (k := 8) (by omega) (by omega)
        by_cases hP5eq : ctx.P.card = 5
        · omega
        · by_cases hP6eq : ctx.P.card = 6
          · have := ctx.sumW_P6 hP6eq; omega
          · have := ctx.sumW_P7 (by omega); omega
      · omega
  · by_cases hH2 : ctx.Heavy.card = 2
    · have hL5 : ctx.Light.card = 5 := by omega
      have hH15 := hH2_15 hH2
      have hA0_need2 : ∀ v ∈ ctx.A c0, 2 ≤ ctx.need v := fun v hvA => by
        have h2 := hA0_dL3_leH v hvA
        have h12 := ctx.deg12 v; have hq := ctx.P_q_le3 (ctx.hAsub c0 hvA)
        have hnd := ctx.hneed_def v; rw [if_pos (ctx.hAsub c0 hvA), if_neg (hst0 v hvA).2.1] at hnd
        change ctx.need v = ctx.d2 v - 5 at hnd; omega
      have hnv2 := hA0_need2 v_any hv_any
      have hvf := hsumW_vf v_any hv_any ctx.s ctx.hsF
      have hds_ge8 : 8 ≤ ctx.d2 ctx.s := by
        by_contra hlt
        have hle := ctx.sumW_le_of_d2s (k := 7) (by omega) (by omega)
        by_cases hP7eq : ctx.P.card = 7
        · have := ctx.F_ge3_of_P7 hP7eq; omega
        · omega
      have hP_le6 : ctx.P.card ≤ 6 := by
        by_contra hgt; have := ctx.sumW_P7 (by omega); omega
      have hsum_ge49 : 49 ≤ ∑ c : Fin 7, ctx.W c := by omega
      have hH_eq_aH : ∑ c ∈ ctx.Heavy, ctx.w c = 15 + ∑ c ∈ ctx.Heavy, ctx.a c := by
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
        have hw_sp : ∑ c ∈ ctx.Light, ctx.w c + ∑ c ∈ ctx.Heavy, ctx.w c = 35 := by
          rw [← sum_union hd, hu]; exact ctx.sum_w_eq_35
        omega
      have hW0_2 := ctx.two_W0P_add_P_le9
      have hA0_split : (ctx.A c0 |>.filter fun v => ctx.d4 v = 0).card +
          (ctx.A c0 |>.filter fun v => ctx.d4 v = 1).card = (ctx.A c0).card := by
        have hu : (ctx.A c0 |>.filter fun v => ctx.d4 v = 0) ∪ (ctx.A c0 |>.filter fun v => ctx.d4 v = 1) = ctx.A c0 := by
          ext v; simp only [mem_union, mem_filter]; constructor
          · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
          · intro hv; have := ctx.P_q_le3 (ctx.hAsub c0 hv); by_cases h0 : ctx.d4 v = 0; exact Or.inl ⟨hv, h0⟩; exact Or.inr ⟨hv, by omega⟩
        have hd : Disjoint (ctx.A c0 |>.filter fun v => ctx.d4 v = 0) (ctx.A c0 |>.filter fun v => ctx.d4 v = 1) :=
          disjoint_left.mpr fun v h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
        rw [← card_union_of_disjoint hd, hu]
      have hA0_W0_le : (ctx.A c0 |>.filter fun v => ctx.d4 v = 0).card ≤ (ctx.P.filter fun v => ctx.d4 v = 0).card :=
        card_le_card fun v hv => mem_filter.mpr ⟨ctx.hAsub c0 (mem_filter.mp hv).1, (mem_filter.mp hv).2⟩
      have hA0_W1_ge1 : 1 ≤ (ctx.A c0 |>.filter fun v => ctx.d4 v = 1).card := by omega
      obtain ⟨haH0, haH1⟩ := ctx.heavy_a_le1_F_lb (ctx.hAsub c0) hA0_disjF hA0_notSL
      have haH_ge1 : 1 ≤ ∑ c ∈ ctx.Heavy, ctx.a c := by
        by_contra h0; have := haH0 (by omega); omega
      have hsum_ge50 : 50 ≤ ∑ c : Fin 7, ctx.W c := by omega
      have haH_eq1 : ∑ c ∈ ctx.Heavy, ctx.a c = 1 := by
        by_contra hne
        have haH2 : 2 ≤ ∑ c ∈ ctx.Heavy, ctx.a c := by omega
        by_cases hP5eq : ctx.P.card = 5
        · by_cases hds8 : ctx.d2 ctx.s = 8
          · have := ctx.sumW_le_of_d2s (k := 8) (by omega) (by omega); omega
          · omega
        · have := ctx.sumW_P6 (by omega); omega
      by_cases hW1_2 : 2 ≤ (ctx.A c0 |>.filter fun v => ctx.d4 v = 1).card
      · have hF3 : 3 ≤ ctx.F.card := by have := haH1 haH_eq1 hW1_2; omega
        have hP6 : ctx.P.card = 6 := by omega
        have h50 := ctx.sumW_P6 hP6
        have hA0_W0_ne : (ctx.A c0 |>.filter fun v => ctx.d4 v = 0).Nonempty := by
          by_contra h0
          rw [not_nonempty_iff_eq_empty, ← card_eq_zero] at h0
          have h3 : 3 ≤ (ctx.A c0 |>.filter fun v => ctx.d4 v = 1).card := by omega
          have := haH1 haH_eq1 (by omega); omega
        obtain ⟨vw, hvw⟩ := hA0_W0_ne
        obtain ⟨hvwA, hvw0⟩ := mem_filter.mp hvw
        have hd3_le2 := hA0_dL3_leH vw hvwA
        have h12vw := ctx.deg12 vw
        have hnd_vw := ctx.hneed_def vw; rw [if_pos (ctx.hAsub c0 hvwA), if_neg (hst0 vw hvwA).2.1] at hnd_vw
        change ctx.need vw = ctx.d2 vw - 5 at hnd_vw
        have hvf_vw := hsumW_vf vw hvwA ctx.s ctx.hsF
        omega
      · -- (A c0 ∩ W1).card = 1 => (A c0 ∩ W0).card >= 2 => P = 5, F = 2, and every vw in A c0 ∩ W0 has d2 >= 8 => need >= 3 => sumW >= 46 + 3 + 2 = 51!
        have hA0_W0_ne : (ctx.A c0 |>.filter fun v => ctx.d4 v = 0).Nonempty := card_pos.mp (by omega)
        obtain ⟨vw, hvw⟩ := hA0_W0_ne
        obtain ⟨hvwA, hvw0⟩ := mem_filter.mp hvw
        have hd3_le2 := hA0_dL3_leH vw hvwA
        have h12vw := ctx.deg12 vw
        have hnd_vw := ctx.hneed_def vw; rw [if_pos (ctx.hAsub c0 hvwA), if_neg (hst0 vw hvwA).2.1] at hnd_vw
        change ctx.need vw = ctx.d2 vw - 5 at hnd_vw
        have hvf_vw := hsumW_vf vw hvwA ctx.s ctx.hsF
        have hP5eq : ctx.P.card = 5 := by omega
        by_cases hds8 : ctx.d2 ctx.s = 8
        · have := ctx.sumW_le_of_d2s (k := 8) (by omega) (by omega); omega
        · omega
    · have hH3 : ctx.Heavy.card = 3 := by omega
      have hL4 : ctx.Light.card = 4 := by omega
      obtain ⟨hH_eq_aH, haH_ge1⟩ := ctx.heavy3_sum_w_eq hH3
      have hW0_2 := ctx.two_W0P_add_P_le9
      have hA0_split : (ctx.A c0 |>.filter fun v => ctx.d4 v = 0).card +
          (ctx.A c0 |>.filter fun v => ctx.d4 v = 1).card = (ctx.A c0).card := by
        have hu : (ctx.A c0 |>.filter fun v => ctx.d4 v = 0) ∪ (ctx.A c0 |>.filter fun v => ctx.d4 v = 1) = ctx.A c0 := by
          ext v; simp only [mem_union, mem_filter]; constructor
          · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
          · intro hv; have := ctx.P_q_le3 (ctx.hAsub c0 hv); by_cases h0 : ctx.d4 v = 0; exact Or.inl ⟨hv, h0⟩; exact Or.inr ⟨hv, by omega⟩
        have hd : Disjoint (ctx.A c0 |>.filter fun v => ctx.d4 v = 0) (ctx.A c0 |>.filter fun v => ctx.d4 v = 1) :=
          disjoint_left.mpr fun v h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
        rw [← card_union_of_disjoint hd, hu]
      have hA0_W0_le : (ctx.A c0 |>.filter fun v => ctx.d4 v = 0).card ≤ (ctx.P.filter fun v => ctx.d4 v = 0).card :=
        card_le_card fun v hv => mem_filter.mpr ⟨ctx.hAsub c0 (mem_filter.mp hv).1, (mem_filter.mp hv).2⟩
      have hA0_W1_pos : 1 ≤ (ctx.A c0 |>.filter fun v => ctx.d4 v = 1).card := by omega
      obtain ⟨v1, hv1⟩ := card_pos.mp hA0_W1_pos
      obtain ⟨hv1A, hv1_d4⟩ := mem_filter.mp hv1
      have hv1_need2 : 2 ≤ ctx.need v1 := by
        have h12 := ctx.deg12 v1; have hq := ctx.P_q_le3 (ctx.hAsub c0 hv1A)
        have hnd := ctx.hneed_def v1; rw [if_pos (ctx.hAsub c0 hv1A), if_neg (hst0 v1 hv1A).2.1] at hnd
        change ctx.need v1 = ctx.d2 v1 - 5 at hnd; omega
      have hvf1 := hsumW_vf v1 hv1A ctx.s ctx.hsF
      have hds_ge7 : 7 ≤ ctx.d2 ctx.s := by
        have h1 := ctx.hsmax v1 (ctx.hAsub c0 hv1A); change ctx.d2 v1 ≤ ctx.d2 ctx.s at h1
        have := ctx.deg12 v1; have := ctx.P_q_le3 (ctx.hAsub c0 hv1A); omega
      by_cases hds7 : ctx.d2 ctx.s = 7
      · have hle := ctx.sumW_le_of_d2s (k := 7) (by omega) (by omega)
        have hP7eq : ctx.P.card = 7 := by omega
        have hF3 := ctx.F_ge3_of_P7 hP7eq
        have hF_eq3 : ctx.F.card = 3 := by omega
        have haH1_eq : ∑ c ∈ ctx.Heavy, ctx.a c = 1 := by omega
        have hsum46 : ∑ c : Fin 7, ctx.W c = 46 := by omega
        have hall_d4 : ∀ v ∈ ctx.P, ctx.d4 v = 1 := fun v hvP => by
          by_contra hne
          have hd40 : ctx.d4 v = 0 := by have := ctx.P_q_le3 hvP; omega
          have hd2v : ctx.d2 v ≤ 6 := by
            have := ctx.hsmax v hvP; change ctx.d2 v ≤ ctx.d2 ctx.s at this
            have := ctx.deg12 v; omega
          have hndv : ctx.need v + (if v ∈ ctx.F then 1 else 0) ≤ 1 := by
            have hnd := ctx.hneed_def v; rw [if_pos hvP] at hnd
            change ctx.need v = if v ∈ ctx.F then ctx.d2 v - 6 else ctx.d2 v - 5 at hnd
            have := ctx.P_d2_ge6 hvP; split_ifs at hnd ⊢ <;> omega
          have hFsum : ctx.F.card = ∑ x ∈ ctx.P, (if x ∈ ctx.F then 1 else 0) := by
            rw [sum_boole, Nat.cast_id]; congr 1; ext x; simp only [mem_filter]
            exact ⟨fun hx => ⟨ctx.hFsub hx, hx⟩, fun h => h.2⟩
          have hsum_er : ∑ x ∈ ctx.P.erase v, (ctx.need x + if x ∈ ctx.F then 1 else 0) ≤ 2 * (ctx.P.erase v).card := by
            calc _ ≤ ∑ _x ∈ ctx.P.erase v, 2 := sum_le_sum fun x hx => by
                  have hxP := mem_of_mem_erase hx
                  have hnd := ctx.hneed_def x; rw [if_pos hxP] at hnd
                  change ctx.need x = if x ∈ ctx.F then ctx.d2 x - 6 else ctx.d2 x - 5 at hnd
                  have hdx := ctx.hsmax x hxP; change ctx.d2 x ≤ ctx.d2 ctx.s at hdx
                  have := ctx.P_d2_ge6 hxP; split_ifs at hnd ⊢ <;> omega
              _ = 2 * (ctx.P.erase v).card := by simp [mul_comm]
          have hsp := add_sum_erase ctx.P (fun x => ctx.need x + if x ∈ ctx.F then 1 else 0) hvP
          simp only [sum_add_distrib] at hsp hsum_er; rw [← hFsum] at hsp
          have hsw := ctx.sumW_eq_need
          rw [card_erase_of_mem hvP, hP7eq] at hsum_er; omega
        have hA0_W1_3 : 3 ≤ (ctx.A c0 |>.filter fun v => ctx.d4 v = 1).card := by
          have hEq : (ctx.A c0 |>.filter fun v => ctx.d4 v = 1) = ctx.A c0 :=
            filter_true_of_mem fun v hv => hall_d4 v (ctx.hAsub c0 hv)
          rw [hEq]; exact hA0_card
        have := (ctx.heavy_a_le1_F_lb (ctx.hAsub c0) hA0_disjF hA0_notSL).2 haH1_eq (by omega)
        omega
      have hds_ge8 : 8 ≤ ctx.d2 ctx.s := by omega
      have hno_A0_eq_PdiffF : ctx.A c0 = ctx.P \ ctx.F → False := fun hA0_eq => by
        have hLout_subF : ∀ cL ∈ ctx.Light, cL ∉ U → ctx.A cL ⊆ ctx.F := fun cL hcL hcLU x hxA => by
          by_contra hxnF
          have hxA0 : x ∈ ctx.A c0 := hA0_eq.symm ▸ mem_sdiff.mpr ⟨ctx.hAsub cL hxA, hxnF⟩
          have hpos : 1 ≤ ctx.saved U x := card_pos.mpr ⟨cL, mem_filter.mpr ⟨mem_univ cL, hcLU, hxA⟩⟩
          have := (hst0 x hxA0).2.2.1; omega
        have hLout_empty : ∀ cL ∈ ctx.Light, cL ∈ U := fun cL hcL => by
          by_contra hcLU
          obtain ⟨h6, h6nf⟩ := hLout_ge6 cL hcL hcLU
          have hsubF := hLout_subF cL hcL hcLU
          have hWnf4 : ctx.Wnf cL ≤ 4 := by
            have hsd : ctx.A cL \ ctx.F = ∅ := sdiff_eq_empty_iff_subset.mpr hsubF
            dsimp only [Wnf]; rw [hsd, card_empty, add_zero]; exact (mem_filter.mp hcL).2
          have hW7 : 7 ≤ ctx.W cL := by
            by_contra hlt
            have hW6 : ctx.W cL = 6 := by omega
            have hAne : (ctx.A cL).Nonempty := card_pos.mp (by have := (mem_filter.mp hcL).2; dsimp only [W] at hW6; omega)
            obtain ⟨f, hfA⟩ := hAne
            exact h6nf hW6 f (hsubF hfA) hfA
          have hAcL_3 : 3 ≤ (ctx.A cL).card := by have := (mem_filter.mp hcL).2; dsimp only [W] at hW7; omega
          have hAcL_subS0 : ctx.A cL ⊆ ctx.S c0 := fun f hfA =>
            hswap_in_S cL hcL hcLU (by omega) c0 hc0UL f hfA (hsubF hfA)
          obtain ⟨B0, hB0eq⟩ := card_eq_one.mp (ctx.hlight_sing c0 hw0_4)
          have hS0_eq : ctx.S c0 = B0.1 := by rw [ctx.hS_def c0, hB0eq, singleton_biUnion]
          have hB0L3 : B0.1 ∈ ctx.L.filter fun b => 3 ≤ b.card := B0.2
          have hF_ne_P : ctx.F.card ≠ ctx.P.card := by omega
          by_cases hw0_4eq : ctx.w c0 = 4
          · have hB0_4 : B0.1.card = 4 := by rw [ctx.hw_def c0, hS0_eq] at hw0_4eq; exact hw0_4eq
            have hsubBP : ctx.A cL ⊆ B0.1 ∩ ctx.P := fun x hx => mem_inter.mpr ⟨hS0_eq ▸ hAcL_subS0 hx, ctx.hAsub cL hx⟩
            have h3le := hAcL_3.trans (card_le_card hsubBP)
            rcases ctx.hF_blk B0.1 (mem_filter.mpr ⟨(mem_filter.mp hB0L3).1, hB0_4⟩) (by omega) with heq | hge
            · exact hF_ne_P heq
            · -- F >= 4, and |A c0| = 3 => P = 7, F = 4, A c0 = P \ F => sumW <= 48!
              by_cases hUL2 : 2 ≤ (U ∩ ctx.Light).card
              · obtain ⟨c1, hc1UL, hne10⟩ := exists_mem_ne (by omega : 1 < (U ∩ ctx.Light).card) c0
                have hAcL_subS1 : ctx.A cL ⊆ ctx.S c1 := fun f hfA =>
                  hswap_in_S cL hcL hcLU (by omega) c1 hc1UL f hfA (hsubF hfA)
                have hsub01 : ctx.A cL ⊆ ctx.S c0 ∩ ctx.S c1 := fun x hx => mem_inter.mpr ⟨hAcL_subS0 hx, hAcL_subS1 hx⟩
                have hmul := card_inter_S_le_mul ctx.L ctx.hlin ctx.c3 hne10.symm
                have hc0_1 := ctx.hlight_sing c0 hw0_4
                have hc1_1 := ctx.hlight_sing c1 (mem_filter.mp (mem_inter.mp hc1UL).2).2
                dsimp only at hmul
                rw [← ctx.hS_def c0, ← ctx.hS_def c1, hc0_1, hc1_1] at hmul
                have := hAcL_3.trans (card_le_card hsub01); omega
              · -- U ∩ Light = {c0}! Then EVERY v in A c0 (all 3 vertices!) has saved U v = 0, so v is ONLY in c0 + Heavy!
                have hP7eq : ctx.P.card = 7 := by omega
                have hsum48 := ctx.sumW_P7 hP7eq
                have hUL_eq : U ∩ ctx.Light = {c0} :=
                  (eq_of_subset_of_card_le (singleton_subset_iff.mpr hc0UL) (by rw [card_singleton]; omega)).symm
                have hsum_F_ge9 : 9 ≤ ∑ f ∈ ctx.F, ctx.need f := by
                  have h1 : 9 ≤ ∑ c' ∈ ctx.Light.erase c0, (ctx.A c').card := by
                    calc 9 = 3 * (ctx.Light.erase c0).card := by rw [card_erase_of_mem hc0L, hL4]
                      _ = ∑ _c' ∈ ctx.Light.erase c0, 3 := by simp [mul_comm]
                      _ ≤ ∑ c' ∈ ctx.Light.erase c0, (ctx.A c').card := sum_le_sum fun c' hc' => by
                        have hc'L := mem_of_mem_erase hc'
                        have hc'U : c' ∉ U := fun hU => (mem_erase.mp hc').1 (mem_singleton.mp (hUL_eq ▸ mem_inter.mpr ⟨hU, hc'L⟩))
                        obtain ⟨h6', h6nf'⟩ := hLout_ge6 c' hc'L hc'U
                        have hsubF' := hLout_subF c' hc'L hc'U
                        have hW7' : 7 ≤ ctx.W c' := by
                          by_contra hlt'; have hW6' : ctx.W c' = 6 := by omega
                          obtain ⟨f', hf'⟩ := card_pos.mp (by have := (mem_filter.mp hc'L).2; dsimp only [W] at hW6'; omega : 0 < (ctx.A c').card)
                          exact h6nf' hW6' f' (hsubF' hf') hf'
                        have := (mem_filter.mp hc'L).2; dsimp only [W] at hW7'; omega
                  have h2 : ∑ c' ∈ ctx.Light.erase c0, (ctx.A c').card ≤ ∑ f ∈ ctx.F, ctx.need f := by
                    calc ∑ c' ∈ ctx.Light.erase c0, (ctx.A c').card
                        = ∑ c' ∈ ctx.Light.erase c0, ∑ f ∈ ctx.F, (if f ∈ ctx.A c' then 1 else 0) :=
                          sum_congr rfl fun c' hc' => by
                            have hc'L := mem_of_mem_erase hc'
                            have hc'U : c' ∉ U := fun hU => (mem_erase.mp hc').1 (mem_singleton.mp (hUL_eq ▸ mem_inter.mpr ⟨hU, hc'L⟩))
                            have hsubF' := hLout_subF c' hc'L hc'U
                            rw [sum_boole, Nat.cast_id]; congr 1; ext f; simp only [mem_filter]
                            exact ⟨fun hf => ⟨hsubF' hf, hf⟩, fun h => h.2⟩
                      _ = ∑ f ∈ ctx.F, ∑ c' ∈ ctx.Light.erase c0, (if f ∈ ctx.A c' then 1 else 0) := sum_comm
                      _ ≤ ∑ f ∈ ctx.F, ∑ c' : Fin 7, (if f ∈ ctx.A c' then 1 else 0) :=
                          sum_le_sum fun f _ => sum_le_sum_of_subset (subset_univ _)
                      _ = ∑ f ∈ ctx.F, ctx.need f := sum_congr rfl fun f hf => by
                          rw [sum_boole, Nat.cast_id]; exact ctx.hAdeg f (ctx.hFsub hf)
                  omega
                have hsum_A0_ge5 : 5 ≤ ∑ v ∈ ctx.A c0, ctx.need v := by
                  have hW1_2 : 2 ≤ (ctx.A c0 |>.filter fun v => ctx.d4 v = 1).card := by omega
                  have hsp : ∑ v ∈ ctx.A c0, ctx.need v =
                      ∑ v ∈ ctx.A c0 |>.filter (fun v => ctx.d4 v = 1), ctx.need v +
                      ∑ v ∈ ctx.A c0 |>.filter (fun v => ctx.d4 v = 0), ctx.need v := by
                    have hu : (ctx.A c0 |>.filter fun v => ctx.d4 v = 1) ∪ (ctx.A c0 |>.filter fun v => ctx.d4 v = 0) = ctx.A c0 := by
                      ext v; simp only [mem_union, mem_filter]; constructor
                      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
                      · intro hv; have := ctx.P_q_le3 (ctx.hAsub c0 hv); by_cases h0 : ctx.d4 v = 0; exact Or.inr ⟨hv, h0⟩; exact Or.inl ⟨hv, by omega⟩
                    have hd : Disjoint (ctx.A c0 |>.filter fun v => ctx.d4 v = 1) (ctx.A c0 |>.filter fun v => ctx.d4 v = 0) :=
                      disjoint_left.mpr fun v h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
                    conv_lhs => rw [← hu]
                    exact sum_union hd
                  have h1 : 2 * (ctx.A c0 |>.filter fun v => ctx.d4 v = 1).card ≤
                      ∑ v ∈ ctx.A c0 |>.filter (fun v => ctx.d4 v = 1), ctx.need v := by
                    calc _ = ∑ _v ∈ ctx.A c0 |>.filter (fun v => ctx.d4 v = 1), 2 := by simp [mul_comm]
                      _ ≤ _ := sum_le_sum fun v hv => by
                        have hvA := (mem_filter.mp hv).1; have hd4 := (mem_filter.mp hv).2
                        have h12 := ctx.deg12 v; have hq := ctx.P_q_le3 (ctx.hAsub c0 hvA)
                        have hnd := ctx.hneed_def v; rw [if_pos (ctx.hAsub c0 hvA), if_neg (hst0 v hvA).2.1] at hnd
                        change ctx.need v = ctx.d2 v - 5 at hnd; omega
                  have h0 : (ctx.A c0 |>.filter fun v => ctx.d4 v = 0).card ≤
                      ∑ v ∈ ctx.A c0 |>.filter (fun v => ctx.d4 v = 0), ctx.need v := by
                    calc _ = ∑ _v ∈ ctx.A c0 |>.filter (fun v => ctx.d4 v = 0), 1 := by simp
                      _ ≤ _ := sum_le_sum fun v hv => hA0_need_pos v (mem_filter.mp hv).1
                  omega
                have htot : ∑ v ∈ ctx.A c0, ctx.need v + ∑ f ∈ ctx.F, ctx.need f = ∑ v ∈ ctx.P, ctx.need v := by
                  rw [← sum_union hA0_disjF]
                  congr 1; rw [hA0_eq, sdiff_union_of_subset ctx.hFsub]
                have hsw := ctx.sumW_eq_need; omega
          · -- w c0 = 3 => |A c0| = 4, P = 7, F = 3, A cL = F ⊆ S c0 = B0!
            have hw0_3 : ctx.w c0 = 3 := by have := ctx.hw_ge3 c0; omega
            have hA0_4 : (ctx.A c0).card = 4 := by dsimp only [W] at hW0_7; omega
            have hF_ge3 : 3 ≤ ctx.F.card := hAcL_3.trans (card_le_card hsubF)
            have hP7eq : ctx.P.card = 7 := by omega
            have hF3 : ctx.F.card = 3 := by omega
            have hsum48 := ctx.sumW_P7 hP7eq
            have hF_eq : ctx.A cL = ctx.F := eq_of_subset_of_card_le hsubF (by omega)
            have hF_subB0 : ctx.F ⊆ B0.1 := by rw [← hF_eq, ← hS0_eq]; exact hAcL_subS0
            let P2 := ctx.P.filter fun v => 2 ≤ 2 * ctx.d4 v + ctx.d3 v
            have hF_subP2 : ctx.F ⊆ B0.1 ∩ P2 := fun f hf => by
              refine mem_inter.mpr ⟨hF_subB0 hf, mem_filter.mpr ⟨ctx.hFsub hf, ?_⟩⟩
              by_contra hlt
              have h12 := ctx.deg12 f
              have hdf10 : 10 ≤ ctx.d2 f := by omega
              have hds10 : 10 ≤ ctx.d2 ctx.s := by
                have := ctx.hsmax f (ctx.hFsub hf); change ctx.d2 f ≤ ctx.d2 ctx.s at this; omega
              omega
            have h3le : 3 ≤ (B0.1 ∩ P2).card := by have := card_le_card hF_subP2; omega
            have h2le : 2 ≤ (B0.1 ∩ P2).card := by omega
            rcases ctx.hF_blk3 B0.1 hB0L3 h2le with heq | hge
            · exact hF_ne_P heq
            · change (B0.1 ∩ P2).card + 1 ≤ ctx.F.card at hge; omega
        have hsum_A0_ge12 : 12 ≤ ∑ v ∈ ctx.A c0, ctx.need v := by
          have h1 : 12 ≤ ∑ cL ∈ ctx.Light, (ctx.A cL).card := by
            calc 12 = 3 * ctx.Light.card := by rw [hL4]
              _ = ∑ _cL ∈ ctx.Light, 3 := by simp [mul_comm]
              _ ≤ ∑ cL ∈ ctx.Light, (ctx.A cL).card := sum_le_sum fun cL hcL => by
                have hW7 := hUL7 cL (mem_inter.mpr ⟨hLout_empty cL hcL, hcL⟩)
                have := (mem_filter.mp hcL).2; dsimp only [W] at hW7; omega
          have h2 : ∑ cL ∈ ctx.Light, (ctx.A cL).card ≤ ∑ v ∈ ctx.A c0, ctx.need v := by
            calc ∑ cL ∈ ctx.Light, (ctx.A cL).card
                = ∑ cL ∈ ctx.Light, ∑ v ∈ ctx.A c0, (if v ∈ ctx.A cL then 1 else 0) :=
                  sum_congr rfl fun cL hcL => by
                    have hsubA0 : ctx.A cL ⊆ ctx.A c0 := fun x hx =>
                      hA0_eq.symm ▸ mem_sdiff.mpr ⟨ctx.hAsub cL hx, fun hxF => hUL_disjF cL (mem_inter.mpr ⟨hLout_empty cL hcL, hcL⟩) x hxF hx⟩
                    rw [sum_boole, Nat.cast_id]; congr 1; ext v; simp only [mem_filter]
                    exact ⟨fun hv => ⟨hsubA0 hv, hv⟩, fun h => h.2⟩
              _ = ∑ v ∈ ctx.A c0, ∑ cL ∈ ctx.Light, (if v ∈ ctx.A cL then 1 else 0) := sum_comm
              _ ≤ ∑ v ∈ ctx.A c0, ∑ cL : Fin 7, (if v ∈ ctx.A cL then 1 else 0) :=
                  sum_le_sum fun v _ => sum_le_sum_of_subset (subset_univ _)
              _ = ∑ v ∈ ctx.A c0, ctx.need v := sum_congr rfl fun v hv => by
                  rw [sum_boole, Nat.cast_id]; exact ctx.hAdeg v (ctx.hAsub c0 hv)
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
                    sum_eq_zero fun cL hcL => if_neg (hUL_disjF cL (mem_inter.mpr ⟨hLout_empty cL hcL, hcL⟩) f hf)
                  omega
            _ = ∑ cH ∈ ctx.Heavy, ∑ f ∈ ctx.F, (if f ∈ ctx.A cH then 1 else 0) := sum_comm
            _ ≤ ∑ cH ∈ ctx.Heavy, (ctx.A cH).card := sum_le_sum fun cH _ => by
                rw [sum_boole, Nat.cast_id]; exact card_le_card fun f hf => (mem_filter.mp hf).2
        have hsum_all_eq : ∑ c : Fin 7, ctx.W c = 28 + (∑ c ∈ ctx.Heavy, ctx.w c) + ∑ cH ∈ ctx.Heavy, (ctx.A cH).card := by
          have hu : ctx.Light ∪ ctx.Heavy = univ := by
            ext c; simp only [Light, Heavy, mem_union, mem_filter, mem_univ, true_and, iff_true]; exact ctx.hw_split c
          have hd : Disjoint ctx.Light ctx.Heavy := disjoint_left.mpr fun c h1 h2 => by
            have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
          conv_lhs => rw [← hu]
          rw [sum_union hd]
          have hL28 : ∑ cL ∈ ctx.Light, ctx.W cL = 28 := by
            calc _ = ∑ _cL ∈ ctx.Light, 7 := sum_congr rfl fun cL hcL => hUL7 cL (mem_inter.mpr ⟨hLout_empty cL hcL, hcL⟩)
              _ = 28 := by simp [hL4]
          have hHsp : ∑ cH ∈ ctx.Heavy, ctx.W cH = ∑ cH ∈ ctx.Heavy, ctx.w cH + ∑ cH ∈ ctx.Heavy, (ctx.A cH).card := by
            dsimp only [W]; exact sum_add_distrib
          omega
        have hns_le_F : ctx.need ctx.s ≤ ∑ f ∈ ctx.F, ctx.need f := single_le_sum (fun _ _ => Nat.zero_le _) ctx.hsF
        have hsum_tot_need : ∑ v ∈ ctx.A c0, ctx.need v + ∑ f ∈ ctx.F, ctx.need f = ∑ v ∈ ctx.P, ctx.need v := by
          rw [← sum_union hA0_disjF]; congr 1; rw [hA0_eq, sdiff_union_of_subset ctx.hFsub]
        have hsw := ctx.sumW_eq_need
        have hns_le3 : ctx.need ctx.s ≤ 3 := by
          have hsub : univ.filter (fun c : Fin 7 => ctx.s ∈ ctx.A c) ⊆ ctx.Heavy := fun c hc => by
            rcases ctx.hw_split c with h4 | h6
            · exfalso; exact hUL_disjF c (mem_inter.mpr ⟨hLout_empty c (mem_filter.mpr ⟨mem_univ c, h4⟩), mem_filter.mpr ⟨mem_univ c, h4⟩⟩) ctx.s ctx.hsF (mem_filter.mp hc).2
            · exact mem_filter.mpr ⟨mem_univ c, h6⟩
          have hc := card_le_card hsub; rw [ctx.hAdeg ctx.s (ctx.hFsub ctx.hsF), hH3] at hc; exact hc
        have hds_le9 : ctx.d2 ctx.s ≤ 9 := by omega
        by_cases hP7eq : ctx.P.card = 7
        · have := ctx.sumW_P7 hP7eq; omega
        · by_cases hA0_3 : (ctx.A c0).card = 3
          · -- |A c0| = 3, EVERY v in A c0 has d2 v <= 9 => need v <= 4, while ∑_{A0} need >= 12!
            have hall_d4 : ∀ v ∈ ctx.A c0, ctx.d4 v = 1 := fun v hvA => by
              have hnv4 : ctx.need v = 4 := by
                have hle4 : ∀ x ∈ ctx.A c0, ctx.need x ≤ 4 := fun x hx => by
                  have hnd := ctx.hneed_def x; rw [if_pos (ctx.hAsub c0 hx), if_neg (hst0 x hx).2.1] at hnd
                  change ctx.need x = ctx.d2 x - 5 at hnd
                  have := ctx.hsmax x (ctx.hAsub c0 hx); change ctx.d2 x ≤ ctx.d2 ctx.s at this; omega
                have hsp := add_sum_erase (ctx.A c0) ctx.need hvA
                have her : ∑ x ∈ (ctx.A c0).erase v, ctx.need x ≤ 8 := by
                  calc _ ≤ ∑ _x ∈ (ctx.A c0).erase v, 4 := sum_le_sum fun x hx => hle4 x (mem_of_mem_erase hx)
                    _ = 8 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hvA, hA0_3]
                have := hle4 v hvA; omega
              have hnd := ctx.hneed_def v; rw [if_pos (ctx.hAsub c0 hvA), if_neg (hst0 v hvA).2.1] at hnd
              change ctx.need v = ctx.d2 v - 5 at hnd; have := ctx.deg12 v; have := ctx.P_q_le3 (ctx.hAsub c0 hvA); omega
            have hd2s_9 : ctx.d2 ctx.s = 9 := by
              have := ctx.hsmax v1 (ctx.hAsub c0 hv1A); change ctx.d2 v1 ≤ ctx.d2 ctx.s at this
              have hnv4 : ctx.need v1 = 4 := by
                have hle4 : ∀ x ∈ ctx.A c0, ctx.need x ≤ 4 := fun x hx => by
                  have hnd := ctx.hneed_def x; rw [if_pos (ctx.hAsub c0 hx), if_neg (hst0 x hx).2.1] at hnd
                  change ctx.need x = ctx.d2 x - 5 at hnd
                  have := ctx.hsmax x (ctx.hAsub c0 hx); change ctx.d2 x ≤ ctx.d2 ctx.s at this; omega
                have hsp := add_sum_erase (ctx.A c0) ctx.need hv1A
                have her : ∑ x ∈ (ctx.A c0).erase v1, ctx.need x ≤ 8 := by
                  calc _ ≤ ∑ _x ∈ (ctx.A c0).erase v1, 4 := sum_le_sum fun x hx => hle4 x (mem_of_mem_erase hx)
                    _ = 8 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hv1A, hA0_3]
                have := hle4 v1 hv1A; omega
              have hnd := ctx.hneed_def v1; rw [if_pos (ctx.hAsub c0 hv1A), if_neg (hst0 v1 hv1A).2.1] at hnd
              change ctx.need v1 = ctx.d2 v1 - 5 at hnd; omega
            have haH_ge2 : 2 ≤ ∑ c ∈ ctx.Heavy, ctx.a c := by
              by_contra hlt
              have hEq : (ctx.A c0 |>.filter fun v => ctx.d4 v = 1) = ctx.A c0 := filter_true_of_mem hall_d4
              have h3 : 3 ≤ (ctx.A c0 |>.filter fun v => ctx.d4 v = 1).card := by rw [hEq]; omega
              have := (ctx.heavy_a_le1_F_lb (ctx.hAsub c0) hA0_disjF hA0_notSL).2 (by omega) (by omega)
              omega
            have hsum_A0_le12 : ∑ v ∈ ctx.A c0, ctx.need v ≤ 12 := by
              calc _ ≤ ∑ _v ∈ ctx.A c0, 4 := sum_le_sum fun x hx => by
                    have hnd := ctx.hneed_def x; rw [if_pos (ctx.hAsub c0 hx), if_neg (hst0 x hx).2.1] at hnd
                    change ctx.need x = ctx.d2 x - 5 at hnd
                    have := ctx.hsmax x (ctx.hAsub c0 hx); change ctx.d2 x ≤ ctx.d2 ctx.s at this; omega
                _ = 12 := by rw [sum_const, smul_eq_mul, hA0_3]
            omega
          · -- |A c0| = 4 (w c0 = 3 => a_H >= 2 since Light has a w=3 color!), P = 6, F = 2, sumW <= 50!
            have hA0_4 : (ctx.A c0).card = 4 := by have := ctx.hw_ge3 c0; dsimp only [W] at hW0_7; omega
            have hw0_3 : ctx.w c0 = 3 := by dsimp only [W] at hW0_7; omega
            have hP6eq : ctx.P.card = 6 := by omega
            have h50 := ctx.sumW_P6 hP6eq
            have haH_ge2 : 2 ≤ ∑ c ∈ ctx.Heavy, ctx.a c := by
              have ha0_0 : ctx.a c0 = 0 := by have := ctx.hw_ab c0; omega
              have haL_le3 : ∑ c ∈ ctx.Light, ctx.a c ≤ 3 := by
                have hsp := add_sum_erase ctx.Light ctx.a hc0L
                have her : ∑ c ∈ ctx.Light.erase c0, ctx.a c ≤ (ctx.Light.erase c0).card := by
                  calc _ ≤ ∑ _c ∈ ctx.Light.erase c0, 1 := sum_le_sum fun c hc => by
                        have := ctx.hlight_sing c (mem_filter.mp (mem_of_mem_erase hc)).2; have := ctx.hcnt_ab c; omega
                    _ = (ctx.Light.erase c0).card := by simp
                rw [card_erase_of_mem hc0L, hL4] at her; omega
              have hu : ctx.Light ∪ ctx.Heavy = univ := by
                ext c; simp only [Light, Heavy, mem_union, mem_filter, mem_univ, true_and, iff_true]; exact ctx.hw_split c
              have hd : Disjoint ctx.Light ctx.Heavy := disjoint_left.mpr fun c h1 h2 => by
                have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
              have ha_sp : ∑ c ∈ ctx.Light, ctx.a c + ∑ c ∈ ctx.Heavy, ctx.a c = 5 := by rw [← sum_union hd, hu]; exact ctx.hsum_a
              omega
            have hds8 : ctx.d2 ctx.s = 8 := by omega
            have hA0_need_le9 : ∑ v ∈ ctx.A c0, ctx.need v ≤ 9 := by
              have hW0_le1 : (ctx.A c0 |>.filter fun v => ctx.d4 v = 0).card ≤ 1 := by omega
              have hsp : ∑ v ∈ ctx.A c0, ctx.need v =
                  ∑ v ∈ ctx.A c0 |>.filter (fun v => ctx.d4 v = 1), ctx.need v +
                  ∑ v ∈ ctx.A c0 |>.filter (fun v => ctx.d4 v = 0), ctx.need v := by
                have hu : (ctx.A c0 |>.filter fun v => ctx.d4 v = 1) ∪ (ctx.A c0 |>.filter fun v => ctx.d4 v = 0) = ctx.A c0 := by
                  ext v; simp only [mem_union, mem_filter]; constructor
                  · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
                  · intro hv; have := ctx.P_q_le3 (ctx.hAsub c0 hv); by_cases h0 : ctx.d4 v = 0; exact Or.inr ⟨hv, h0⟩; exact Or.inl ⟨hv, by omega⟩
                have hd : Disjoint (ctx.A c0 |>.filter fun v => ctx.d4 v = 1) (ctx.A c0 |>.filter fun v => ctx.d4 v = 0) :=
                  disjoint_left.mpr fun v h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
                conv_lhs => rw [← hu]; exact sum_union hd
              have h1 : ∑ v ∈ ctx.A c0 |>.filter (fun v => ctx.d4 v = 1), ctx.need v ≤
                  2 * (ctx.A c0 |>.filter fun v => ctx.d4 v = 1).card := by
                calc _ ≤ ∑ _v ∈ ctx.A c0 |>.filter (fun v => ctx.d4 v = 1), 2 := sum_le_sum fun v hv => by
                      have hvA := (mem_filter.mp hv).1; have hd4 := (mem_filter.mp hv).2
                      have h12 := ctx.deg12 v; have hdx := ctx.hsmax v (ctx.hAsub c0 hvA); change ctx.d2 v ≤ ctx.d2 ctx.s at hdx
                      have hnd := ctx.hneed_def v; rw [if_pos (ctx.hAsub c0 hvA), if_neg (hst0 v hvA).2.1] at hnd
                      change ctx.need v = ctx.d2 v - 5 at hnd; omega
                  _ = _ := by simp [mul_comm]
              have h0 : ∑ v ∈ ctx.A c0 |>.filter (fun v => ctx.d4 v = 0), ctx.need v ≤
                  3 * (ctx.A c0 |>.filter fun v => ctx.d4 v = 0).card := by
                calc _ ≤ ∑ _v ∈ ctx.A c0 |>.filter (fun v => ctx.d4 v = 0), 3 := sum_le_sum fun v hv => by
                      have hvA := (mem_filter.mp hv).1
                      have hdx := ctx.hsmax v (ctx.hAsub c0 hvA); change ctx.d2 v ≤ ctx.d2 ctx.s at hdx
                      have hnd := ctx.hneed_def v; rw [if_pos (ctx.hAsub c0 hvA), if_neg (hst0 v hvA).2.1] at hnd
                      change ctx.need v = ctx.d2 v - 5 at hnd; omega
                  _ = _ := by simp [mul_comm]
              omega
            omega
      have hA0_lt : (ctx.A c0).card < (ctx.P \ ctx.F).card := by
        by_contra hge
        exact hno_A0_eq_PdiffF (eq_of_subset_of_card_le (subset_sdiff.mpr ⟨ctx.hAsub c0, hA0_disjF⟩) (by omega))
      rw [card_sdiff_of_subset ctx.hFsub] at hA0_lt
      have hPdiff_le4 : ctx.P.card - ctx.F.card ≤ 4 := by
        by_cases h7 : ctx.P.card = 7
        · have := ctx.F_ge3_of_P7 h7; omega
        · omega
      have hA0_3 : (ctx.A c0).card = 3 := by omega
      have hw0_4eq : ctx.w c0 = 4 := by dsimp only [W] at hW0_7; omega
      have hP67 : ctx.P.card = 6 ∨ ctx.P.card = 7 := by omega
      have hA0_W1_ge2 : 2 ≤ (ctx.A c0 |>.filter fun v => ctx.d4 v = 1).card := by omega
      rcases hP67 with hP6eq | hP7eq
      · -- P = 6, F = 2, |A c0| = 3, sumW <= 50!
        have hF2eq : ctx.F.card = 2 := by omega
        have h50 := ctx.sumW_P6 hP6eq
        have haH_ge2 : 2 ≤ ∑ c ∈ ctx.Heavy, ctx.a c := by
          by_contra hlt
          have := (ctx.heavy_a_le1_F_lb (ctx.hAsub c0) hA0_disjF hA0_notSL).2 (by omega) hA0_W1_ge2
          omega
        have hPdiff_4 : (ctx.P \ ctx.F).card = 4 := by rw [card_sdiff_of_subset ctx.hFsub, hP6eq, hF2eq]
        obtain ⟨z, hz⟩ := card_pos.mp (by rw [card_sdiff_of_subset (subset_sdiff.mpr ⟨ctx.hAsub c0, hA0_disjF⟩), hPdiff_4, hA0_3]; omega : 0 < ((ctx.P \ ctx.F) \ ctx.A c0).card)
        have hzP : z ∈ ctx.P := (mem_sdiff.mp (mem_sdiff.mp hz).1).1
        have hznF : z ∉ ctx.F := (mem_sdiff.mp (mem_sdiff.mp hz).1).2
        have hznA0 : z ∉ ctx.A c0 := (mem_sdiff.mp hz).2
        have hLout_subFz : ∀ cL ∈ ctx.Light, cL ∉ U → ctx.A cL ⊆ insert z ctx.F := fun cL hcL hcLU x hxA => by
          by_cases hxF : x ∈ ctx.F
          · exact mem_insert_of_mem hxF
          · by_cases hxA0 : x ∈ ctx.A c0
            · exfalso
              have hpos : 1 ≤ ctx.saved U x := card_pos.mpr ⟨cL, mem_filter.mpr ⟨mem_univ cL, hcLU, hxA⟩⟩
              have := (hst0 x hxA0).2.2.1; omega
            · have hx_in : x ∈ (ctx.P \ ctx.F) \ ctx.A c0 := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨ctx.hAsub cL hxA, hxF⟩, hxA0⟩
              have hsing : ((ctx.P \ ctx.F) \ ctx.A c0).card = 1 := by
                rw [card_sdiff_of_subset (subset_sdiff.mpr ⟨ctx.hAsub c0, hA0_disjF⟩), hPdiff_4, hA0_3]
              obtain ⟨y, hy⟩ := card_eq_one.mp hsing
              have hxz : x = z := (mem_singleton.mp (hy ▸ hx_in)).trans (mem_singleton.mp (hy ▸ hz)).symm
              exact mem_insert.mpr (Or.inl hxz)
        have hLout_no7 : ∀ cL ∈ ctx.Light, cL ∉ U → ctx.W cL = 6 := fun cL hcL hcLU => by
          obtain ⟨h6, _⟩ := hLout_ge6 cL hcL hcLU
          by_contra hne6
          have hW7 : 7 ≤ ctx.W cL := by omega
          have hAcL_3 : 3 ≤ (ctx.A cL).card := by have := (mem_filter.mp hcL).2; dsimp only [W] at hW7; omega
          have hsubFz := hLout_subFz cL hcL hcLU
          have hAcL_eq : ctx.A cL = insert z ctx.F :=
            eq_of_subset_of_card_le hsubFz (by rw [card_insert_of_notMem hznF, hF2eq]; exact hAcL_3)
          have hWnf5 : ctx.Wnf cL ≤ 5 := by
            have hsd : ctx.A cL \ ctx.F = {z} := by simp [hAcL_eq, insert_sdiff_of_notMem _ hznF]
            dsimp only [Wnf]; rw [hsd, card_singleton]; have := (mem_filter.mp hcL).2; omega
          have hF_subS0 : ctx.F ⊆ ctx.S c0 := fun f hf =>
            hswap_in_S cL hcL hcLU hWnf5 c0 hc0UL f (hAcL_eq.symm ▸ mem_insert_of_mem hf) hf
          obtain ⟨B0, hB0eq⟩ := card_eq_one.mp (ctx.hlight_sing c0 hw0_4)
          have hS0_eq : ctx.S c0 = B0.1 := by rw [ctx.hS_def c0, hB0eq, singleton_biUnion]
          have hB0_4 : B0.1.card = 4 := by rw [ctx.hw_def c0, hS0_eq] at hw0_4eq; exact hw0_4eq
          have hsubBP : ctx.F ⊆ B0.1 ∩ ctx.P := fun x hx => mem_inter.mpr ⟨hS0_eq ▸ hF_subS0 hx, ctx.hFsub hx⟩
          have h2le : 2 ≤ (B0.1 ∩ ctx.P).card := by rw [← hF2eq]; exact card_le_card hsubBP
          rcases ctx.hF_blk B0.1 (mem_filter.mpr ⟨(mem_filter.mp B0.2).1, hB0_4⟩) h2le with heq | hge <;> omega
        have hnoL_F : ∀ cL ∈ ctx.Light, ∀ f ∈ ctx.F, f ∉ ctx.A cL := fun cL hcL f hfF hfA => by
          by_cases hcU : cL ∈ U
          · exact hUL_disjF cL (mem_inter.mpr ⟨hcU, hcL⟩) f hfF hfA
          · exact (hLout_ge6 cL hcL hcU).2 (hLout_no7 cL hcL hcU) f hfF hfA
        have hL_in_U : ∀ cL ∈ ctx.Light, cL ∈ U := fun cL hcL => by
          by_contra hcLU
          have hW6 := hLout_no7 cL hcL hcLU
          have hsub_z : ctx.A cL ⊆ {z} := fun x hx => by
            rcases mem_insert.mp (hLout_subFz cL hcL hcLU hx) with rfl | hxF
            · exact mem_singleton_self x
            · exact absurd hx (hnoL_F cL hcL x hxF)
          have hle1 : (ctx.A cL).card ≤ 1 := (card_le_card hsub_z).trans (by rw [card_singleton])
          have := (mem_filter.mp hcL).2; dsimp only [W] at hW6; omega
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
                  conv_lhs => rw [← hu]; rw [sum_union hd]
                  have h0 : ∑ cL ∈ ctx.Light, (if f ∈ ctx.A cL then 1 else 0) = 0 :=
                    sum_eq_zero fun cL hcL => if_neg (hnoL_F cL hcL f hf)
                  omega
            _ = ∑ cH ∈ ctx.Heavy, ∑ f ∈ ctx.F, (if f ∈ ctx.A cH then 1 else 0) := sum_comm
            _ ≤ ∑ cH ∈ ctx.Heavy, (ctx.A cH).card := sum_le_sum fun cH _ => by
                rw [sum_boole, Nat.cast_id]; exact card_le_card fun f hf => (mem_filter.mp hf).2
        have hsum_all_eq : ∑ c : Fin 7, ctx.W c = 28 + (∑ c ∈ ctx.Heavy, ctx.w c) + ∑ cH ∈ ctx.Heavy, (ctx.A cH).card := by
          have hu : ctx.Light ∪ ctx.Heavy = univ := by
            ext c; simp only [Light, Heavy, mem_union, mem_filter, mem_univ, true_and, iff_true]; exact ctx.hw_split c
          have hd : Disjoint ctx.Light ctx.Heavy := disjoint_left.mpr fun c h1 h2 => by
            have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
          conv_lhs => rw [← hu]; rw [sum_union hd]
          have hL28 : ∑ cL ∈ ctx.Light, ctx.W cL = 28 := by
            calc _ = ∑ _cL ∈ ctx.Light, 7 := sum_congr rfl fun cL hcL => hUL7 cL (mem_inter.mpr ⟨hL_in_U cL hcL, hcL⟩)
              _ = 28 := by simp [hL4]
          have hHsp : ∑ cH ∈ ctx.Heavy, ctx.W cH = ∑ cH ∈ ctx.Heavy, ctx.w cH + ∑ cH ∈ ctx.Heavy, (ctx.A cH).card := by
            dsimp only [W]; exact sum_add_distrib
          omega
        have hns_le_F : ctx.need ctx.s ≤ ∑ f ∈ ctx.F, ctx.need f := single_le_sum (fun _ _ => Nat.zero_le _) ctx.hsF
        have hds8 : ctx.d2 ctx.s = 8 := by omega
        have hsumF2 : ∑ f ∈ ctx.F, ctx.need f = 2 := by omega
        have hsum50 : ∑ c : Fin 7, ctx.W c = 50 := by omega
        obtain ⟨f2, hf2F, hf2ne⟩ := exists_mem_ne (by omega : 1 < ctx.F.card) ctx.s
        have hf2_need0 : ctx.need f2 = 0 := by
          have hsp := add_sum_erase ctx.F ctx.need ctx.hsF
          have hle := single_le_sum (f := ctx.need) (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨hf2ne, hf2F⟩)
          omega
        have hf2_d40 : ctx.d4 f2 = 0 := by
          have hnd := ctx.hneed_def f2; rw [if_pos (ctx.hFsub hf2F), if_pos hf2F] at hnd
          change ctx.need f2 = ctx.d2 f2 - 6 at hnd; have := ctx.deg12 f2; have := ctx.P_q_le3 (ctx.hFsub hf2F); omega
        have hPdiff_W1 : ∀ v ∈ ctx.P \ ctx.F, ctx.d4 v = 1 := fun v hv => by
          by_contra hne
          have hv0 : ctx.d4 v = 0 := by have := ctx.P_q_le3 (mem_sdiff.mp hv).1; omega
          have hvne : v ≠ f2 := fun h => (mem_sdiff.mp hv).2 (h ▸ hf2F)
          have h2le : 2 ≤ (ctx.P.filter fun x => ctx.d4 x = 0).card := by
            have hsub : ({v, f2} : Finset (Fin 13)) ⊆ ctx.P.filter fun x => ctx.d4 x = 0 :=
              insert_subset (mem_filter.mpr ⟨(mem_sdiff.mp hv).1, hv0⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨ctx.hFsub hf2F, hf2_d40⟩))
            have := card_le_card hsub; rw [card_pair hvne] at this; exact this
          omega
        have hsum_Pdiff_le8 : ∑ v ∈ ctx.P \ ctx.F, ctx.need v ≤ 8 := by
          calc _ ≤ ∑ _v ∈ ctx.P \ ctx.F, 2 := sum_le_sum fun v hv => by
                have hvP := (mem_sdiff.mp hv).1; have hvnF := (mem_sdiff.mp hv).2
                have hd4 := hPdiff_W1 v hv; have h12 := ctx.deg12 v
                have hdx := ctx.hsmax v hvP; change ctx.d2 v ≤ ctx.d2 ctx.s at hdx
                have hnd := ctx.hneed_def v; rw [if_pos hvP, if_neg hvnF] at hnd
                change ctx.need v = ctx.d2 v - 5 at hnd; omega
            _ = 8 := by rw [sum_const, smul_eq_mul, hPdiff_4]
        have hsp : ∑ v ∈ ctx.P \ ctx.F, ctx.need v + ∑ f ∈ ctx.F, ctx.need f = ∑ v ∈ ctx.P, ctx.need v := by
          rw [← sum_union disjoint_sdiff_self_left, sdiff_union_of_subset ctx.hFsub]
        have hsw := ctx.sumW_eq_need; omega
      · -- P = 7, F = 3, |A c0| = 3, sumW <= 48!
        have hF3 : ctx.F.card = 3 := by have := ctx.F_ge3_of_P7 hP7eq; omega
        have h48 := ctx.sumW_P7 hP7eq
        have hPdiff_4 : (ctx.P \ ctx.F).card = 4 := by rw [card_sdiff_of_subset ctx.hFsub, hP7eq, hF3]
        obtain ⟨z, hz⟩ := card_pos.mp (by rw [card_sdiff_of_subset (subset_sdiff.mpr ⟨ctx.hAsub c0, hA0_disjF⟩), hPdiff_4, hA0_3]; omega : 0 < ((ctx.P \ ctx.F) \ ctx.A c0).card)
        have hzP : z ∈ ctx.P := (mem_sdiff.mp (mem_sdiff.mp hz).1).1
        have hznF : z ∉ ctx.F := (mem_sdiff.mp (mem_sdiff.mp hz).1).2
        have hznA0 : z ∉ ctx.A c0 := (mem_sdiff.mp hz).2
        have hLout_subFz : ∀ cL ∈ ctx.Light, cL ∉ U → ctx.A cL ⊆ insert z ctx.F := fun cL hcL hcLU x hxA => by
          by_cases hxF : x ∈ ctx.F
          · exact mem_insert_of_mem hxF
          · by_cases hxA0 : x ∈ ctx.A c0
            · exfalso
              have hpos : 1 ≤ ctx.saved U x := card_pos.mpr ⟨cL, mem_filter.mpr ⟨mem_univ cL, hcLU, hxA⟩⟩
              have := (hst0 x hxA0).2.2.1; omega
            · have hx_in : x ∈ (ctx.P \ ctx.F) \ ctx.A c0 := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨ctx.hAsub cL hxA, hxF⟩, hxA0⟩
              have hsing : ((ctx.P \ ctx.F) \ ctx.A c0).card = 1 := by
                rw [card_sdiff_of_subset (subset_sdiff.mpr ⟨ctx.hAsub c0, hA0_disjF⟩), hPdiff_4, hA0_3]
              obtain ⟨y, hy⟩ := card_eq_one.mp hsing
              have hxz : x = z := (mem_singleton.mp (hy ▸ hx_in)).trans (mem_singleton.mp (hy ▸ hz)).symm
              exact mem_insert.mpr (Or.inl hxz)
        have hLout_ge7 : ∀ cL ∈ ctx.Light, cL ∉ U → 7 ≤ ctx.W cL := fun cL hcL hcLU => by
          obtain ⟨h6, h6nf⟩ := hLout_ge6 cL hcL hcLU
          by_contra hlt
          have hW6 : ctx.W cL = 6 := by omega
          have hsub_z : ctx.A cL ⊆ {z} := fun x hx => by
            rcases mem_insert.mp (hLout_subFz cL hcL hcLU hx) with rfl | hxF
            · exact mem_singleton_self x
            · exact absurd hx (h6nf hW6 x hxF)
          have hle1 : (ctx.A cL).card ≤ 1 := (card_le_card hsub_z).trans (by rw [card_singleton])
          have := (mem_filter.mp hcL).2; dsimp only [W] at hW6; omega
        have hsum_all_ge : 28 + (∑ c ∈ ctx.Heavy, ctx.w c) + ∑ cH ∈ ctx.Heavy, (ctx.A cH).card ≤ ∑ c : Fin 7, ctx.W c := by
          have hu : ctx.Light ∪ ctx.Heavy = univ := by
            ext c; simp only [Light, Heavy, mem_union, mem_filter, mem_univ, true_and, iff_true]; exact ctx.hw_split c
          have hd : Disjoint ctx.Light ctx.Heavy := disjoint_left.mpr fun c h1 h2 => by
            have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
          conv_rhs => rw [← hu]
          rw [sum_union hd]
          have hL28 : 28 ≤ ∑ cL ∈ ctx.Light, ctx.W cL := by
            calc 28 = ∑ _cL ∈ ctx.Light, 7 := by simp [hL4]
              _ ≤ ∑ cL ∈ ctx.Light, ctx.W cL := sum_le_sum fun cL hcL => by
                by_cases hcU : cL ∈ U
                · exact (hUL7 cL (mem_inter.mpr ⟨hcU, hcL⟩)).ge
                · exact hLout_ge7 cL hcL hcU
          have hHsp : ∑ cH ∈ ctx.Heavy, ctx.W cH = ∑ cH ∈ ctx.Heavy, ctx.w cH + ∑ cH ∈ ctx.Heavy, (ctx.A cH).card := by
            dsimp only [W]; exact sum_add_distrib
          omega
        have hsumHA_le1 : ∑ cH ∈ ctx.Heavy, (ctx.A cH).card ≤ 1 := by omega
        obtain ⟨v2, hv2⟩ := card_pos.mp (by rw [card_erase_of_mem hv1]; omega : 0 < ((ctx.A c0 |>.filter fun v => ctx.d4 v = 1).erase v1).card)
        have hv2ne : v2 ≠ v1 := (mem_erase.mp hv2).1
        have hv2A : v2 ∈ ctx.A c0 := (mem_filter.mp (mem_of_mem_erase hv2)).1
        have hv2_d4 : ctx.d4 v2 = 1 := (mem_filter.mp (mem_of_mem_erase hv2)).2
        have hv2_need2 : 2 ≤ ctx.need v2 := by
          have h12 := ctx.deg12 v2; have hq := ctx.P_q_le3 (ctx.hAsub c0 hv2A)
          have hnd := ctx.hneed_def v2; rw [if_pos (ctx.hAsub c0 hv2A), if_neg (hst0 v2 hv2A).2.1] at hnd
          change ctx.need v2 = ctx.d2 v2 - 5 at hnd; omega
        have hUL_ge2 : 2 ≤ (U ∩ ctx.Light).card := by
          by_contra hlt
          have hUL_eq : U ∩ ctx.Light = {c0} :=
            (eq_of_subset_of_card_le (singleton_subset_iff.mpr hc0UL) (by rw [card_singleton]; omega)).symm
          have hexH : ∀ v ∈ ctx.A c0, 2 ≤ ctx.need v → ∃ cH ∈ ctx.Heavy, v ∈ ctx.A cH := fun v hvA hnv2 => by
            by_contra hnone; push Not at hnone
            have hsub : univ.filter (fun c : Fin 7 => v ∈ ctx.A c) ⊆ {c0} := fun c hc => by
              have hvAc := (mem_filter.mp hc).2
              by_cases hcU : c ∈ U
              · rcases ctx.hw_split c with h4 | h6
                · exact hUL_eq ▸ mem_inter.mpr ⟨hcU, mem_filter.mpr ⟨mem_univ c, h4⟩⟩
                · exact absurd hvAc (hnone c (mem_filter.mpr ⟨mem_univ c, h6⟩))
              · exfalso
                have hpos : 1 ≤ ctx.saved U v := card_pos.mpr ⟨c, mem_filter.mpr ⟨mem_univ c, hcU, hvAc⟩⟩
                have := (hst0 v hvA).2.2.1; omega
            have hc := card_le_card hsub; rw [ctx.hAdeg v (ctx.hAsub c0 hvA), card_singleton] at hc; omega
          obtain ⟨cH1, hcH1, hv1H⟩ := hexH v1 hv1A hv1_need2
          obtain ⟨cH2, hcH2, hv2H⟩ := hexH v2 hv2A hv2_need2
          by_cases hEqH : cH1 = cH2
          · subst hEqH
            have h2 : 2 ≤ (ctx.A cH1).card := by
              have hsub : ({v1, v2} : Finset (Fin 13)) ⊆ ctx.A cH1 := insert_subset hv1H (singleton_subset_iff.mpr hv2H)
              have := card_le_card hsub; rw [card_pair hv2ne.symm] at this; exact this
            have := single_le_sum (f := fun c => (ctx.A c).card) (fun _ _ => Nat.zero_le _) hcH1; omega
          · have h2 : 2 ≤ ∑ cH ∈ ctx.Heavy, (ctx.A cH).card := by
              have hsub : ({cH1, cH2} : Finset (Fin 7)) ⊆ ctx.Heavy := insert_subset hcH1 (singleton_subset_iff.mpr hcH2)
              have h1 := sum_le_sum_of_subset (f := fun c => (ctx.A c).card) hsub
              rw [sum_pair hEqH] at h1
              have hp1 : 1 ≤ (ctx.A cH1).card := card_pos.mpr ⟨v1, hv1H⟩
              have hp2 : 1 ≤ (ctx.A cH2).card := card_pos.mpr ⟨v2, hv2H⟩
              omega
            omega
        have hL_in_U : ∀ cL ∈ ctx.Light, cL ∈ U := fun cL hcL => by
          by_contra hcLU
          have hW7 := hLout_ge7 cL hcL hcLU
          have hAcL_3 : 3 ≤ (ctx.A cL).card := by have := (mem_filter.mp hcL).2; dsimp only [W] at hW7; omega
          have hsubFz := hLout_subFz cL hcL hcLU
          have hsd_sub : ctx.A cL \ ctx.F ⊆ {z} := fun x hx => by
            rcases mem_insert.mp (hsubFz (mem_sdiff.mp hx).1) with rfl | hxF
            · exact mem_singleton_self x
            · exact absurd hxF (mem_sdiff.mp hx).2
          have hsd_le1 : (ctx.A cL \ ctx.F).card ≤ 1 := (card_le_card hsd_sub).trans (by rw [card_singleton])
          have hWnf5 : ctx.Wnf cL ≤ 5 := by have := (mem_filter.mp hcL).2; dsimp only [Wnf]; omega
          have hinter_ge2 : 2 ≤ (ctx.A cL ∩ ctx.F).card := by
            have := card_sdiff_add_card_inter (ctx.A cL) ctx.F; omega
          obtain ⟨c1, hc1UL, hne10⟩ := exists_mem_ne (by omega : 1 < (U ∩ ctx.Light).card) c0
          have hsub01 : ctx.A cL ∩ ctx.F ⊆ ctx.S c0 ∩ ctx.S c1 := fun f hf =>
            mem_inter.mpr ⟨hswap_in_S cL hcL hcLU hWnf5 c0 hc0UL f (mem_inter.mp hf).1 (mem_inter.mp hf).2,
              hswap_in_S cL hcL hcLU hWnf5 c1 hc1UL f (mem_inter.mp hf).1 (mem_inter.mp hf).2⟩
          have hmul := card_inter_S_le_mul ctx.L ctx.hlin ctx.c3 hne10.symm
          have hc0_1 := ctx.hlight_sing c0 hw0_4
          have hc1_1 := ctx.hlight_sing c1 (mem_filter.mp (mem_inter.mp hc1UL).2).2
          dsimp only at hmul
          rw [← ctx.hS_def c0, ← ctx.hS_def c1, hc0_1, hc1_1] at hmul
          have := hinter_ge2.trans (card_le_card hsub01); omega
        have hns_le1 : ctx.need ctx.s ≤ ∑ cH ∈ ctx.Heavy, (ctx.A cH).card := by
          have hsub : univ.filter (fun c : Fin 7 => ctx.s ∈ ctx.A c) ⊆ ctx.Heavy := fun c hc => by
            rcases ctx.hw_split c with h4 | h6
            · exfalso; exact hUL_disjF c (mem_inter.mpr ⟨hL_in_U c (mem_filter.mpr ⟨mem_univ c, h4⟩), mem_filter.mpr ⟨mem_univ c, h4⟩⟩) ctx.s ctx.hsF (mem_filter.mp hc).2
            · exact mem_filter.mpr ⟨mem_univ c, h6⟩
          calc ctx.need ctx.s = (univ.filter fun c : Fin 7 => ctx.s ∈ ctx.A c).card := (ctx.hAdeg ctx.s (ctx.hFsub ctx.hsF)).symm
            _ = ∑ c ∈ univ.filter (fun c : Fin 7 => ctx.s ∈ ctx.A c), 1 := by simp
            _ ≤ ∑ c ∈ univ.filter (fun c : Fin 7 => ctx.s ∈ ctx.A c), (ctx.A c).card :=
                sum_le_sum fun c hc => card_pos.mpr ⟨ctx.s, (mem_filter.mp hc).2⟩
            _ ≤ ∑ cH ∈ ctx.Heavy, (ctx.A cH).card := sum_le_sum_of_subset hsub
        omega

set_option maxHeartbeats 1200000 in
lemma peel_WL_eq8_K1 (ctx : CtxH2) {U : Finset (Fin 7)} (hUsub : U ⊆ ctx.Active)
    (hP4 : 4 ≤ ctx.P.card) (hno : ∀ c ∈ U, ¬ ctx.CanLast U c)
    {c0 : Fin 7} (hc0U : c0 ∈ U) (hc0L : c0 ∈ ctx.Light) (hW0_8 : ctx.W c0 = 8)
    {cLow : Fin 7} (hcLowL : cLow ∈ ctx.Light) (hcLowU : cLow ∉ U) (hWLow6 : ctx.W cLow ≤ 6) : False := by
  have hw0_4 : ctx.w c0 ≤ 4 := (mem_filter.mp hc0L).2
  have hwLow_4 : ctx.w cLow ≤ 4 := (mem_filter.mp hcLowL).2
  let Low := ctx.Light.filter fun c => c ∉ U ∧ ctx.W c ≤ 6
  have hcLow_mem : cLow ∈ Low := mem_filter.mpr ⟨hcLowL, hcLowU, hWLow6⟩
  have hdb : ∀ v ∈ ctx.A c0, Low.card ≤ ctx.Hbonus v c0 + ctx.saved U v := fun v hvA => by
    have hsub : Low ⊆ univ.filter fun c' : Fin 7 => c' ∉ U ∧ ctx.w c' ≤ 4 ∧
        (ctx.W c' + 2 ≤ ctx.W c0 ∨ (6 ≤ ctx.w c0 ∧ ctx.W c' + 1 ≤ ctx.W c0)) := fun c hc => by
      obtain ⟨hcL, hcU, hW6⟩ := mem_filter.mp hc
      exact mem_filter.mpr ⟨mem_univ c, hcU, (mem_filter.mp hcL).2, Or.inl (by omega)⟩
    exact (card_le_card hsub).trans (ctx.double_bonus_of_light_out hc0U hvA)
  have hLow_eq1 : Low.card = 1 := by
    have hpos : 1 ≤ Low.card := card_pos.mpr ⟨cLow, hcLow_mem⟩
    by_contra hne
    have hge2 : 2 ≤ Low.card := by omega
    refine hno c0 hc0U (Or.inl fun b => ?_)
    by_cases hbr : (ctx.A c0).card ≤ b
    · exact (card_le_card (filter_subset _ _)).trans hbr
    · have h0 : ((ctx.A c0).filter fun v => ctx.score U c0 v ≤ b).card = 0 := by
        rw [card_eq_zero, eq_empty_iff_forall_notMem]
        intro v hv
        have h1 := ctx.master_score hc0U (mem_filter.mp hv).1
        have h2 := hdb v (mem_filter.mp hv).1
        have h4 := (mem_filter.mp hv).2; dsimp only [W] at hW0_8; omega
      omega
  have hLow_sing : Low = {cLow} :=
    (eq_of_subset_of_card_le (singleton_subset_iff.mpr hcLow_mem) (by rw [card_singleton, hLow_eq1])).symm
  have hLout_ge7 : ∀ c ∈ ctx.Light, c ∉ U → c ≠ cLow → 7 ≤ ctx.W c := fun c hcL hcU hne => by
    by_contra hlt
    have : c ∈ Low := mem_filter.mpr ⟨hcL, hcU, by omega⟩
    exact hne (mem_singleton.mp (hLow_sing ▸ this))
  have hK1_char : ∀ c ∈ U ∩ ctx.Light, ctx.W c = 8 →
      ∀ v ∈ ctx.A c, v ∉ ctx.F ∧ ctx.Hbonus v c + ctx.saved U v = 1 := fun c hcUL hWc8 => by
    have hcU := (mem_inter.mp hcUL).1; have hcL := (mem_inter.mp hcUL).2
    have hdb_c : ∀ v ∈ ctx.A c, 1 ≤ ctx.Hbonus v c + ctx.saved U v := fun v hvA => by
      have hsub : ({cLow} : Finset (Fin 7)) ⊆ univ.filter fun c' : Fin 7 => c' ∉ U ∧ ctx.w c' ≤ 4 ∧
          (ctx.W c' + 2 ≤ ctx.W c ∨ (6 ≤ ctx.w c ∧ ctx.W c' + 1 ≤ ctx.W c)) :=
        singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ cLow, hcLowU, hwLow_4, Or.inl (by omega)⟩)
      have := (card_le_card hsub).trans (ctx.double_bonus_of_light_out hcU hvA)
      rw [card_singleton] at this; exact this
    have hall_ge : ∀ v ∈ ctx.A c, (ctx.A c).card - 1 ≤ ctx.score U c v := fun v hv => by
      have hms := ctx.master_score hcU hv; have h1 := hdb_c v hv; dsimp only [W] at hWc8; omega
    have hall_eq : ∀ v ∈ ctx.A c, ctx.score U c v = (ctx.A c).card - 1 := by
      by_contra hex; push Not at hex
      obtain ⟨v0, hv0A, hv0ne⟩ := hex
      have hv0ge : (ctx.A c).card ≤ ctx.score U c v0 := by have := hall_ge v0 hv0A; omega
      refine hno c hcU (Or.inl fun b => ?_)
      by_cases hbr : (ctx.A c).card ≤ b
      · exact (card_le_card (filter_subset _ _)).trans hbr
      · by_cases hbe : b = (ctx.A c).card - 1
        · have hsub : (ctx.A c).filter (fun v => ctx.score U c v ≤ b) ⊆ (ctx.A c).erase v0 := fun v hv =>
            mem_erase.mpr ⟨fun h => by subst h; have := (mem_filter.mp hv).2; omega, (mem_filter.mp hv).1⟩
          have hc := card_le_card hsub; rw [card_erase_of_mem hv0A] at hc; omega
        · have h0 : ((ctx.A c).filter fun v => ctx.score U c v ≤ b).card = 0 := by
            rw [card_eq_zero, eq_empty_iff_forall_notMem]
            intro v hv; have := hall_ge v (mem_filter.mp hv).1; have := (mem_filter.mp hv).2; omega
          omega
    intro v hv
    have hApos : 1 ≤ (ctx.A c).card := card_pos.mpr ⟨v, hv⟩
    have hms := ctx.master_score hcU hv; have h1 := hdb_c v hv; have heq := hall_eq v hv
    dsimp only [W] at hWc8
    have hnF : v ∉ ctx.F := fun hvF => by rw [if_pos hvF] at hms; omega
    rw [if_neg hnF] at hms; exact ⟨hnF, by omega⟩
  have hst0 := hK1_char c0 (mem_inter.mpr ⟨hc0U, hc0L⟩) hW0_8
  have hA0_disjF : Disjoint (ctx.A c0) ctx.F := disjoint_left.mpr fun v hvA hvF => (hst0 v hvA).1 hvF
  have hF2 : 2 ≤ ctx.F.card := ctx.hF_ge2 hP4
  have hP_ge : (ctx.A c0).card + ctx.F.card ≤ ctx.P.card := by
    rw [← card_union_of_disjoint hA0_disjF]
    exact card_le_card (union_subset (ctx.hAsub c0) ctx.hFsub)
  have hP7 := ctx.hP_le7
  have hw0_4eq : ctx.w c0 = 4 := by
    by_contra hne
    have hw0_3 : ctx.w c0 = 3 := by have := ctx.hw_ge3 c0; omega
    have hA0_5 : (ctx.A c0).card = 5 := by dsimp only [W] at hW0_8; omega
    have hP7eq : ctx.P.card = 7 := by omega
    have := ctx.F_ge3_of_P7 hP7eq; omega
  have hA0_4 : (ctx.A c0).card = 4 := by dsimp only [W] at hW0_8; omega
  have hP67 : ctx.P.card = 6 ∨ ctx.P.card = 7 := by omega
  have hF_exact : (ctx.P.card = 6 ∧ ctx.F.card = 2) ∨ (ctx.P.card = 7 ∧ ctx.F.card = 3) := by
    rcases hP67 with h6 | h7
    · exact Or.inl ⟨h6, by omega⟩
    · have := ctx.F_ge3_of_P7 h7; exact Or.inr ⟨h7, by omega⟩
  have hA0_eq : ctx.A c0 = ctx.P \ ctx.F :=
    eq_of_subset_of_card_le (subset_sdiff.mpr ⟨ctx.hAsub c0, hA0_disjF⟩)
      (by rw [card_sdiff_of_subset ctx.hFsub]; rcases hF_exact with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega)
  have hA0_subLow : ∀ v ∈ ctx.A c0, v ∈ ctx.S cLow ∨ v ∈ ctx.A cLow := fun v hvA => by
    by_contra hneither; push Not at hneither
    have hav := ctx.avail_light_ge2 (ctx.hAsub c0 hvA) hwLow_4 hneither.1
    have hm := ctx.move1 hvA hneither.1 hneither.2 (by omega); omega
  have hA0_not_otherL_S : ∀ v ∈ ctx.A c0, ∀ cL ∈ ctx.Light, cL ≠ cLow → v ∉ ctx.S cL := fun v hvA cL hcL hne hvS => by
    by_cases hEq0 : cL = c0
    · exact (ctx.hAval c0 v hvA).1 (hEq0 ▸ hvS)
    · have hneLow0 : cLow ≠ c0 := fun h => hcLowU (h ▸ hc0U)
      rcases hA0_subLow v hvA with hvSLow | hvALow
      · have h2le : 2 ≤ (univ.filter fun c' : Fin 7 => c' ≠ c0 ∧ v ∈ ctx.S c' ∧
            (ctx.w c' ≤ 4 ∨ ∃ A : ↑ctx.L3, ctx.c3 A = c' ∧ v ∈ A.1 ∧ ctx.w c0 + A.1.card < ctx.w c')).card := by
          have hsub : ({cL, cLow} : Finset (Fin 7)) ⊆ univ.filter fun c' : Fin 7 => c' ≠ c0 ∧ v ∈ ctx.S c' ∧
              (ctx.w c' ≤ 4 ∨ ∃ A : ↑ctx.L3, ctx.c3 A = c' ∧ v ∈ A.1 ∧ ctx.w c0 + A.1.card < ctx.w c') :=
            insert_subset (mem_filter.mpr ⟨mem_univ cL, hEq0, hvS, Or.inl (mem_filter.mp hcL).2⟩)
              (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ cLow, hneLow0, hvSLow, Or.inl hwLow_4⟩))
          have := card_le_card hsub; rw [card_pair hne] at this; exact this
        have hHb := ctx.Hbonus_ge_light_and_heavy v c0; have := (hst0 v hvA).2; omega
      · have h1 : 1 ≤ (univ.filter fun c' : Fin 7 => c' ≠ c0 ∧ v ∈ ctx.S c' ∧
            (ctx.w c' ≤ 4 ∨ ∃ A : ↑ctx.L3, ctx.c3 A = c' ∧ v ∈ A.1 ∧ ctx.w c0 + A.1.card < ctx.w c')).card :=
          card_pos.mpr ⟨cL, mem_filter.mpr ⟨mem_univ cL, hEq0, hvS, Or.inl (mem_filter.mp hcL).2⟩⟩
        have hHb := ctx.Hbonus_ge_light_and_heavy v c0
        have hsav1 : 1 ≤ ctx.saved U v := card_pos.mpr ⟨cLow, mem_filter.mpr ⟨mem_univ cLow, hcLowU, hvALow⟩⟩
        have := (hst0 v hvA).2; omega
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
      have hHb := ctx.Hbonus_ge_light_and_heavy v c
      omega
    · have hsav1 : 1 ≤ ctx.saved U v := card_pos.mpr ⟨cLow, mem_filter.mpr ⟨mem_univ cLow, hcLowU, hvALow⟩⟩
      omega
  have hL_only_cLow_out : ∀ cL ∈ ctx.Light, cL ≠ cLow → cL ∈ U := fun cL hcL hne => by
    by_contra hcLU
    have hW7 := hLout_ge7 cL hcL hcLU hne
    have hsubF : ctx.A cL ⊆ ctx.F := fun x hxA => by
      by_contra hxnF
      exact hA0_not_otherOut_A x (hA0_eq.symm ▸ mem_sdiff.mpr ⟨ctx.hAsub cL hxA, hxnF⟩) cL hcLU hne hxA
    have hAcL_3 : 3 ≤ (ctx.A cL).card := by have := (mem_filter.mp hcL).2; dsimp only [W] at hW7; omega
    rcases hF_exact with ⟨_, hF2eq⟩ | ⟨hP7eq, hF3eq⟩
    · have := hAcL_3.trans (card_le_card hsubF); omega
    · have hAcL_eqF : ctx.A cL = ctx.F := eq_of_subset_of_card_le hsubF (by omega)
      have hWnf4 : ctx.Wnf cL ≤ 4 := by
        have hsd : ctx.A cL \ ctx.F = ∅ := sdiff_eq_empty_iff_subset.mpr hsubF
        dsimp only [Wnf]; rw [hsd, card_empty, add_zero]; exact (mem_filter.mp hcL).2
      obtain ⟨v0, hv0A⟩ := card_pos.mp (by omega : 0 < (ctx.A c0).card)
      have hv0_notSL : v0 ∉ ctx.S cL := hA0_not_otherL_S v0 hv0A cL hcL hne
      have hv0_notAL : v0 ∉ ctx.A cL := hA0_not_otherOut_A v0 hv0A cL hcLU hne
      have hav_v0 : 1 ≤ ctx.avail v0 cL := by
        have := ctx.avail_light_ge2 (ctx.hAsub c0 hv0A) (mem_filter.mp hcL).2 hv0_notSL; omega
      have hF_subS0 : ctx.F ⊆ ctx.S c0 := fun f hfF => by
        by_contra hfnotS0
        have hav_f : 1 ≤ ctx.avail f c0 := by have := ctx.avail_light_ge2 (ctx.hFsub hfF) hw0_4 hfnotS0; omega
        have hsw := ctx.swap2NF hw0_4 (mem_filter.mp hcL).2 hv0A (hst0 v0 hv0A).1 hv0_notSL hv0_notAL hav_v0
          (hAcL_eqF.symm ▸ hfF) hfF hfnotS0 (fun h => (hst0 f h).1 hfF) hav_f
        have hWnf0 : ctx.Wnf c0 = 8 := by
          have hsd : ctx.A c0 \ ctx.F = ctx.A c0 := sdiff_eq_left.mpr hA0_disjF
          dsimp only [Wnf]; rw [hsd]; exact hW0_8
        omega
      obtain ⟨B0, hB0eq⟩ := card_eq_one.mp (ctx.hlight_sing c0 hw0_4)
      have hS0_eq : ctx.S c0 = B0.1 := by rw [ctx.hS_def c0, hB0eq, singleton_biUnion]
      have hB0_4 : B0.1.card = 4 := by rw [ctx.hw_def c0, hS0_eq] at hw0_4eq; exact hw0_4eq
      have hsubBP : ctx.F ⊆ B0.1 ∩ ctx.P := fun x hx => mem_inter.mpr ⟨hS0_eq ▸ hF_subS0 hx, ctx.hFsub hx⟩
      have h3le : 3 ≤ (B0.1 ∩ ctx.P).card := by have := card_le_card hsubBP; omega
      rcases ctx.hF_blk B0.1 (mem_filter.mpr ⟨(mem_filter.mp B0.2).1, hB0_4⟩) (by omega) with heq | hge <;> omega
  have hWLow_ge4 : 4 ≤ ctx.W cLow := by
    have hsub : ctx.A c0 ⊆ ctx.S cLow ∪ ctx.A cLow := fun v hv => by
      rcases hA0_subLow v hv with h | h; exact mem_union_left _ h; exact mem_union_right _ h
    have hc := (card_le_card hsub).trans (card_union_le (ctx.S cLow) (ctx.A cLow))
    rw [← ctx.hw_def cLow] at hc; dsimp only [W]; omega
  have hL_er_ge8 : ∀ cL ∈ ctx.Light.erase cLow, cL ∈ U ∧ 8 ≤ ctx.W cL := fun cL hcL => by
    have hcU := hL_only_cLow_out cL (mem_of_mem_erase hcL) (mem_erase.mp hcL).1
    exact ⟨hcU, hU_ge8 cL hcU⟩
  have hsum_all_ge : (∑ c ∈ ctx.Heavy, ctx.w c) + 8 * (ctx.Light.card - 1) + ctx.W cLow ≤ ∑ c : Fin 7, ctx.W c := by
    have hu : ctx.Light ∪ ctx.Heavy = univ := by
      ext c; simp only [Light, Heavy, mem_union, mem_filter, mem_univ, true_and, iff_true]; exact ctx.hw_split c
    have hd : Disjoint ctx.Light ctx.Heavy := disjoint_left.mpr fun c h1 h2 => by
      have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    conv_rhs => rw [← hu]
    rw [sum_union hd]
    have hLsum : 8 * (ctx.Light.card - 1) + ctx.W cLow ≤ ∑ cL ∈ ctx.Light, ctx.W cL := by
      have hsp := add_sum_erase ctx.Light ctx.W hcLowL
      have her : 8 * (ctx.Light.card - 1) ≤ ∑ cL ∈ ctx.Light.erase cLow, ctx.W cL := by
        calc 8 * (ctx.Light.card - 1) = ∑ _cL ∈ ctx.Light.erase cLow, 8 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hcLowL, mul_comm]
          _ ≤ _ := sum_le_sum fun cL hcL => (hL_er_ge8 cL hcL).2
      omega
    have hHsum : ∑ c ∈ ctx.Heavy, ctx.w c ≤ ∑ c ∈ ctx.Heavy, ctx.W c :=
      sum_le_sum fun c _ => by dsimp only [W]; omega
    omega
  have hsum50 : ∑ c : Fin 7, ctx.W c ≤ 50 := by
    rcases hP67 with h6 | h7
    · exact ctx.sumW_P6 h6
    · have := ctx.sumW_P7 h7; omega
  obtain ⟨hH1, hH1_12, hH2_15, _⟩ := ctx.heavy_profile_5
  have hLH7 := ctx.light_add_heavy; have hHle3 := ctx.heavy_le3
  have hH3 : ctx.Heavy.card = 3 := by
    by_contra hne
    by_cases h1 : ctx.Heavy.card = 1
    · have := hH1_12 h1; omega
    · have h2 : ctx.Heavy.card = 2 := by omega
      have := hH2_15 h2; omega
  have hL4 : ctx.Light.card = 4 := by omega
  obtain ⟨hH_eq_aH, haH_ge1⟩ := ctx.heavy3_sum_w_eq hH3
  have hA0_sub_er : ∀ cL ∈ ctx.Light.erase cLow, ctx.A c0 ⊆ ctx.A cL := fun cL hcL => by
    have hcL_m := mem_of_mem_erase hcL; have hcU := (hL_er_ge8 cL hcL).1; have hW8 := (hL_er_ge8 cL hcL).2
    by_cases hW8eq : ctx.W cL = 8
    · have hstc := hK1_char cL (mem_inter.mpr ⟨hcU, hcL_m⟩) hW8eq
      have hsub : ctx.A cL ⊆ ctx.A c0 := fun x hx => hA0_eq.symm ▸ mem_sdiff.mpr ⟨ctx.hAsub cL hx, (hstc x hx).1⟩
      have hle4 : (ctx.A cL).card ≤ 4 := (card_le_card hsub).trans (by rw [hA0_4])
      have hw4 : ctx.w cL = 4 := by have := (mem_filter.mp hcL_m).2; dsimp only [W] at hW8eq; omega
      exact (eq_of_subset_of_card_le hsub (by dsimp only [W] at hW8eq; omega)).symm.subset
    · have hW9 : 9 ≤ ctx.W cL := by omega
      have hAcL_5 : 5 ≤ (ctx.A cL).card := by have := (mem_filter.mp hcL_m).2; dsimp only [W] at hW9; omega
      have hsubLow : ctx.A cL ⊆ ctx.S cLow ∪ ctx.A cLow := fun v hvA => by
        by_cases hvS : v ∈ ctx.S cLow
        · exact mem_union_left _ hvS
        · by_cases hvA' : v ∈ ctx.A cLow
          · exact mem_union_right _ hvA'
          · exfalso
            have hav := ctx.avail_light_ge2 (ctx.hAsub cL hvA) hwLow_4 hvS
            have hm := ctx.move1 hvA hvS hvA' (by omega); omega
      have hWLow_ge5 : 5 ≤ ctx.W cLow := by
        have hc := (card_le_card hsubLow).trans (card_union_le (ctx.S cLow) (ctx.A cLow))
        rw [← ctx.hw_def cLow] at hc; dsimp only [W]; omega
      have hsum_all_9 : ∑ c ∈ ctx.Heavy, ctx.w c + ∑ c ∈ ctx.Heavy, (ctx.A c).card + 25 + ctx.W cLow ≤ ∑ c : Fin 7, ctx.W c := by
        have hu : ctx.Light ∪ ctx.Heavy = univ := by
          ext c; simp only [Light, Heavy, mem_union, mem_filter, mem_univ, true_and, iff_true]; exact ctx.hw_split c
        have hd : Disjoint ctx.Light ctx.Heavy := disjoint_left.mpr fun c h1 h2 => by
          have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
        conv_rhs => rw [← hu]; rw [sum_union hd]
        have hHsp : ∑ c ∈ ctx.Heavy, ctx.W c = ∑ c ∈ ctx.Heavy, ctx.w c + ∑ c ∈ ctx.Heavy, (ctx.A c).card := by
          dsimp only [W]; exact sum_add_distrib
        have hLsp := add_sum_erase ctx.Light ctx.W hcLowL
        have hLsp2 := add_sum_erase (ctx.Light.erase cLow) ctx.W hcL
        have her2 : 16 ≤ ∑ x ∈ (ctx.Light.erase cLow).erase cL, ctx.W x := by
          calc 16 = ∑ _x ∈ (ctx.Light.erase cLow).erase cL, 8 := by
                rw [sum_const, smul_eq_mul, card_erase_of_mem hcL, card_erase_of_mem hcLowL, hL4]
            _ ≤ _ := sum_le_sum fun x hx => (hL_er_ge8 x (mem_of_mem_erase hx)).2
        omega
      by_cases hP7eq : ctx.P.card = 7
      · exfalso; have := ctx.sumW_P7 hP7eq; omega
      · by_cases hWLow6eq : ctx.W cLow = 6
        · exfalso
          have haH1 : ∑ c ∈ ctx.Heavy, ctx.a c = 1 := by omega
          have hHA0 : ∑ c ∈ ctx.Heavy, (ctx.A c).card = 0 := by omega
          exact ctx.no_two_empty_w6_of_A3 hH3 haH1 hP4 (by omega) (by omega) fun cH hcH _ => by
            rw [← card_eq_zero]; have := single_le_sum (f := fun c => (ctx.A c).card) (fun _ _ => Nat.zero_le _) hcH; omega
        · have hWLow5 : ctx.W cLow = 5 := by omega
          have hSA_eq : ctx.S cLow ∪ ctx.A cLow = ctx.A cL :=
            (eq_of_subset_of_card_le hsubLow (by
              have := card_union_le (ctx.S cLow) (ctx.A cLow); rw [← ctx.hw_def cLow] at this
              dsimp only [W] at hWLow5; omega)).symm
          intro v hv
          rw [← hSA_eq]
          rcases hA0_subLow v hv with h | h; exact mem_union_left _ h; exact mem_union_right _ h
  have hA0_need3 : ∀ v ∈ ctx.A c0, 3 ≤ ctx.need v := fun v hvA => by
    have hsub : ctx.Light.erase cLow ⊆ univ.filter fun c : Fin 7 => v ∈ ctx.A c := fun cL hcL =>
      mem_filter.mpr ⟨mem_univ cL, hA0_sub_er cL hcL hvA⟩
    have hc := card_le_card hsub
    rw [card_erase_of_mem hcLowL, hL4, ctx.hAdeg v (ctx.hAsub c0 hvA)] at hc; exact hc
  have hW0_1 : (ctx.P.filter fun v => ctx.d4 v = 0).card ≤ 1 := by have := ctx.two_W0P_add_P_le9; omega
  have hA0_W1_ge3 : 3 ≤ (ctx.A c0 |>.filter fun v => ctx.d4 v = 1).card := by
    have hu : (ctx.A c0 |>.filter fun v => ctx.d4 v = 0) ∪ (ctx.A c0 |>.filter fun v => ctx.d4 v = 1) = ctx.A c0 := by
      ext v; simp only [mem_union, mem_filter]; constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hv; have := ctx.P_q_le3 (ctx.hAsub c0 hv); by_cases h0 : ctx.d4 v = 0; exact Or.inl ⟨hv, h0⟩; exact Or.inr ⟨hv, by omega⟩
    have hd : Disjoint (ctx.A c0 |>.filter fun v => ctx.d4 v = 0) (ctx.A c0 |>.filter fun v => ctx.d4 v = 1) :=
      disjoint_left.mpr fun v h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    have hsp := card_union_of_disjoint hd; rw [hu, hA0_4] at hsp
    have hle : (ctx.A c0 |>.filter fun v => ctx.d4 v = 0).card ≤ (ctx.P.filter fun v => ctx.d4 v = 0).card :=
      card_le_card fun v hv => mem_filter.mpr ⟨ctx.hAsub c0 (mem_filter.mp hv).1, (mem_filter.mp hv).2⟩
    omega
  have hA0_W1_need4 : ∀ v ∈ ctx.A c0 |>.filter fun v => ctx.d4 v = 1, ctx.need v = 4 ∧ ctx.d2 v = 9 := fun v hv => by
    obtain ⟨hvA, hd4⟩ := mem_filter.mp hv
    have h3 := hA0_need3 v hvA; have h12 := ctx.deg12 v; have hq := ctx.P_q_le3 (ctx.hAsub c0 hvA)
    have hnd := ctx.hneed_def v; rw [if_pos (ctx.hAsub c0 hvA), if_neg (hst0 v hvA).1] at hnd
    change ctx.need v = ctx.d2 v - 5 at hnd; omega
  obtain ⟨v1, hv1⟩ := card_pos.mp (by omega : 0 < (ctx.A c0 |>.filter fun v => ctx.d4 v = 1).card)
  have hns_ge3 : 3 ≤ ctx.need ctx.s := by
    have h9 := (hA0_W1_need4 v1 hv1).2
    have hle := ctx.hsmax v1 (ctx.hAsub c0 (mem_filter.mp hv1).1); change ctx.d2 v1 ≤ ctx.d2 ctx.s at hle
    have hnd := ctx.hneed_def ctx.s; rw [if_pos (ctx.hFsub ctx.hsF), if_pos ctx.hsF] at hnd
    change ctx.need ctx.s = ctx.d2 ctx.s - 6 at hnd; omega
  have hsum_A0_15 : 15 ≤ ∑ v ∈ ctx.A c0, ctx.need v := by
    have hu : (ctx.A c0 |>.filter fun v => ctx.d4 v = 1) ∪ (ctx.A c0 |>.filter fun v => ctx.d4 v = 0) = ctx.A c0 := by
      ext v; simp only [mem_union, mem_filter]; constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hv; have := ctx.P_q_le3 (ctx.hAsub c0 hv); by_cases h0 : ctx.d4 v = 0; exact Or.inr ⟨hv, h0⟩; exact Or.inl ⟨hv, by omega⟩
    have hd : Disjoint (ctx.A c0 |>.filter fun v => ctx.d4 v = 1) (ctx.A c0 |>.filter fun v => ctx.d4 v = 0) :=
      disjoint_left.mpr fun v h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    have hsp : ∑ v ∈ ctx.A c0, ctx.need v =
        ∑ v ∈ ctx.A c0 |>.filter (fun v => ctx.d4 v = 1), ctx.need v +
        ∑ v ∈ ctx.A c0 |>.filter (fun v => ctx.d4 v = 0), ctx.need v := by
      conv_lhs => rw [← hu]; exact sum_union hd
    have h1 : 4 * (ctx.A c0 |>.filter fun v => ctx.d4 v = 1).card ≤ ∑ v ∈ ctx.A c0 |>.filter (fun v => ctx.d4 v = 1), ctx.need v := by
      calc _ = ∑ _v ∈ ctx.A c0 |>.filter (fun v => ctx.d4 v = 1), 4 := by simp [mul_comm]
        _ ≤ _ := sum_le_sum fun v hv => (hA0_W1_need4 v hv).1.ge
    have h0 : 3 * (ctx.A c0 |>.filter fun v => ctx.d4 v = 0).card ≤ ∑ v ∈ ctx.A c0 |>.filter (fun v => ctx.d4 v = 0), ctx.need v := by
      calc _ = ∑ _v ∈ ctx.A c0 |>.filter (fun v => ctx.d4 v = 0), 3 := by simp [mul_comm]
        _ ≤ _ := sum_le_sum fun v hv => hA0_need3 v (mem_filter.mp hv).1
    have hcs := card_union_of_disjoint hd; rw [hu, hA0_4] at hcs
    omega
  have hsum_P_ge18 : 18 ≤ ∑ v ∈ ctx.P, ctx.need v := by
    have hsub : ctx.A c0 ∪ ctx.F ⊆ ctx.P := union_subset (ctx.hAsub c0) ctx.hFsub
    have h1 := sum_le_sum_of_subset (f := ctx.need) hsub
    rw [sum_union hA0_disjF] at h1
    have h2 := single_le_sum (f := ctx.need) (fun _ _ => Nat.zero_le _) ctx.hsF
    omega
  have hsw := ctx.sumW_eq_need; omega


set_option maxHeartbeats 1200000 in
lemma peel_U_sub_heavy (ctx : CtxH2) {U : Finset (Fin 7)} (hUsub : U ⊆ ctx.Active)
    (hUne : U.Nonempty) (hP4 : 4 ≤ ctx.P.card) (hno : ∀ c ∈ U, ¬ ctx.CanLast U c)
    (hall8 : ∀ c ∈ U, 8 ≤ ctx.W c) (hU_H : U ⊆ ctx.Heavy) : False := by
  by_cases hall11 : ∀ c ∈ U, ctx.w c = 11
  · obtain ⟨c, hcU, hcl⟩ := ctx.peel_all_w11 hUne hall11; exact hno c hcU hcl
  push Not at hall11
  let U10 := U.filter fun c => ctx.w c ≤ 10
  have hU10ne : U10.Nonempty := by
    obtain ⟨c, hcU, hne11⟩ := hall11
    exact ⟨c, mem_filter.mpr ⟨hcU, by have := ctx.w_le11_of_active (hUsub hcU); omega⟩⟩
  obtain ⟨c0, hc0_10, hc0_min⟩ := Finset.exists_min_image U10 ctx.W hU10ne
  have hc0U : c0 ∈ U := (mem_filter.mp hc0_10).1
  have hw0_le10 : ctx.w c0 ≤ 10 := (mem_filter.mp hc0_10).2
  have hw0_ge6 : 6 ≤ ctx.w c0 := (mem_filter.mp (hU_H hc0U)).2
  have hW0_ge8 : 8 ≤ ctx.W c0 := hall8 c0 hc0U
  have hW0_le13 : ctx.W c0 ≤ 13 := ctx.W_le_13 c0
  have hA0_pos : 1 ≤ (ctx.A c0).card := card_pos.mpr (mem_filter.mp (hUsub hc0U)).2
  obtain ⟨hH_ge1, hH1_12, hH2_15, _⟩ := ctx.heavy_profile_5
  have hH_le3 := ctx.heavy_le3
  have hLH7 := ctx.light_add_heavy
  have hP7 := ctx.hP_le7
  have huLH : ctx.Light ∪ ctx.Heavy = univ := by
    ext c; simp only [Light, Heavy, mem_union, mem_filter, mem_univ, true_and, iff_true]; exact ctx.hw_split c
  have hdLH : Disjoint ctx.Light ctx.Heavy := disjoint_left.mpr fun c h1 h2 => by
    have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hsum_all : ∑ c : Fin 7, ctx.W c = ∑ c ∈ ctx.Light, ctx.W c + ∑ c ∈ ctx.Heavy, ctx.W c := by
    conv_lhs => rw [← huLH]; exact sum_union hdLH
  have hsum52 := ctx.sumW_le52_of_P4 hP4
  have hH_ge2 : 2 ≤ ctx.Heavy.card := by
    by_contra hlt
    have hH1 : ctx.Heavy.card = 1 := by omega
    have hHeq : ctx.Heavy = {c0} :=
      (eq_of_subset_of_card_le (singleton_subset_iff.mpr (hU_H hc0U)) (by rw [card_singleton]; omega)).symm
    have h12 := hH1_12 hH1; rw [hHeq, sum_singleton] at h12; omega
  have hLight_out : ∀ cL ∈ ctx.Light, cL ∉ U := fun cL hcL hU => by
    have := (mem_filter.mp hcL).2; have := (mem_filter.mp (hU_H hU)).2; omega
  let Low := ctx.Light.filter fun cL => ctx.W cL + 1 ≤ ctx.W c0
  have hdb : ∀ v ∈ ctx.A c0, Low.card ≤ ctx.Hbonus v c0 + ctx.saved U v := fun v hvA => by
    have hsub : Low ⊆ univ.filter fun c' : Fin 7 => c' ∉ U ∧ ctx.w c' ≤ 4 ∧
        (ctx.W c' + 2 ≤ ctx.W c0 ∨ (6 ≤ ctx.w c0 ∧ ctx.W c' + 1 ≤ ctx.W c0)) := fun cL hcL =>
      mem_filter.mpr ⟨mem_univ cL, hLight_out cL (mem_filter.mp hcL).1,
        (mem_filter.mp (mem_filter.mp hcL).1).2, Or.inr ⟨hw0_ge6, (mem_filter.mp hcL).2⟩⟩
    exact (card_le_card hsub).trans (ctx.double_bonus_of_light_out hc0U hvA)
  have hLow_add : Low.card + 7 ≤ ctx.W c0 := by
    by_contra hlt
    refine hno c0 hc0U (Or.inl fun b => ?_)
    by_cases hbr : (ctx.A c0).card ≤ b
    · exact (card_le_card (filter_subset _ _)).trans hbr
    · have h0 : ((ctx.A c0).filter fun v => ctx.score U c0 v ≤ b).card = 0 := by
        rw [card_eq_zero, eq_empty_iff_forall_notMem]
        intro v hv
        have hms := ctx.master_score hc0U (mem_filter.mp hv).1
        have hd := hdb v (mem_filter.mp hv).1
        have hle := (mem_filter.mp hv).2; dsimp only [W] at hlt; omega
      omega
  have htight_of_Low : Low.card + 7 = ctx.W c0 →
      ∀ v ∈ ctx.A c0, v ∉ ctx.F ∧ ctx.Hbonus v c0 + ctx.saved U v = Low.card := fun hLeq => by
    have hge : ∀ v ∈ ctx.A c0, (ctx.A c0).card - 1 ≤ ctx.score U c0 v := fun v hv => by
      have hms := ctx.master_score hc0U hv; have hd := hdb v hv; dsimp only [W] at hLeq; omega
    have hall_eq : ∀ v ∈ ctx.A c0, ctx.score U c0 v = (ctx.A c0).card - 1 := by
      by_contra hex; push Not at hex
      obtain ⟨v0, hv0A, hv0ne⟩ := hex
      have hv0ge : (ctx.A c0).card ≤ ctx.score U c0 v0 := by have := hge v0 hv0A; omega
      refine hno c0 hc0U (Or.inl fun b => ?_)
      by_cases hbr : (ctx.A c0).card ≤ b
      · exact (card_le_card (filter_subset _ _)).trans hbr
      · by_cases hbe : b = (ctx.A c0).card - 1
        · have hsub : (ctx.A c0).filter (fun v => ctx.score U c0 v ≤ b) ⊆ (ctx.A c0).erase v0 := fun v hv =>
            mem_erase.mpr ⟨fun h => by subst h; have := (mem_filter.mp hv).2; omega, (mem_filter.mp hv).1⟩
          have hc := card_le_card hsub; rw [card_erase_of_mem hv0A] at hc; omega
        · have h0 : ((ctx.A c0).filter fun v => ctx.score U c0 v ≤ b).card = 0 := by
            rw [card_eq_zero, eq_empty_iff_forall_notMem]
            intro v hv; have := hge v (mem_filter.mp hv).1; have := (mem_filter.mp hv).2; omega
          omega
    intro v hv
    have hms := ctx.master_score hc0U hv; have hd := hdb v hv; have heq := hall_eq v hv
    dsimp only [W] at hLeq
    have hnF : v ∉ ctx.F := fun hF => by rw [if_pos hF] at hms; omega
    rw [if_neg hnF] at hms; exact ⟨hnF, by omega⟩
  have hU_ge2_of_A1 : (ctx.A c0).card = 1 → ∃ c1 ∈ U, c1 ≠ c0 ∧ ctx.A c0 ⊆ ctx.A c1 := fun hA1 => by
    obtain ⟨v0, hv0eq⟩ := card_eq_one.mp hA1
    have hv0A : v0 ∈ ctx.A c0 := hv0eq ▸ mem_singleton_self v0
    have hp_pos : 1 ≤ ctx.pastA U c0 v0 := by
      by_contra h0
      have hloss0 : ctx.loss U c0 v0 = 0 := by dsimp only [loss]; omega
      have hav1 : 1 ≤ ctx.avail v0 c0 := (ctx.hAval c0 v0 hv0A).2
      have hsc1 : 1 ≤ ctx.score U c0 v0 := by dsimp only [score]; omega
      refine hno c0 hc0U (Or.inl fun b => ?_)
      by_cases hb1 : 1 ≤ b
      · exact (card_le_card (filter_subset _ _)).trans (by omega)
      · have h0' : ((ctx.A c0).filter fun v => ctx.score U c0 v ≤ b).card = 0 := by
          rw [card_eq_zero, eq_empty_iff_forall_notMem]
          intro v hv; have hv_eq : v = v0 := mem_singleton.mp (hv0eq ▸ (mem_filter.mp hv).1)
          subst hv_eq; have := (mem_filter.mp hv).2; omega
        omega
    obtain ⟨c1, hc1⟩ := card_pos.mp hp_pos
    obtain ⟨hc1U, hne10, hv0A1⟩ := mem_filter.mp hc1
    exact ⟨c1, hc1U, hne10, by rw [hv0eq]; exact singleton_subset_iff.mpr hv0A1⟩
  by_cases hRem : (ctx.Light \ Low).Nonempty
  · obtain ⟨cBig, hcBig⟩ := hRem
    have hcBig_L : cBig ∈ ctx.Light := (mem_sdiff.mp hcBig).1
    have hWBig_ge : ctx.W c0 ≤ ctx.W cBig := by
      by_contra hlt; exact (mem_sdiff.mp hcBig).2 (mem_filter.mpr ⟨hcBig_L, by omega⟩)
    have hLow_lb : ∀ cL ∈ Low, ctx.W c0 - 4 ≤ ctx.W cL := fun cL hcL => by
      by_cases hgap : ctx.W cL + 2 ≤ ctx.W cBig
      · have hsub : ctx.A cBig ⊆ ctx.S cL ∪ ctx.A cL := fun v hvA => by
          by_cases hvS : v ∈ ctx.S cL
          · exact mem_union_left _ hvS
          · by_cases hvA' : v ∈ ctx.A cL
            · exact mem_union_right _ hvA'
            · exfalso
              have hav := ctx.avail_light_ge2 (ctx.hAsub cBig hvA) (mem_filter.mp (mem_filter.mp hcL).1).2 hvS
              have hm := ctx.move1 hvA hvS hvA' (by omega); omega
        have hc := (card_le_card hsub).trans (card_union_le (ctx.S cL) (ctx.A cL))
        rw [← ctx.hw_def cL] at hc
        have hwB4 := (mem_filter.mp hcBig_L).2
        dsimp only [W] at hWBig_ge ⊢; omega
      · omega
    have hL_sum : ctx.Light.card * ctx.W c0 ≤ ∑ c ∈ ctx.Light, ctx.W c + 4 * Low.card := by
      have hsp : ∑ c ∈ ctx.Light, ctx.W c = ∑ c ∈ Low, ctx.W c + ∑ c ∈ ctx.Light \ Low, ctx.W c :=
        (sum_sdiff (filter_subset _ _)).symm.trans (add_comm _ _)
      have h1 : Low.card * (ctx.W c0 - 4) ≤ ∑ c ∈ Low, ctx.W c := by
        calc _ = ∑ _c ∈ Low, (ctx.W c0 - 4) := by simp
          _ ≤ _ := sum_le_sum hLow_lb
      have h2 : (ctx.Light \ Low).card * ctx.W c0 ≤ ∑ c ∈ ctx.Light \ Low, ctx.W c := by
        calc _ = ∑ _c ∈ ctx.Light \ Low, ctx.W c0 := by simp
          _ ≤ _ := sum_le_sum fun c hc => by
              by_contra hlt; exact (mem_sdiff.mp hc).2 (mem_filter.mpr ⟨(mem_sdiff.mp hc).1, by omega⟩)
      have hcs : Low.card + (ctx.Light \ Low).card = ctx.Light.card := by
        have hsubL : Low ⊆ ctx.Light := filter_subset _ _
        rw [card_sdiff_of_subset hsubL]; have := card_le_card hsubL; omega
      have hLlin : Low.card * (ctx.W c0 - 4) + 4 * Low.card = Low.card * ctx.W c0 := by
        have : Low.card * (ctx.W c0 - 4) + Low.card * 4 = Low.card * (ctx.W c0 - 4 + 4) := (mul_add _ _ _).symm
        rw [Nat.sub_add_cancel (by omega)] at this; linarith
      nlinarith only [hsp, h1, h2, hcs, hLlin]
    by_cases hH2 : ctx.Heavy.card = 2
    · have hL5 : ctx.Light.card = 5 := by omega
      rw [hL5] at hL_sum
      have hH15 := hH2_15 hH2
      have hWH_ge16 : 16 ≤ ∑ c ∈ ctx.Heavy, ctx.W c := by
        have h1 : ∑ c ∈ ctx.Heavy, ctx.W c = ∑ c ∈ ctx.Heavy, ctx.w c + ∑ c ∈ ctx.Heavy, (ctx.A c).card := by
          dsimp only [W]; exact sum_add_distrib
        have h2 : (ctx.A c0).card ≤ ∑ c ∈ ctx.Heavy, (ctx.A c).card :=
          single_le_sum (f := fun c => (ctx.A c).card) (fun _ _ => Nat.zero_le _) (hU_H hc0U)
        omega
      have hW0_8 : ctx.W c0 = 8 := by omega
      have hLow_1 : Low.card = 1 := by omega
      have hP4eq : ctx.P.card = 4 := by
        by_contra hne; have := ctx.sumW_P5 (by omega); omega
      have hRem4 : (ctx.Light \ Low).card = 4 := by rw [card_sdiff_of_subset (filter_subset _ _), hL5, hLow_1]
      have hAllP : ∀ cL ∈ ctx.Light \ Low, ctx.A cL = ctx.P := fun cL hcL => by
        have hW8 : 8 ≤ ctx.W cL := by
          by_contra hlt; exact (mem_sdiff.mp hcL).2 (mem_filter.mpr ⟨(mem_sdiff.mp hcL).1, by omega⟩)
        have hw4 := (mem_filter.mp (mem_sdiff.mp hcL).1).2
        exact eq_of_subset_of_card_le (ctx.hAsub cL) (by dsimp only [W] at hW8; omega)
      refine hno c0 hc0U (Or.inl fun b => ?_)
      by_cases hbr : (ctx.A c0).card ≤ b
      · exact (card_le_card (filter_subset _ _)).trans hbr
      · have h0 : ((ctx.A c0).filter fun v => ctx.score U c0 v ≤ b).card = 0 := by
          rw [card_eq_zero, eq_empty_iff_forall_notMem]
          intro v hv
          have hvA := (mem_filter.mp hv).1
          have hms := ctx.master_score hc0U hvA
          have hsav4 : 4 ≤ ctx.saved U v := by
            have hsub : ctx.Light \ Low ⊆ univ.filter fun c' : Fin 7 => c' ∉ U ∧ v ∈ ctx.A c' := fun cL hcL =>
              mem_filter.mpr ⟨mem_univ cL, hLight_out cL (mem_sdiff.mp hcL).1, (hAllP cL hcL).symm ▸ ctx.hAsub c0 hvA⟩
            exact hRem4 ▸ card_le_card hsub
          have hle := (mem_filter.mp hv).2; dsimp only [W] at hW0_8; omega
        omega
    · have hH3 : ctx.Heavy.card = 3 := by omega
      have hL4 : ctx.Light.card = 4 := by omega
      obtain ⟨hH_eq_aH, haH_ge1⟩ := ctx.heavy3_sum_w_eq hH3
      have hWH_ge : ∑ c ∈ ctx.Heavy, ctx.w c + (ctx.A c0).card ≤ ∑ c ∈ ctx.Heavy, ctx.W c := by
        have h1 : ∑ c ∈ ctx.Heavy, ctx.W c = ∑ c ∈ ctx.Heavy, ctx.w c + ∑ c ∈ ctx.Heavy, (ctx.A c).card := by
          dsimp only [W]; exact sum_add_distrib
        have h2 : (ctx.A c0).card ≤ ∑ c ∈ ctx.Heavy, (ctx.A c).card :=
          single_le_sum (f := fun c => (ctx.A c).card) (fun _ _ => Nat.zero_le _) (hU_H hc0U)
        omega
      by_cases hLow_lt : Low.card + 8 ≤ ctx.W c0
      · rw [hL4] at hL_sum
        have hA0_1 : (ctx.A c0).card = 1 := by omega
        obtain ⟨c1, hc1U, hne10, hsub1⟩ := hU_ge2_of_A1 hA0_1
        have hA1_pos : 1 ≤ (ctx.A c1).card := hA0_1 ▸ card_le_card hsub1
        have hWH_ge21 : ∑ c ∈ ctx.Heavy, ctx.w c + 2 ≤ ∑ c ∈ ctx.Heavy, ctx.W c := by
          have h1 : ∑ c ∈ ctx.Heavy, ctx.W c = ∑ c ∈ ctx.Heavy, ctx.w c + ∑ c ∈ ctx.Heavy, (ctx.A c).card := by
            dsimp only [W]; exact sum_add_distrib
          have hsub : ({c0, c1} : Finset (Fin 7)) ⊆ ctx.Heavy :=
            insert_subset (hU_H hc0U) (singleton_subset_iff.mpr (hU_H hc1U))
          have h2 : (ctx.A c0).card + (ctx.A c1).card ≤ ∑ c ∈ ctx.Heavy, (ctx.A c).card := by
            have := sum_le_sum_of_subset (f := fun c => (ctx.A c).card) hsub
            rw [sum_pair hne10.symm] at this; exact this
          omega
        omega
      · have hLow_eq : Low.card + 7 = ctx.W c0 := by omega
        have htight := htight_of_Low hLow_eq
        have hA0_subLow : ∀ cL ∈ Low, ∀ v ∈ ctx.A c0, v ∈ ctx.S cL ∨ v ∈ ctx.A cL := fun cL hcL v hvA => by
          by_contra hneither; push Not at hneither
          have hcL_m := (mem_filter.mp hcL).1
          have hav := ctx.avail_light_ge2 (ctx.hAsub c0 hvA) (mem_filter.mp hcL_m).2 hneither.1
          have hm := ctx.moveH hvA hneither.1 hneither.2 (by omega) hw0_ge6 (mem_filter.mp hcL_m).2
          have := (mem_filter.mp hcL).2; omega
        have hA0_disj_Big : ∀ cL ∈ ctx.Light \ Low, ∀ v ∈ ctx.A c0, v ∉ ctx.S cL ∧ v ∉ ctx.A cL := fun cL hcL v hvA => by
          have hcL_m := (mem_sdiff.mp hcL).1; have hcL_nLow := (mem_sdiff.mp hcL).2
          have hcL_nU := hLight_out cL hcL_m
          have hne_c0 : cL ≠ c0 := fun h => hcL_nU (h ▸ hc0U)
          have hLow_sub_all : Low ⊆ univ.filter fun x : Fin 7 =>
              (x ≠ c0 ∧ v ∈ ctx.S x ∧ (ctx.w x ≤ 4 ∨ ∃ A : ↑ctx.L3, ctx.c3 A = x ∧ v ∈ A.1 ∧ ctx.w c0 + A.1.card < ctx.w x)) ∨
              (x ∉ U ∧ v ∈ ctx.A x) := fun x hx => by
            have hxL := (mem_filter.mp hx).1
            have hxnU := hLight_out x hxL
            rcases hA0_subLow x hx v hvA with hS | hA
            · exact mem_filter.mpr ⟨mem_univ x, Or.inl ⟨fun h => hxnU (h ▸ hc0U), hS, Or.inl (mem_filter.mp hxL).2⟩⟩
            · exact mem_filter.mpr ⟨mem_univ x, Or.inr ⟨hxnU, hA⟩⟩
          have hcomb : ∀ (S1 S2 : Finset (Fin 7)),
              (∀ x ∈ S1, x ≠ c0 ∧ v ∈ ctx.S x ∧ ctx.w x ≤ 4) →
              (∀ x ∈ S2, x ∉ U ∧ v ∈ ctx.A x) →
              Disjoint S1 S2 → S1.card + S2.card ≤ ctx.Hbonus v c0 + ctx.saved U v := fun S1 S2 h1 h2 _ => by
            have hle1 : S1.card ≤ ctx.Hbonus v c0 :=
              (card_le_card fun x hx => mem_filter.mpr ⟨mem_univ x, (h1 x hx).1, (h1 x hx).2.1, Or.inl (h1 x hx).2.2⟩).trans
                (ctx.Hbonus_ge_light_and_heavy v c0)
            have hle2 : S2.card ≤ ctx.saved U v :=
              card_le_card fun x hx => mem_filter.mpr ⟨mem_univ x, (h2 x hx).1, (h2 x hx).2⟩
            omega
          let LowS := Low.filter fun x => v ∈ ctx.S x
          let LowA := Low.filter fun x => v ∈ ctx.A x
          have hdisjSA : Disjoint LowS LowA := disjoint_left.mpr fun x h1 h2 =>
            (ctx.hAval x v (mem_filter.mp h2).2).1 (mem_filter.mp h1).2
          have huSA : LowS ∪ LowA = Low := by
            ext x; simp only [LowS, LowA, mem_union, mem_filter]; constructor
            · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
            · intro hx; rcases hA0_subLow x hx v hvA with hS | hA; exact Or.inl ⟨hx, hS⟩; exact Or.inr ⟨hx, hA⟩
          have hcSA : LowS.card + LowA.card = Low.card := by rw [← card_union_of_disjoint hdisjSA, huSA]
          constructor
          · intro hvS
            have hne_LowS : cL ∉ LowS := fun h => hcL_nLow (mem_filter.mp h).1
            have hne_LowA : cL ∉ LowA := fun h => hcL_nLow (mem_filter.mp h).1
            have h1 := hcomb (insert cL LowS) LowA
              (fun x hx => by
                rcases mem_insert.mp hx with rfl | hx'
                · exact ⟨hne_c0, hvS, (mem_filter.mp hcL_m).2⟩
                · exact ⟨fun h => hLight_out x (mem_filter.mp (mem_filter.mp hx').1).1 (h ▸ hc0U),
                    (mem_filter.mp hx').2, (mem_filter.mp (mem_filter.mp (mem_filter.mp hx').1).1).2⟩)
              (fun x hx => ⟨hLight_out x (mem_filter.mp (mem_filter.mp hx).1).1, (mem_filter.mp hx).2⟩)
              (disjoint_insert_left.mpr ⟨hne_LowA, hdisjSA⟩)
            rw [card_insert_of_notMem hne_LowS] at h1
            have := (htight v hvA).2; omega
          · intro hvA'
            have hne_LowS : cL ∉ LowS := fun h => hcL_nLow (mem_filter.mp h).1
            have hne_LowA : cL ∉ LowA := fun h => hcL_nLow (mem_filter.mp h).1
            have h1 := hcomb LowS (insert cL LowA)
              (fun x hx => ⟨fun h => hLight_out x (mem_filter.mp (mem_filter.mp hx).1).1 (h ▸ hc0U),
                (mem_filter.mp hx).2, (mem_filter.mp (mem_filter.mp (mem_filter.mp hx).1).1).2⟩)
              (fun x hx => by
                rcases mem_insert.mp hx with rfl | hx'
                · exact ⟨hcL_nU, hvA'⟩
                · exact ⟨hLight_out x (mem_filter.mp (mem_filter.mp hx').1).1, (mem_filter.mp hx').2⟩)
              (disjoint_insert_right.mpr ⟨hne_LowS, hdisjSA⟩)
            rw [card_insert_of_notMem hne_LowA] at h1
            have := (htight v hvA).2; omega
        have hA0_disj_BigA : Disjoint (ctx.A c0) (ctx.A cBig) :=
          disjoint_left.mpr fun v hv0 hvB => (hA0_disj_Big cBig hcBig v hv0).2 hvB
        have hW0_le_P : ctx.W c0 + (ctx.A c0).card ≤ 4 + ctx.P.card := by
          have hsub : ctx.A c0 ∪ ctx.A cBig ⊆ ctx.P := union_subset (ctx.hAsub c0) (ctx.hAsub cBig)
          have hc := card_le_card hsub; rw [card_union_of_disjoint hA0_disj_BigA] at hc
          have hwB4 := (mem_filter.mp hcBig_L).2
          have hWB : ctx.W c0 ≤ ctx.w cBig + (ctx.A cBig).card := hWBig_ge
          omega
        have hP5 : 5 ≤ ctx.P.card := by omega
        have hLow_lb_strong : ∀ cL ∈ Low, ctx.W c0 - 4 + (ctx.A c0).card ≤ ctx.W cL := fun cL hcL => by
          by_cases hgap : ctx.W cL + 2 ≤ ctx.W cBig
          · have hsubB : ctx.A cBig ⊆ ctx.S cL ∪ ctx.A cL := fun v hvA => by
              by_cases hvS : v ∈ ctx.S cL
              · exact mem_union_left _ hvS
              · by_cases hvA' : v ∈ ctx.A cL
                · exact mem_union_right _ hvA'
                · exfalso
                  have hav := ctx.avail_light_ge2 (ctx.hAsub cBig hvA) (mem_filter.mp (mem_filter.mp hcL).1).2 hvS
                  have hm := ctx.move1 hvA hvS hvA' (by omega); omega
            have hsub0 : ctx.A c0 ⊆ ctx.S cL ∪ ctx.A cL := fun v hv => by
              rcases hA0_subLow cL hcL v hv with hS | hA
              · exact mem_union_left _ hS
              · exact mem_union_right _ hA
            have hc := (card_le_card (union_subset hsub0 hsubB)).trans (card_union_le (ctx.S cL) (ctx.A cL))
            rw [card_union_of_disjoint hA0_disj_BigA, ← ctx.hw_def cL] at hc
            have hwB4 := (mem_filter.mp hcBig_L).2
            dsimp only [W] at hWBig_ge ⊢; omega
          · -- W cL + 1 >= W cBig >= W c0, while W cL + 1 <= W c0 => W cL = W c0 - 1!
            have hW_eq : ctx.W cL + 1 = ctx.W c0 := by have := (mem_filter.mp hcL).2; omega
            omega
        have hL_sum_strong : 28 + Low.card * (ctx.A c0).card ≤ ∑ c ∈ ctx.Light, ctx.W c := by
          have hsp : ∑ c ∈ ctx.Light, ctx.W c = ∑ c ∈ Low, ctx.W c + ∑ c ∈ ctx.Light \ Low, ctx.W c :=
            (sum_sdiff (filter_subset _ _)).symm.trans (add_comm _ _)
          have h1 : Low.card * (ctx.W c0 - 4 + (ctx.A c0).card) ≤ ∑ c ∈ Low, ctx.W c := by
            calc _ = ∑ _c ∈ Low, (ctx.W c0 - 4 + (ctx.A c0).card) := by simp
              _ ≤ _ := sum_le_sum hLow_lb_strong
          have h2 : (ctx.Light \ Low).card * ctx.W c0 ≤ ∑ c ∈ ctx.Light \ Low, ctx.W c := by
            calc _ = ∑ _c ∈ ctx.Light \ Low, ctx.W c0 := by simp
              _ ≤ _ := sum_le_sum fun c hc => by
                  by_contra hlt; exact (mem_sdiff.mp hc).2 (mem_filter.mpr ⟨(mem_sdiff.mp hc).1, by omega⟩)
          have hcs : Low.card + (ctx.Light \ Low).card = 4 := by
            have hsubL : Low ⊆ ctx.Light := filter_subset _ _
            rw [card_sdiff_of_subset hsubL, hL4]; have := card_le_card hsubL; omega
          have hlin : Low.card * (ctx.W c0 - 4 + (ctx.A c0).card) + (ctx.Light \ Low).card * ctx.W c0 =
              28 + Low.card * (ctx.A c0).card := by
            have hsub : ctx.W c0 - 4 + 4 = ctx.W c0 := Nat.sub_add_cancel (by omega)
            nlinarith only [hLow_eq, hcs, hsub]
          omega
        by_cases hA0_ge2 : 2 ≤ (ctx.A c0).card
        · -- P >= 6 (since W c0 + |A c0| <= 4 + P => 10 <= 4 + P => P >= 6), so sumW <= 50!
          have hP6 : 6 ≤ ctx.P.card := by omega
          have hLow_ge1 : 1 ≤ Low.card := by omega
          have hmul : 2 ≤ Low.card * (ctx.A c0).card := by nlinarith only [hLow_ge1, hA0_ge2]
          by_cases hP6eq : ctx.P.card = 6
          · have := ctx.sumW_P6 hP6eq; omega
          · have := ctx.sumW_P7 (by omega); omega
        · -- |A c0| = 1! So some c1 in U \ {c0} contains v0 in A c0, and W c1 >= W c0!
          have hA0_1 : (ctx.A c0).card = 1 := by omega
          obtain ⟨c1, hc1U, hne10, hsub1⟩ := hU_ge2_of_A1 hA0_1
          have hc1H : c1 ∈ ctx.Heavy := hU_H hc1U
          have hw1_le8 := (ctx.heavy3_ab_eq2 hH3 c1 hc1H).2
          have hW1_ge : ctx.W c0 ≤ ctx.W c1 := hc0_min c1 (mem_filter.mpr ⟨hc1U, by omega⟩)
          have her2 : (ctx.Heavy.erase c0 |>.erase c1).card = 1 := by
            rw [card_erase_of_mem (mem_erase.mpr ⟨hne10, hc1H⟩), card_erase_of_mem (hU_H hc0U), hH3]
          obtain ⟨c2, hc2eq⟩ := card_eq_one.mp her2
          have hc2_m : c2 ∈ (ctx.Heavy.erase c0).erase c1 := hc2eq ▸ mem_singleton_self c2
          have hne21 : c2 ≠ c1 := (mem_erase.mp hc2_m).1
          have hne20 : c2 ≠ c0 := (mem_erase.mp (mem_of_mem_erase hc2_m)).1
          have hc2H : c2 ∈ ctx.Heavy := mem_of_mem_erase (mem_of_mem_erase hc2_m)
          have hw2_ge6 : 6 ≤ ctx.w c2 := (mem_filter.mp hc2H).2
          have hH_triple : ctx.Heavy = {c0, c1, c2} := by
            ext c; simp only [mem_insert, mem_singleton]; constructor
            · intro hc; by_cases h1 : c = c0; exact Or.inl h1
              by_cases h2 : c = c1; exact Or.inr (Or.inl h2)
              exact Or.inr (Or.inr (mem_singleton.mp (hc2eq ▸ mem_erase.mpr ⟨h2, mem_erase.mpr ⟨h1, hc⟩⟩)))
            · rintro (rfl | rfl | rfl); exact hU_H hc0U; exact hc1H; exact hc2H
          have hWH_sum : ∑ c ∈ ctx.Heavy, ctx.W c = ctx.W c0 + ctx.W c1 + ctx.W c2 := by
            rw [hH_triple, sum_insert (by simp [hne10.symm, hne20.symm]), sum_pair hne21.symm]; ring
          have hW2_ge6 : 6 ≤ ctx.W c2 := by dsimp only [W]; omega
          rw [hA0_1, mul_one] at hL_sum_strong
          have hP5eq : ctx.P.card = 5 := by
            by_contra hne
            by_cases h6 : ctx.P.card = 6
            · have := ctx.sumW_P6 h6; omega
            · have := ctx.sumW_P7 (by omega); omega
          have h51 := ctx.sumW_P5 (by omega)
          have hW0_8 : ctx.W c0 = 8 := by omega
          have hW1_8 : ctx.W c1 = 8 := by omega
          have hW2_6 : ctx.W c2 = 6 := by omega
          have hw2_6 : ctx.w c2 = 6 := by dsimp only [W] at hW2_6; omega
          have ha2_0 : ctx.a c2 = 0 := by have := ctx.hw_ab c2; omega
          have hA2_empty : ctx.A c2 = ∅ := by
            rw [← card_eq_zero]; dsimp only [W] at hW2_6; omega
          have hLow_1 : Low.card = 1 := by omega
          obtain ⟨cLow, hcLow_eq⟩ := card_eq_one.mp hLow_1
          have hcLow_m : cLow ∈ Low := hcLow_eq ▸ mem_singleton_self cLow
          have hcLow_L : cLow ∈ ctx.Light := (mem_filter.mp hcLow_m).1
          have hcLow_nU : cLow ∉ U := hLight_out cLow hcLow_L
          have hWLow_5 : ctx.W cLow = 5 := by
            have hge5 := hLow_lb_strong cLow hcLow_m
            have hRem3 : (ctx.Light \ Low).card = 3 := by rw [card_sdiff_of_subset (filter_subset _ _), hL4, hLow_1]
            have hsp : ∑ c ∈ ctx.Light, ctx.W c = ctx.W cLow + ∑ c ∈ ctx.Light \ Low, ctx.W c := by
              have h1 := add_sum_erase ctx.Light ctx.W hcLow_L
              have hEq : ctx.Light.erase cLow = ctx.Light \ Low := by
                rw [hcLow_eq]; ext x; simp [mem_erase, mem_sdiff, and_comm]
              rw [hEq] at h1; omega
            have hBig24 : 24 ≤ ∑ c ∈ ctx.Light \ Low, ctx.W c := by
              calc 24 = ∑ _c ∈ ctx.Light \ Low, 8 := by simp [hRem3]
                _ ≤ _ := sum_le_sum fun c hc => by
                    by_contra hlt; exact (mem_sdiff.mp hc).2 (mem_filter.mpr ⟨(mem_sdiff.mp hc).1, by omega⟩)
            omega
          obtain ⟨v0, hv0eq⟩ := card_eq_one.mp hA0_1
          have hv0A0 : v0 ∈ ctx.A c0 := hv0eq ▸ mem_singleton_self v0
          have hv0A1 : v0 ∈ ctx.A c1 := hsub1 hv0A0
          have hv0P : v0 ∈ ctx.P := ctx.hAsub c0 hv0A0
          have hv0nF : v0 ∉ ctx.F := (htight v0 hv0A0).1
          have hABig_4 : (ctx.A cBig).card = 4 := by
            have hc := card_le_card (union_subset (ctx.hAsub c0) (ctx.hAsub cBig))
            rw [card_union_of_disjoint hA0_disj_BigA] at hc
            have hwB4 := (mem_filter.mp hcBig_L).2
            have hWB : ctx.W c0 ≤ ctx.w cBig + (ctx.A cBig).card := hWBig_ge
            omega
          have hSLow_subP : ctx.S cLow ⊆ ctx.P := by
            have hsubB : ctx.A cBig ⊆ ctx.S cLow ∪ ctx.A cLow := fun v hvA => by
              by_cases hvS : v ∈ ctx.S cLow
              · exact mem_union_left _ hvS
              · by_cases hvA' : v ∈ ctx.A cLow
                · exact mem_union_right _ hvA'
                · exfalso
                  have hav := ctx.avail_light_ge2 (ctx.hAsub cBig hvA) (mem_filter.mp hcLow_L).2 hvS
                  have hm := ctx.move1 hvA hvS hvA' (by omega); omega
            have hsub0 : ctx.A c0 ⊆ ctx.S cLow ∪ ctx.A cLow := fun v hv => by
              rcases hA0_subLow cLow hcLow_m v hv with hS | hA
              · exact mem_union_left _ hS
              · exact mem_union_right _ hA
            have hP_eq : ctx.A c0 ∪ ctx.A cBig = ctx.P :=
              eq_of_subset_of_card_le (union_subset (ctx.hAsub c0) (ctx.hAsub cBig))
                (by rw [card_union_of_disjoint hA0_disj_BigA, hA0_1, hABig_4, hP5eq])
            have hSA_eq : ctx.S cLow ∪ ctx.A cLow = ctx.P := by
              have hP_sub : ctx.P ⊆ ctx.S cLow ∪ ctx.A cLow := hP_eq ▸ union_subset hsub0 hsubB
              have hcard_le : (ctx.S cLow ∪ ctx.A cLow).card ≤ 5 := by
                have := card_union_le (ctx.S cLow) (ctx.A cLow)
                rw [← ctx.hw_def cLow] at this; dsimp only [W] at hWLow_5; omega
              exact (eq_of_subset_of_card_le hP_sub (by rw [hP5eq]; exact hcard_le)).symm
            exact subset_union_left.trans (by rw [hSA_eq])
          have hwLow_3 : ctx.w cLow = 3 := by
            by_contra hne
            have hwLow_4 : ctx.w cLow = 4 := by have := ctx.hw_ge3 cLow; have := (mem_filter.mp hcLow_L).2; omega
            obtain ⟨B, hBeq⟩ := card_eq_one.mp (ctx.hlight_sing cLow (mem_filter.mp hcLow_L).2)
            have hSeq : ctx.S cLow = B.1 := by rw [ctx.hS_def cLow, hBeq, singleton_biUnion]
            have hB4 : B.1.card = 4 := by rw [ctx.hw_def cLow, hSeq] at hwLow_4; exact hwLow_4
            have hBP4 : (B.1 ∩ ctx.P).card = 4 := by
              have hEq : B.1 ∩ ctx.P = B.1 := inter_eq_left.mpr (hSeq ▸ hSLow_subP)
              rw [hEq, hB4]
            have hFneP : ctx.F.card ≠ ctx.P.card := by
              have hsub : ctx.F ⊆ ctx.P.erase v0 := fun x hx => mem_erase.mpr ⟨fun h => hv0nF (h ▸ hx), ctx.hFsub hx⟩
              have := card_le_card hsub; rw [card_erase_of_mem hv0P, hP5eq] at this; omega
            rcases ctx.hF_blk B.1 (mem_filter.mpr ⟨(mem_filter.mp B.2).1, hB4⟩) (by omega) with heq | hge
            · exact hFneP heq
            · have := card_le_card ctx.hFsub; omega
          have hv0_S_sub : (univ.filter fun c : Fin 7 => v0 ∈ ctx.S c) ⊆ {c2, cLow} := fun c hc => by
            have hvS := (mem_filter.mp hc).2
            rcases ctx.hw_split c with h4 | h6
            · by_cases hEq : c = cLow
              · exact mem_insert_of_mem (mem_singleton.mpr hEq)
              · exfalso
                have hc_diff : c ∈ ctx.Light \ Low := mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ c, h4⟩,
                  fun h => hEq (mem_singleton.mp (hcLow_eq ▸ h))⟩
                exact (hA0_disj_Big c hc_diff v0 hv0A0).1 hvS
            · have hcH : c ∈ ctx.Heavy := mem_filter.mpr ⟨mem_univ c, h6⟩
              rw [hH_triple, mem_insert, mem_insert, mem_singleton] at hcH
              rcases hcH with h | h | h
              · exact absurd (h ▸ hvS) (ctx.hAval c0 v0 hv0A0).1
              · exact absurd (h ▸ hvS) (ctx.hAval c1 v0 hv0A1).1
              · rw [h]; exact mem_insert_self c2 {cLow}
          have hv0_d4_0 : ctx.d4 v0 = 0 := by
            dsimp only [d4]; rw [card_eq_zero, eq_empty_iff_forall_notMem]
            intro b hb
            obtain ⟨hbL, hb4, hv0b⟩ := mem_filter.mp hb
            let B : ↑ctx.L3 := ⟨b, mem_filter.mpr ⟨hbL, by omega⟩⟩
            have hvS : v0 ∈ ctx.S (ctx.c3 B) := by
              rw [ctx.hS_def]; exact mem_biUnion.mpr ⟨B, mem_filter.mpr ⟨mem_attach _ _, rfl⟩, hv0b⟩
            have hmem := hv0_S_sub (mem_filter.mpr ⟨mem_univ _, hvS⟩)
            have ha_pos : 1 ≤ ctx.a (ctx.c3 B) := by
              rw [ctx.ha_def]; exact card_pos.mpr ⟨B, mem_filter.mpr ⟨mem_attach _ _, rfl, hb4⟩⟩
            have haLow_0 : ctx.a cLow = 0 := by have := ctx.hw_ab cLow; omega
            rcases mem_insert.mp hmem with h2 | hLow
            · rw [h2] at ha_pos; omega
            · rw [mem_singleton.mp hLow] at ha_pos; omega
          have hv0_A_sub : (univ.filter fun c : Fin 7 => v0 ∈ ctx.A c) ⊆ {c0, c1, cLow} := fun c hc => by
            have hvA := (mem_filter.mp hc).2
            rcases ctx.hw_split c with h4 | h6
            · by_cases hEq : c = cLow
              · exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton.mpr hEq))
              · exfalso
                have hc_diff : c ∈ ctx.Light \ Low := mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ c, h4⟩,
                  fun h => hEq (mem_singleton.mp (hcLow_eq ▸ h))⟩
                exact (hA0_disj_Big c hc_diff v0 hv0A0).2 hvA
            · have hcH : c ∈ ctx.Heavy := mem_filter.mpr ⟨mem_univ c, h6⟩
              rw [hH_triple, mem_insert, mem_insert, mem_singleton] at hcH
              rcases hcH with h | h | h
              · rw [h]; exact mem_insert_self c0 _
              · rw [h]; exact mem_insert_of_mem (mem_insert_self c1 _)
              · rw [h, hA2_empty] at hvA; exact absurd hvA (notMem_empty v0)
          have h12 := ctx.deg12 v0
          have hnd := ctx.hneed_def v0; rw [if_pos hv0P, if_neg hv0nF] at hnd
          change ctx.need v0 = ctx.d2 v0 - 5 at hnd
          rcases hA0_subLow cLow hcLow_m v0 hv0A0 with hvSLow | hvALow
          · -- v0 ∈ S cLow => v0 notin A cLow => need v0 <= 2 => d2 v0 <= 7 => d3 v0 >= 3, contradicting {c2, cLow}.card <= 2!
            have hAsub2 : (univ.filter fun c : Fin 7 => v0 ∈ ctx.A c) ⊆ {c0, c1} := fun c hc => by
              have hm := hv0_A_sub hc
              rcases mem_insert.mp hm with h | hm1
              · rw [h]; exact mem_insert_self c0 {c1}
              · rcases mem_insert.mp hm1 with h | hm2
                · rw [h]; exact mem_insert_of_mem (mem_singleton_self c1)
                · rw [mem_singleton.mp hm2] at hc; exact absurd hvSLow (ctx.hAval cLow v0 (mem_filter.mp hc).2).1
            have hnd2 : ctx.need v0 ≤ 2 := by
              rw [← ctx.hAdeg v0 hv0P]; exact (card_le_card hAsub2).trans (card_le_two)
            have hdL2 : ctx.d4 v0 + ctx.d3 v0 ≤ 2 := by
              rw [← ctx.card_S_mem_eq_dL3 v0]; exact (card_le_card hv0_S_sub).trans card_le_two
            omega
          · -- v0 ∈ A cLow => v0 notin S cLow => {c : v0 ∈ S c} ⊆ {c2} => d3 v0 <= 1 => d2 v0 >= 10 => need v0 >= 5, contradicting need v0 <= 3!
            have hSsub1 : (univ.filter fun c : Fin 7 => v0 ∈ ctx.S c) ⊆ {c2} := fun c hc => by
              rcases mem_insert.mp (hv0_S_sub hc) with h | hLow
              · rw [h]; exact mem_singleton_self c2
              · rw [mem_singleton.mp hLow] at hc; exact absurd (mem_filter.mp hc).2 (ctx.hAval cLow v0 hvALow).1
            have hdL1 : ctx.d4 v0 + ctx.d3 v0 ≤ 1 := by
              rw [← ctx.card_S_mem_eq_dL3 v0]; exact (card_le_card hSsub1).trans (by simp)
            have hnd3 : ctx.need v0 ≤ 3 := by
              rw [← ctx.hAdeg v0 hv0P]; exact (card_le_card hv0_A_sub).trans (by
                exact (card_insert_le _ _).trans (Nat.add_le_add_right card_le_two 1))
            omega
  · rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at hRem
    have hLow_eq : Low = ctx.Light := Subset.antisymm (filter_subset _ _) hRem
    have hLow_card : Low.card = ctx.Light.card := congrArg Finset.card hLow_eq
    have hA0_deg : ∀ v ∈ ctx.A c0, ctx.Light.card + 2 * ctx.d4 v + ctx.d3 v + (if v ∈ ctx.F then 1 else 0) ≤ 6 := fun v hvA => by
      have hd := hdb v hvA; rw [hLow_card] at hd
      have hHb := ctx.Hbonus_le_dL3 v c0
      have hps := ctx.pastA_add_saved hc0U hvA
      have hnd := ctx.hneed_def v; rw [if_pos (ctx.hAsub c0 hvA)] at hnd
      change ctx.need v = if v ∈ ctx.F then ctx.d2 v - 6 else ctx.d2 v - 5 at hnd
      have h12 := ctx.deg12 v; split_ifs at hnd ⊢ <;> omega
    by_cases hH2 : ctx.Heavy.card = 2
    · -- Light.card = 5 => W c0 >= 12, w c0 <= 10 => |A c0| >= 2, EVERY v in A c0 has d4 v = 0!
      have hL5 : ctx.Light.card = 5 := by omega
      have hW0_12 : 12 ≤ ctx.W c0 := by omega
      have hA0_ge2 : 2 ≤ (ctx.A c0).card := by dsimp only [W] at hW0_12; omega
      have hsubW0 : ctx.A c0 ⊆ ctx.P.filter fun v => ctx.d4 v = 0 := fun v hvA => by
        have := hA0_deg v hvA; exact mem_filter.mpr ⟨ctx.hAsub c0 hvA, by omega⟩
      have hW0_le2 : (ctx.P.filter fun v => ctx.d4 v = 0).card ≤ 2 := by have := ctx.two_W0P_add_P_le9; omega
      have hA0_2 : (ctx.A c0).card = 2 := by have := card_le_card hsubW0; omega
      have hw0_10 : ctx.w c0 = 10 := by dsimp only [W] at hW0_12; omega
      have hW0_eq12 : ctx.W c0 = 12 := by dsimp only [W]; omega
      have htight := htight_of_Low (by omega)
      obtain ⟨v0, hv0A⟩ := card_pos.mp (by omega : 0 < (ctx.A c0).card)
      have hv0_deg := hA0_deg v0 hv0A; rw [if_neg (htight v0 hv0A).1] at hv0_deg
      have hv0_d2 : 10 ≤ ctx.d2 v0 := by have := ctx.deg12 v0; omega
      have hs_d4_0 : ctx.d4 ctx.s = 0 := by
        have h1 := ctx.hsmax v0 (ctx.hAsub c0 hv0A); change ctx.d2 v0 ≤ ctx.d2 ctx.s at h1
        have h12 := ctx.deg12 ctx.s; omega
      have hs_notA0 : ctx.s ∉ ctx.A c0 := fun h => (htight ctx.s h).1 ctx.hsF
      have hsub3 : insert ctx.s (ctx.A c0) ⊆ ctx.P.filter fun v => ctx.d4 v = 0 :=
        insert_subset (mem_filter.mpr ⟨ctx.hFsub ctx.hsF, hs_d4_0⟩) hsubW0
      have hc3 := card_le_card hsub3; rw [card_insert_of_notMem hs_notA0, hA0_2] at hc3; omega
    · -- Heavy.card = 3 (Light.card = 4, every c in Heavy has w c <= 8) => W c0 >= 11, |A c0| >= 3!
      have hH3 : ctx.Heavy.card = 3 := by omega
      have hL4 : ctx.Light.card = 4 := by omega
      have hw0_le8 := (ctx.heavy3_ab_eq2 hH3 c0 (hU_H hc0U)).2
      have hW0_ge11 : 11 ≤ ctx.W c0 := by omega
      have hA0_ge3 : 3 ≤ (ctx.A c0).card := by dsimp only [W] at hW0_ge11; omega
      have hA0_nd_ge3 : ∀ v ∈ ctx.A c0, 3 ≤ ctx.need v ∧ (ctx.d4 v = 1 → ctx.need v = 4 ∧ v ∉ ctx.F) := fun v hvA => by
        have hdeg := hA0_deg v hvA
        have h12 := ctx.deg12 v
        have hnd := ctx.hneed_def v; rw [if_pos (ctx.hAsub c0 hvA)] at hnd
        change ctx.need v = if v ∈ ctx.F then ctx.d2 v - 6 else ctx.d2 v - 5 at hnd
        refine ⟨by split_ifs at hdeg hnd <;> omega, fun hd4 => ⟨by split_ifs at hdeg hnd <;> omega, fun hF => by rw [if_pos hF] at hdeg; omega⟩⟩
      by_cases hW0_11 : ctx.W c0 = 11
      · have htight := htight_of_Low (by omega)
        have hA0_disjF : Disjoint (ctx.A c0) ctx.F := disjoint_left.mpr fun v hvA hvF => (htight v hvA).1 hvF
        have hF2 : 2 ≤ ctx.F.card := ctx.hF_ge2 hP4
        have hP_ge : (ctx.A c0).card + ctx.F.card ≤ ctx.P.card := by
          rw [← card_union_of_disjoint hA0_disjF]; exact card_le_card (union_subset (ctx.hAsub c0) ctx.hFsub)
        have hP5 : 5 ≤ ctx.P.card := by omega
        have hW0_2 := ctx.two_W0P_add_P_le9
        have hA0_split : (ctx.A c0 |>.filter fun v => ctx.d4 v = 0).card +
            (ctx.A c0 |>.filter fun v => ctx.d4 v = 1).card = (ctx.A c0).card := by
          have hu : (ctx.A c0 |>.filter fun v => ctx.d4 v = 0) ∪ (ctx.A c0 |>.filter fun v => ctx.d4 v = 1) = ctx.A c0 := by
            ext v; simp only [mem_union, mem_filter]; constructor
            · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
            · intro hv; have := ctx.P_q_le3 (ctx.hAsub c0 hv); by_cases h0 : ctx.d4 v = 0; exact Or.inl ⟨hv, h0⟩; exact Or.inr ⟨hv, by omega⟩
          have hd : Disjoint (ctx.A c0 |>.filter fun v => ctx.d4 v = 0) (ctx.A c0 |>.filter fun v => ctx.d4 v = 1) :=
            disjoint_left.mpr fun v h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
          rw [← card_union_of_disjoint hd, hu]
        have hA0_W0_le : (ctx.A c0 |>.filter fun v => ctx.d4 v = 0).card ≤ (ctx.P.filter fun v => ctx.d4 v = 0).card :=
          card_le_card fun v hv => mem_filter.mpr ⟨ctx.hAsub c0 (mem_filter.mp hv).1, (mem_filter.mp hv).2⟩
        have hA0_W1_pos : 1 ≤ (ctx.A c0 |>.filter fun v => ctx.d4 v = 1).card := by omega
        obtain ⟨v1, hv1⟩ := card_pos.mp hA0_W1_pos
        obtain ⟨hv1A, hv1_d4⟩ := mem_filter.mp hv1
        have hv1_nd4 := (hA0_nd_ge3 v1 hv1A).2 hv1_d4
        have hv1_d2 : ctx.d2 v1 = 9 := by
          have hnd := ctx.hneed_def v1; rw [if_pos (ctx.hAsub c0 hv1A), if_neg hv1_nd4.2] at hnd
          change ctx.need v1 = ctx.d2 v1 - 5 at hnd; omega
        have hns_ge3 : 3 ≤ ctx.need ctx.s := by
          have hle := ctx.hsmax v1 (ctx.hAsub c0 hv1A); change ctx.d2 v1 ≤ ctx.d2 ctx.s at hle
          have hnd := ctx.hneed_def ctx.s; rw [if_pos (ctx.hFsub ctx.hsF), if_pos ctx.hsF] at hnd
          change ctx.need ctx.s = ctx.d2 ctx.s - 6 at hnd; omega
        have hW0_8 : 2 * (ctx.P.filter fun v => ctx.d4 v = 0).card + ctx.P.card ≤ 8 := by
          have ha0_2 : ctx.a c0 = 2 := by
            by_cases hA3 : (ctx.A c0).card = 3
            · have hw8 : ctx.w c0 = 8 := by dsimp only [W] at hW0_11; omega
              have := ctx.heavy3_w_eq6_add_a hH3 c0 (hU_H hc0U); omega
            · exfalso
              have hA4 : 4 ≤ (ctx.A c0).card := by omega
              have hP6 : 6 ≤ ctx.P.card := by omega
              have hW1_3 : 3 ≤ (ctx.A c0 |>.filter fun v => ctx.d4 v = 1).card := by omega
              have hsumA : 15 ≤ ∑ v ∈ ctx.A c0, ctx.need v := by
                have hu : (ctx.A c0 |>.filter fun v => ctx.d4 v = 1) ∪ (ctx.A c0 |>.filter fun v => ctx.d4 v = 0) = ctx.A c0 := by
                  ext v; simp only [mem_union, mem_filter]; constructor
                  · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
                  · intro hv; have := ctx.P_q_le3 (ctx.hAsub c0 hv); by_cases h0 : ctx.d4 v = 0; exact Or.inr ⟨hv, h0⟩; exact Or.inl ⟨hv, by omega⟩
                have hd : Disjoint (ctx.A c0 |>.filter fun v => ctx.d4 v = 1) (ctx.A c0 |>.filter fun v => ctx.d4 v = 0) :=
                  disjoint_left.mpr fun v h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
                have hsp : ∑ v ∈ ctx.A c0, ctx.need v =
                    ∑ v ∈ ctx.A c0 |>.filter (fun v => ctx.d4 v = 1), ctx.need v +
                    ∑ v ∈ ctx.A c0 |>.filter (fun v => ctx.d4 v = 0), ctx.need v := by conv_lhs => rw [← hu]; exact sum_union hd
                have h1 : 4 * (ctx.A c0 |>.filter fun v => ctx.d4 v = 1).card ≤ ∑ v ∈ ctx.A c0 |>.filter (fun v => ctx.d4 v = 1), ctx.need v := by
                  calc _ = ∑ _v ∈ ctx.A c0 |>.filter (fun v => ctx.d4 v = 1), 4 := by simp [mul_comm]
                    _ ≤ _ := sum_le_sum fun v hv => ((hA0_nd_ge3 v (mem_filter.mp hv).1).2 (mem_filter.mp hv).2).1.ge
                have h0 : 3 * (ctx.A c0 |>.filter fun v => ctx.d4 v = 0).card ≤ ∑ v ∈ ctx.A c0 |>.filter (fun v => ctx.d4 v = 0), ctx.need v := by
                  calc _ = ∑ _v ∈ ctx.A c0 |>.filter (fun v => ctx.d4 v = 0), 3 := by simp [mul_comm]
                    _ ≤ _ := sum_le_sum fun v hv => (hA0_nd_ge3 v (mem_filter.mp hv).1).1
                omega
              have hsumP : 18 ≤ ∑ v ∈ ctx.P, ctx.need v := by
                have h1 := sum_le_sum_of_subset (f := ctx.need) (union_subset (ctx.hAsub c0) ctx.hFsub)
                rw [sum_union hA0_disjF] at h1
                have h2 := single_le_sum (f := ctx.need) (fun _ _ => Nat.zero_le _) ctx.hsF
                omega
              have hsw := ctx.sumW_eq_need; have := ctx.sumW_P5 hP5; omega
          have hP_split : (ctx.P.filter fun v => ctx.d4 v = 0).card + (ctx.P.filter fun v => ctx.d4 v = 1).card = ctx.P.card := by
            have hu : (ctx.P.filter fun v => ctx.d4 v = 0) ∪ (ctx.P.filter fun v => ctx.d4 v = 1) = ctx.P := by
              ext v; simp only [mem_union, mem_filter]; constructor
              · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
              · intro hv; have := ctx.P_q_le3 hv; by_cases h0 : ctx.d4 v = 0; exact Or.inl ⟨hv, h0⟩; exact Or.inr ⟨hv, by omega⟩
            have hd : Disjoint (ctx.P.filter fun v => ctx.d4 v = 0) (ctx.P.filter fun v => ctx.d4 v = 1) :=
              disjoint_left.mpr fun v h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
            rw [← card_union_of_disjoint hd, hu]
          have hW0_le : (ctx.P.filter fun v => ctx.d4 v = 0).card ≤ (univ.filter fun v : Fin 13 => ctx.d4 v = 0).card :=
            card_le_card fun v hv => mem_filter.mpr ⟨mem_univ v, (mem_filter.mp hv).2⟩
          have hW1_le : (ctx.P.filter fun v => ctx.d4 v = 1).card ≤ (univ.filter fun v : Fin 13 => ctx.d4 v = 1).card :=
            card_le_card fun v hv => mem_filter.mpr ⟨mem_univ v, (mem_filter.mp hv).2⟩
          have ha2_1 : 1 ≤ (univ.filter fun c : Fin 7 => ctx.a c = 2).card :=
            card_pos.mpr ⟨c0, mem_filter.mpr ⟨mem_univ c0, ha0_2⟩⟩
          have h9 := ctx.W0W1_a2_le9; omega
        have hv1_in_LightS : ∃ cL1 ∈ ctx.Light, v1 ∈ ctx.S cL1 := by
          have h1 : 1 ≤ (univ.filter fun c' : Fin 7 => c' ∈ ctx.Light ∧ v1 ∈ ctx.S c').card := by
            by_contra h0
            have hnotSL : ∀ cL ∈ ctx.Light, v1 ∉ ctx.S cL := fun cL hcL hvS =>
              h0 (card_pos.mpr ⟨cL, mem_filter.mpr ⟨mem_univ cL, hcL, hvS⟩⟩)
            have hallA : ∀ cL ∈ ctx.Light, v1 ∈ ctx.A cL := fun cL hcL => by
              by_contra hnA
              have hav := ctx.avail_light_ge2 (ctx.hAsub c0 hv1A) (mem_filter.mp hcL).2 (hnotSL cL hcL)
              have hm := ctx.moveH hv1A (hnotSL cL hcL) hnA (by omega) hw0_ge6 (mem_filter.mp hcL).2
              have hmemL : cL ∈ Low := hLow_eq.symm ▸ hcL
              have := (mem_filter.mp hmemL).2; omega
            have hsav4 : 4 ≤ ctx.saved U v1 := by
              rw [← hL4]
              exact card_le_card fun cL hcL => mem_filter.mpr ⟨mem_univ cL, hLight_out cL hcL, hallA cL hcL⟩
            have hps := ctx.pastA_add_saved hc0U hv1A; omega
          obtain ⟨cL1, hcL1⟩ := card_pos.mp h1
          exact ⟨cL1, (mem_filter.mp hcL1).2.1, (mem_filter.mp hcL1).2.2⟩
        obtain ⟨cL1, hcL1_L, hv1_ScL1⟩ := hv1_in_LightS
        have hv1_dL1 : ctx.d4 v1 + ctx.d3 v1 = 1 := by have := ctx.deg12 v1; omega
        have hv1_S_sing : (univ.filter fun c : Fin 7 => v1 ∈ ctx.S c) = {cL1} :=
          (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ cL1, hv1_ScL1⟩))
            (by rw [card_singleton, ctx.card_S_mem_eq_dL3 v1]; omega)).symm
        have hv1_notSH : ∀ cH ∈ ctx.Heavy, v1 ∉ ctx.S cH := fun cH hcH hvS => by
          have hEq : cH = cL1 := mem_singleton.mp (hv1_S_sing ▸ mem_filter.mpr ⟨mem_univ cH, hvS⟩)
          exact disjoint_left.mp hdLH hcL1_L (hEq ▸ hcH)
        have hv1_in_otherL : ∀ cL ∈ ctx.Light.erase cL1, v1 ∈ ctx.A cL := fun cL hcL => by
          have hcL_m := mem_of_mem_erase hcL; have hne := (mem_erase.mp hcL).1
          have hv_notS : v1 ∉ ctx.S cL := fun hvS => hne (mem_singleton.mp (hv1_S_sing ▸ mem_filter.mpr ⟨mem_univ cL, hvS⟩))
          by_contra hnA
          have hav := ctx.avail_light_ge2 (ctx.hAsub c0 hv1A) (mem_filter.mp hcL_m).2 hv_notS
          have hm := ctx.moveH hv1A hv_notS hnA (by omega) hw0_ge6 (mem_filter.mp hcL_m).2
          have hmemL : cL ∈ Low := hLow_eq.symm ▸ hcL_m
          have := (mem_filter.mp hmemL).2; omega
        have hv1_A_eq : (univ.filter fun c : Fin 7 => v1 ∈ ctx.A c) = insert c0 (ctx.Light.erase cL1) := by
          have hsub : insert c0 (ctx.Light.erase cL1) ⊆ univ.filter fun c : Fin 7 => v1 ∈ ctx.A c :=
            insert_subset (mem_filter.mpr ⟨mem_univ c0, hv1A⟩)
              (fun cL hcL => mem_filter.mpr ⟨mem_univ cL, hv1_in_otherL cL hcL⟩)
          have hc0_nL : c0 ∉ ctx.Light.erase cL1 := fun h => disjoint_left.mp hdLH (mem_of_mem_erase h) (hU_H hc0U)
          exact (eq_of_subset_of_card_le hsub (by
            rw [card_insert_of_notMem hc0_nL, card_erase_of_mem hcL1_L, hL4, ctx.hAdeg v1 (ctx.hAsub c0 hv1A), hv1_nd4.1])).symm
        have hv1_notAH : ∀ cH ∈ ctx.Heavy.erase c0, v1 ∉ ctx.A cH := fun cH hcH hvA => by
          have hm : cH ∈ insert c0 (ctx.Light.erase cL1) := hv1_A_eq ▸ mem_filter.mpr ⟨mem_univ cH, hvA⟩
          rcases mem_insert.mp hm with h0 | hL
          · exact (mem_erase.mp hcH).1 h0
          · exact disjoint_left.mp hdLH (mem_of_mem_erase hL) (mem_of_mem_erase hcH)
        have hWH_ge10 : ∀ cH ∈ ctx.Heavy.erase c0, 10 ≤ ctx.W cH := fun cH hcH => by
          have hcH_m := mem_of_mem_erase hcH
          have hwH_le8 := (ctx.heavy3_ab_eq2 hH3 cH hcH_m).2
          have hav : 1 ≤ ctx.avail v1 cH := by have := ctx.avail_ge_H (hv1_notSH cH hcH_m); omega
          have hm := ctx.move1 hv1A (hv1_notSH cH hcH_m) (hv1_notAH cH hcH) hav
          omega
        have hsumH_31 : 31 ≤ ∑ c ∈ ctx.Heavy, ctx.W c := by
          have hsp := add_sum_erase ctx.Heavy ctx.W (hU_H hc0U)
          have h20 : 20 ≤ ∑ c ∈ ctx.Heavy.erase c0, ctx.W c := by
            calc 20 = ∑ _c ∈ ctx.Heavy.erase c0, 10 := by rw [sum_const, smul_eq_mul, card_erase_of_mem (hU_H hc0U), hH3]
              _ ≤ _ := sum_le_sum hWH_ge10
          omega
        have haL1_1 : ctx.a cL1 = 1 := by
          obtain ⟨b, hb⟩ := card_pos.mp (by omega : 0 < ctx.d4 v1)
          obtain ⟨hbL, hb4, hv1b⟩ := mem_filter.mp hb
          let B : ↑ctx.L3 := ⟨b, mem_filter.mpr ⟨hbL, by omega⟩⟩
          have hvS : v1 ∈ ctx.S (ctx.c3 B) := by
            rw [ctx.hS_def]; exact mem_biUnion.mpr ⟨B, mem_filter.mpr ⟨mem_attach _ _, rfl⟩, hv1b⟩
          have hEq : ctx.c3 B = cL1 := mem_singleton.mp (hv1_S_sing ▸ mem_filter.mpr ⟨mem_univ _, hvS⟩)
          have hpos : 1 ≤ ctx.a cL1 := by
            rw [ctx.ha_def cL1]; exact card_pos.mpr ⟨B, mem_filter.mpr ⟨mem_attach _ _, hEq, hb4⟩⟩
          have hsing := ctx.hlight_sing cL1 (mem_filter.mp hcL1_L).2; have := ctx.hcnt_ab cL1; omega
        have hsumL_w13 : 13 ≤ ∑ c ∈ ctx.Light, ctx.w c := by
          have hsp := add_sum_erase ctx.Light ctx.w hcL1_L
          have hwL1 : ctx.w cL1 = 4 := by have := ctx.hw_ab cL1; have := (mem_filter.mp hcL1_L).2; omega
          have her : 9 ≤ ∑ c ∈ ctx.Light.erase cL1, ctx.w c := by
            calc 9 = ∑ _c ∈ ctx.Light.erase cL1, 3 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hcL1_L, hL4]
              _ ≤ _ := sum_le_sum fun c _ => ctx.hw_ge3 c
          omega
        have hLA_ge : ∀ v ∈ ctx.A c0, (if ctx.d4 v = 1 then 3 else 2) ≤ (ctx.Light.filter fun cL => v ∈ ctx.A cL).card := fun v hvA => by
          have hcovL : ctx.Light ⊆ (ctx.Light.filter fun cL => v ∈ ctx.S cL) ∪ (ctx.Light.filter fun cL => v ∈ ctx.A cL) := fun cL hcL => by
            by_cases hvS : v ∈ ctx.S cL
            · exact mem_union_left _ (mem_filter.mpr ⟨hcL, hvS⟩)
            · by_cases hvA' : v ∈ ctx.A cL
              · exact mem_union_right _ (mem_filter.mpr ⟨hcL, hvA'⟩)
              · exfalso
                have hav := ctx.avail_light_ge2 (ctx.hAsub c0 hvA) (mem_filter.mp hcL).2 hvS
                have hm := ctx.moveH hvA hvS hvA' (by omega) hw0_ge6 (mem_filter.mp hcL).2
                have hmemL : cL ∈ Low := hLow_eq.symm ▸ hcL
                have := (mem_filter.mp hmemL).2; omega
          have hcu := (card_le_card hcovL).trans (card_union_le _ _)
          have hS_le : (ctx.Light.filter fun cL => v ∈ ctx.S cL).card ≤ ctx.d4 v + ctx.d3 v := by
            rw [← ctx.card_S_mem_eq_dL3 v]
            exact card_le_card fun cL hcL => mem_filter.mpr ⟨mem_univ cL, (mem_filter.mp hcL).2⟩
          have hdeg := hA0_deg v hvA
          split_ifs with hd41 <;> omega
        have hsumL_A8 : 8 ≤ ∑ c ∈ ctx.Light, (ctx.A c).card := by
          have hA0_W1_2 : 2 ≤ (ctx.A c0 |>.filter fun v => ctx.d4 v = 1).card := by omega
          have hsum_if : 8 ≤ ∑ v ∈ ctx.A c0, (if ctx.d4 v = 1 then 3 else 2) := by
            have hu : (ctx.A c0 |>.filter fun v => ctx.d4 v = 1) ∪ (ctx.A c0 |>.filter fun v => ctx.d4 v = 0) = ctx.A c0 := by
              ext v; simp only [mem_union, mem_filter]; constructor
              · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
              · intro hv; have := ctx.P_q_le3 (ctx.hAsub c0 hv); by_cases h0 : ctx.d4 v = 0; exact Or.inr ⟨hv, h0⟩; exact Or.inl ⟨hv, by omega⟩
            have hd : Disjoint (ctx.A c0 |>.filter fun v => ctx.d4 v = 1) (ctx.A c0 |>.filter fun v => ctx.d4 v = 0) :=
              disjoint_left.mpr fun v h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
            conv_rhs => rw [← hu]
            rw [sum_union hd]
            have h1 : ∑ v ∈ ctx.A c0 |>.filter (fun v => ctx.d4 v = 1), (if ctx.d4 v = 1 then 3 else 2) =
                3 * (ctx.A c0 |>.filter fun v => ctx.d4 v = 1).card := by
              calc _ = ∑ _v ∈ ctx.A c0 |>.filter (fun v => ctx.d4 v = 1), 3 := sum_congr rfl fun v hv => if_pos (mem_filter.mp hv).2
                _ = _ := by simp [mul_comm]
            have h0 : ∑ v ∈ ctx.A c0 |>.filter (fun v => ctx.d4 v = 0), (if ctx.d4 v = 1 then 3 else 2) =
                2 * (ctx.A c0 |>.filter fun v => ctx.d4 v = 0).card := by
              calc _ = ∑ _v ∈ ctx.A c0 |>.filter (fun v => ctx.d4 v = 0), 2 := sum_congr rfl fun v hv => if_neg (by have := (mem_filter.mp hv).2; omega)
                _ = _ := by simp [mul_comm]
            omega
          calc 8 ≤ ∑ v ∈ ctx.A c0, (if ctx.d4 v = 1 then 3 else 2) := hsum_if
            _ ≤ ∑ v ∈ ctx.A c0, (ctx.Light.filter fun cL => v ∈ ctx.A cL).card := sum_le_sum hLA_ge
            _ = ∑ v ∈ ctx.A c0, ∑ cL ∈ ctx.Light, (if v ∈ ctx.A cL then 1 else 0) :=
                sum_congr rfl fun v _ => by rw [sum_boole, Nat.cast_id]
            _ = ∑ cL ∈ ctx.Light, ∑ v ∈ ctx.A c0, (if v ∈ ctx.A cL then 1 else 0) := sum_comm
            _ ≤ ∑ cL ∈ ctx.Light, (ctx.A cL).card := sum_le_sum fun cL _ => by
                rw [sum_boole, Nat.cast_id]; exact card_le_card fun v hv => (mem_filter.mp hv).2
        have hsumL_21 : 21 ≤ ∑ c ∈ ctx.Light, ctx.W c := by
          have hsp : ∑ c ∈ ctx.Light, ctx.W c = ∑ c ∈ ctx.Light, ctx.w c + ∑ c ∈ ctx.Light, (ctx.A c).card := by
            dsimp only [W]; exact sum_add_distrib
          omega
        have h51 := ctx.sumW_P5 hP5; omega
      · -- W c0 >= 12 => |A c0| >= 4!
        have hW0_12 : 12 ≤ ctx.W c0 := by omega
        have hA0_4 : 4 ≤ (ctx.A c0).card := by dsimp only [W] at hW0_12; omega
        have hW0_2 := ctx.two_W0P_add_P_le9
        have hA0_split : (ctx.A c0 |>.filter fun v => ctx.d4 v = 0).card +
            (ctx.A c0 |>.filter fun v => ctx.d4 v = 1).card = (ctx.A c0).card := by
          have hu : (ctx.A c0 |>.filter fun v => ctx.d4 v = 0) ∪ (ctx.A c0 |>.filter fun v => ctx.d4 v = 1) = ctx.A c0 := by
            ext v; simp only [mem_union, mem_filter]; constructor
            · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
            · intro hv; have := ctx.P_q_le3 (ctx.hAsub c0 hv); by_cases h0 : ctx.d4 v = 0; exact Or.inl ⟨hv, h0⟩; exact Or.inr ⟨hv, by omega⟩
          have hd : Disjoint (ctx.A c0 |>.filter fun v => ctx.d4 v = 0) (ctx.A c0 |>.filter fun v => ctx.d4 v = 1) :=
            disjoint_left.mpr fun v h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
          rw [← card_union_of_disjoint hd, hu]
        have hA0_W0_le : (ctx.A c0 |>.filter fun v => ctx.d4 v = 0).card ≤ (ctx.P.filter fun v => ctx.d4 v = 0).card :=
          card_le_card fun v hv => mem_filter.mpr ⟨ctx.hAsub c0 (mem_filter.mp hv).1, (mem_filter.mp hv).2⟩
        have hA0_W1_ge2 : 2 ≤ (ctx.A c0 |>.filter fun v => ctx.d4 v = 1).card := by omega
        obtain ⟨v1, hv1⟩ := card_pos.mp (by omega : 0 < (ctx.A c0 |>.filter fun v => ctx.d4 v = 1).card)
        obtain ⟨hv1A, hv1_d4⟩ := mem_filter.mp hv1
        have hv1_nd4 := (hA0_nd_ge3 v1 hv1A).2 hv1_d4
        have hv1_d2 : ctx.d2 v1 = 9 := by
          have hnd := ctx.hneed_def v1; rw [if_pos (ctx.hAsub c0 hv1A), if_neg hv1_nd4.2] at hnd
          change ctx.need v1 = ctx.d2 v1 - 5 at hnd; omega
        have hv1_dL1 : ctx.d4 v1 + ctx.d3 v1 = 1 := by have := ctx.deg12 v1; omega
        have hvW1_char : ∀ v ∈ ctx.A c0 |>.filter fun v => ctx.d4 v = 1,
            ∃ cL1 ∈ ctx.Light, v ∈ ctx.S cL1 ∧ ctx.a cL1 = 1 ∧
              (∀ cH ∈ ctx.Heavy, v ∉ ctx.S cH) ∧ (∀ cH ∈ ctx.Heavy.erase c0, v ∉ ctx.A cH) ∧
              3 ≤ (ctx.Light.filter fun cL => v ∈ ctx.A cL).card := fun v hv => by
          obtain ⟨hvA, hvd4⟩ := mem_filter.mp hv
          have hvnd := (hA0_nd_ge3 v hvA).2 hvd4
          have hvd2 : ctx.d2 v = 9 := by
            have hnd := ctx.hneed_def v; rw [if_pos (ctx.hAsub c0 hvA), if_neg hvnd.2] at hnd
            change ctx.need v = ctx.d2 v - 5 at hnd; omega
          have hvdL1 : ctx.d4 v + ctx.d3 v = 1 := by have := ctx.deg12 v; omega
          have h1 : 1 ≤ (univ.filter fun c' : Fin 7 => c' ∈ ctx.Light ∧ v ∈ ctx.S c').card := by
            by_contra h0
            have hnotSL : ∀ cL ∈ ctx.Light, v ∉ ctx.S cL := fun cL hcL hvS =>
              h0 (card_pos.mpr ⟨cL, mem_filter.mpr ⟨mem_univ cL, hcL, hvS⟩⟩)
            have hallA : ∀ cL ∈ ctx.Light, v ∈ ctx.A cL := fun cL hcL => by
              by_contra hnA
              have hav := ctx.avail_light_ge2 (ctx.hAsub c0 hvA) (mem_filter.mp hcL).2 (hnotSL cL hcL)
              have hm := ctx.moveH hvA (hnotSL cL hcL) hnA (by omega) hw0_ge6 (mem_filter.mp hcL).2
              have hmemL : cL ∈ Low := hLow_eq.symm ▸ hcL
              have := (mem_filter.mp hmemL).2; omega
            have hsav4 : 4 ≤ ctx.saved U v := by
              rw [← hL4]
              exact card_le_card fun cL hcL => mem_filter.mpr ⟨mem_univ cL, hLight_out cL hcL, hallA cL hcL⟩
            have hps := ctx.pastA_add_saved hc0U hvA; omega
          obtain ⟨cL1, hcL1⟩ := card_pos.mp h1
          have hcL1_L := (mem_filter.mp hcL1).2.1; have hv_ScL1 := (mem_filter.mp hcL1).2.2
          have hv_S_sing : (univ.filter fun c : Fin 7 => v ∈ ctx.S c) = {cL1} :=
            (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ cL1, hv_ScL1⟩))
              (by rw [card_singleton, ctx.card_S_mem_eq_dL3 v]; omega)).symm
          have hv_notSH : ∀ cH ∈ ctx.Heavy, v ∉ ctx.S cH := fun cH hcH hvS =>
            disjoint_left.mp hdLH hcL1_L ((mem_singleton.mp (hv_S_sing ▸ mem_filter.mpr ⟨mem_univ cH, hvS⟩)) ▸ hcH)
          have hv_in_otherL : ∀ cL ∈ ctx.Light.erase cL1, v ∈ ctx.A cL := fun cL hcL => by
            have hcL_m := mem_of_mem_erase hcL; have hne := (mem_erase.mp hcL).1
            have hv_notS : v ∉ ctx.S cL := fun hvS => hne (mem_singleton.mp (hv_S_sing ▸ mem_filter.mpr ⟨mem_univ cL, hvS⟩))
            by_contra hnA
            have hav := ctx.avail_light_ge2 (ctx.hAsub c0 hvA) (mem_filter.mp hcL_m).2 hv_notS
            have hm := ctx.moveH hvA hv_notS hnA (by omega) hw0_ge6 (mem_filter.mp hcL_m).2
            have hmemL : cL ∈ Low := hLow_eq.symm ▸ hcL_m
            have := (mem_filter.mp hmemL).2; omega
          have hv_A_eq : (univ.filter fun c : Fin 7 => v ∈ ctx.A c) = insert c0 (ctx.Light.erase cL1) := by
            have hsub : insert c0 (ctx.Light.erase cL1) ⊆ univ.filter fun c : Fin 7 => v ∈ ctx.A c :=
              insert_subset (mem_filter.mpr ⟨mem_univ c0, hvA⟩)
                (fun cL hcL => mem_filter.mpr ⟨mem_univ cL, hv_in_otherL cL hcL⟩)
            have hc0_nL : c0 ∉ ctx.Light.erase cL1 := fun h => disjoint_left.mp hdLH (mem_of_mem_erase h) (hU_H hc0U)
            exact (eq_of_subset_of_card_le hsub (by
              rw [card_insert_of_notMem hc0_nL, card_erase_of_mem hcL1_L, hL4, ctx.hAdeg v (ctx.hAsub c0 hvA), hvnd.1])).symm
          have hv_notAH : ∀ cH ∈ ctx.Heavy.erase c0, v ∉ ctx.A cH := fun cH hcH hvA' => by
            have hm : cH ∈ insert c0 (ctx.Light.erase cL1) := hv_A_eq ▸ mem_filter.mpr ⟨mem_univ cH, hvA'⟩
            rcases mem_insert.mp hm with h0 | hL
            · exact (mem_erase.mp hcH).1 h0
            · exact disjoint_left.mp hdLH (mem_of_mem_erase hL) (mem_of_mem_erase hcH)
          have haL1_1 : ctx.a cL1 = 1 := by
            obtain ⟨b, hb⟩ := card_pos.mp (by omega : 0 < ctx.d4 v)
            obtain ⟨hbL, hb4, hvb⟩ := mem_filter.mp hb
            let B : ↑ctx.L3 := ⟨b, mem_filter.mpr ⟨hbL, by omega⟩⟩
            have hvS : v ∈ ctx.S (ctx.c3 B) := by
              rw [ctx.hS_def]; exact mem_biUnion.mpr ⟨B, mem_filter.mpr ⟨mem_attach _ _, rfl⟩, hvb⟩
            have hEq : ctx.c3 B = cL1 := mem_singleton.mp (hv_S_sing ▸ mem_filter.mpr ⟨mem_univ _, hvS⟩)
            have hpos : 1 ≤ ctx.a cL1 := by
              rw [ctx.ha_def cL1]; exact card_pos.mpr ⟨B, mem_filter.mpr ⟨mem_attach _ _, hEq, hb4⟩⟩
            have hsing := ctx.hlight_sing cL1 (mem_filter.mp hcL1_L).2; have := ctx.hcnt_ab cL1; omega
          have hL3 : 3 ≤ (ctx.Light.filter fun cL => v ∈ ctx.A cL).card := by
            have hsub : ctx.Light.erase cL1 ⊆ ctx.Light.filter fun cL => v ∈ ctx.A cL := fun cL hcL =>
              mem_filter.mpr ⟨mem_of_mem_erase hcL, hv_in_otherL cL hcL⟩
            have := card_le_card hsub; rw [card_erase_of_mem hcL1_L, hL4] at this; exact this
          exact ⟨cL1, hcL1_L, hv_ScL1, haL1_1, hv_notSH, hv_notAH, hL3⟩
        obtain ⟨cL1, hcL1_L, _, haL1_1, hv1_notSH, hv1_notAH, _⟩ := hvW1_char v1 hv1
        have hWH_ge11 : ∀ cH ∈ ctx.Heavy.erase c0, 11 ≤ ctx.W cH := fun cH hcH => by
          have hcH_m := mem_of_mem_erase hcH
          have hwH_le8 := (ctx.heavy3_ab_eq2 hH3 cH hcH_m).2
          have hav : 1 ≤ ctx.avail v1 cH := by have := ctx.avail_ge_H (hv1_notSH cH hcH_m); omega
          have hm := ctx.move1 hv1A (hv1_notSH cH hcH_m) (hv1_notAH cH hcH) hav
          omega
        have hsumH_34 : 34 ≤ ∑ c ∈ ctx.Heavy, ctx.W c := by
          have hsp := add_sum_erase ctx.Heavy ctx.W (hU_H hc0U)
          have h22 : 22 ≤ ∑ c ∈ ctx.Heavy.erase c0, ctx.W c := by
            calc 22 = ∑ _c ∈ ctx.Heavy.erase c0, 11 := by rw [sum_const, smul_eq_mul, card_erase_of_mem (hU_H hc0U), hH3]
              _ ≤ _ := sum_le_sum hWH_ge11
          omega
        have hsumL_w13 : 13 ≤ ∑ c ∈ ctx.Light, ctx.w c := by
          have hsp := add_sum_erase ctx.Light ctx.w hcL1_L
          have hwL1 : ctx.w cL1 = 4 := by have := ctx.hw_ab cL1; have := (mem_filter.mp hcL1_L).2; omega
          have her : 9 ≤ ∑ c ∈ ctx.Light.erase cL1, ctx.w c := by
            calc 9 = ∑ _c ∈ ctx.Light.erase cL1, 3 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hcL1_L, hL4]
              _ ≤ _ := sum_le_sum fun c _ => ctx.hw_ge3 c
          omega
        have hsumL_A6 : 6 ≤ ∑ c ∈ ctx.Light, (ctx.A c).card := by
          calc 6 ≤ 3 * (ctx.A c0 |>.filter fun v => ctx.d4 v = 1).card := by omega
            _ = ∑ _v ∈ ctx.A c0 |>.filter (fun v => ctx.d4 v = 1), 3 := by simp [mul_comm]
            _ ≤ ∑ v ∈ ctx.A c0 |>.filter (fun v => ctx.d4 v = 1), (ctx.Light.filter fun cL => v ∈ ctx.A cL).card :=
                sum_le_sum fun v hv => by obtain ⟨_, _, _, _, _, _, hL3⟩ := hvW1_char v hv; exact hL3
            _ = ∑ v ∈ ctx.A c0 |>.filter (fun v => ctx.d4 v = 1), ∑ cL ∈ ctx.Light, (if v ∈ ctx.A cL then 1 else 0) :=
                sum_congr rfl fun v _ => by rw [sum_boole, Nat.cast_id]
            _ = ∑ cL ∈ ctx.Light, ∑ v ∈ ctx.A c0 |>.filter (fun v => ctx.d4 v = 1), (if v ∈ ctx.A cL then 1 else 0) := sum_comm
            _ ≤ ∑ cL ∈ ctx.Light, (ctx.A cL).card := sum_le_sum fun cL _ => by
                rw [sum_boole, Nat.cast_id]; exact card_le_card fun v hv => (mem_filter.mp hv).2
        have hsumL_19 : 19 ≤ ∑ c ∈ ctx.Light, ctx.W c := by
          have hsp : ∑ c ∈ ctx.Light, ctx.W c = ∑ c ∈ ctx.Light, ctx.w c + ∑ c ∈ ctx.Light, (ctx.A c).card := by
            dsimp only [W]; exact sum_add_distrib
          omega
        omega

set_option maxHeartbeats 1200000 in
lemma peel_WL_ge9 (ctx : CtxH2) {U : Finset (Fin 7)}
    (hP4 : 4 ≤ ctx.P.card) (hno : ∀ c ∈ U, ¬ ctx.CanLast U c)
    (hULne : (U ∩ ctx.Light).Nonempty)
    (hUL9 : ∀ c ∈ U ∩ ctx.Light, 9 ≤ ctx.W c) : False := by
  obtain ⟨c0, hc0UL, hc0_min⟩ := Finset.exists_min_image (U ∩ ctx.Light) ctx.W hULne
  have hc0U : c0 ∈ U := (mem_inter.mp hc0UL).1
  have hc0L : c0 ∈ ctx.Light := (mem_inter.mp hc0UL).2
  have hw0_4 : ctx.w c0 ≤ 4 := (mem_filter.mp hc0L).2
  have hW0_9 : 9 ≤ ctx.W c0 := hUL9 c0 hc0UL
  have hA0_ge5 : 5 ≤ (ctx.A c0).card := by dsimp only [W] at hW0_9; omega
  have hP5 : 5 ≤ ctx.P.card := hA0_ge5.trans (card_le_card (ctx.hAsub c0))
  have hP7 := ctx.hP_le7
  have hsum51 := ctx.sumW_P5 hP5
  have hF2 : 2 ≤ ctx.F.card := ctx.hF_ge2 hP4
  obtain ⟨hH_ge1, hH1_12, hH2_15, _⟩ := ctx.heavy_profile_5
  have hH_le3 := ctx.heavy_le3
  have hLH7 := ctx.light_add_heavy
  have huLH : ctx.Light ∪ ctx.Heavy = univ := by
    ext c; simp only [Light, Heavy, mem_union, mem_filter, mem_univ, true_and, iff_true]; exact ctx.hw_split c
  have hdLH : Disjoint ctx.Light ctx.Heavy := disjoint_left.mpr fun c h1 h2 => by
    have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hsum_all : ∑ c : Fin 7, ctx.W c = ∑ c ∈ ctx.Light, ctx.W c + ∑ c ∈ ctx.Heavy, ctx.W c := by
    conv_lhs => rw [← huLH]; exact sum_union hdLH
  let Low := ctx.Light.filter fun cL => cL ∉ U ∧ ctx.W cL + 2 ≤ ctx.W c0
  have hdb : ∀ v ∈ ctx.A c0, Low.card ≤ ctx.Hbonus v c0 + ctx.saved U v := fun v hvA => by
    have hsub : Low ⊆ univ.filter fun c' : Fin 7 => c' ∉ U ∧ ctx.w c' ≤ 4 ∧
        (ctx.W c' + 2 ≤ ctx.W c0 ∨ (6 ≤ ctx.w c0 ∧ ctx.W c' + 1 ≤ ctx.W c0)) := fun cL hcL =>
      mem_filter.mpr ⟨mem_univ cL, (mem_filter.mp hcL).2.1,
        (mem_filter.mp (mem_filter.mp hcL).1).2, Or.inl (mem_filter.mp hcL).2.2⟩
    exact (card_le_card hsub).trans (ctx.double_bonus_of_light_out hc0U hvA)
  have hLow_le : Low.card + 8 ≤ ctx.W c0 := by
    by_contra hlt
    by_cases hgt : ctx.W c0 ≤ Low.card + 6
    · refine hno c0 hc0U (Or.inl fun b => ?_)
      by_cases hbr : (ctx.A c0).card ≤ b
      · exact (card_le_card (filter_subset _ _)).trans hbr
      · have h0 : ((ctx.A c0).filter fun v => ctx.score U c0 v ≤ b).card = 0 := by
          rw [card_eq_zero, eq_empty_iff_forall_notMem]
          intro v hv; have := ctx.master_score hc0U (mem_filter.mp hv).1
          have := hdb v (mem_filter.mp hv).1; have := (mem_filter.mp hv).2; dsimp only [W] at hgt; omega
        omega
    · have hEq : Low.card + 7 = ctx.W c0 := by omega
      have hge : ∀ v ∈ ctx.A c0, (ctx.A c0).card - 1 ≤ ctx.score U c0 v := fun v hv => by
        have := ctx.master_score hc0U hv; have := hdb v hv; dsimp only [W] at hEq; omega
      have hA0_disjF : Disjoint (ctx.A c0) ctx.F := disjoint_left.mpr fun v hvA hvF => by
        have hvge : (ctx.A c0).card ≤ ctx.score U c0 v := by
          have hms := ctx.master_score hc0U hvA; rw [if_pos hvF] at hms
          have := hdb v hvA; dsimp only [W] at hEq; omega
        refine hno c0 hc0U (Or.inl fun b => ?_)
        by_cases hbr : (ctx.A c0).card ≤ b
        · exact (card_le_card (filter_subset _ _)).trans hbr
        · by_cases hbe : b = (ctx.A c0).card - 1
          · have hsub : (ctx.A c0).filter (fun x => ctx.score U c0 x ≤ b) ⊆ (ctx.A c0).erase v := fun x hx =>
              mem_erase.mpr ⟨fun h => by subst h; have := (mem_filter.mp hx).2; omega, (mem_filter.mp hx).1⟩
            have hc := card_le_card hsub; rw [card_erase_of_mem hvA] at hc; omega
          · have h0 : ((ctx.A c0).filter fun x => ctx.score U c0 x ≤ b).card = 0 := by
              rw [card_eq_zero, eq_empty_iff_forall_notMem]
              intro x hx; have := hge x (mem_filter.mp hx).1; have := (mem_filter.mp hx).2; omega
            omega
      have hPge : (ctx.A c0).card + ctx.F.card ≤ ctx.P.card := by
        rw [← card_union_of_disjoint hA0_disjF]; exact card_le_card (union_subset (ctx.hAsub c0) ctx.hFsub)
      by_cases hP7eq : ctx.P.card = 7
      · have := ctx.F_ge3_of_P7 hP7eq; omega
      · omega
  have hLow_lb : ∀ cL ∈ Low, ctx.W c0 - 4 ≤ ctx.W cL := fun cL hcL => by
    have hcL_L := (mem_filter.mp hcL).1
    have hsub : ctx.A c0 ⊆ ctx.S cL ∪ ctx.A cL := fun v hvA => by
      by_cases hvS : v ∈ ctx.S cL
      · exact mem_union_left _ hvS
      · by_cases hvA' : v ∈ ctx.A cL
        · exact mem_union_right _ hvA'
        · exfalso
          have hav := ctx.avail_light_ge2 (ctx.hAsub c0 hvA) (mem_filter.mp hcL_L).2 hvS
          have hm := ctx.move1 hvA hvS hvA' (by omega); have := (mem_filter.mp hcL).2.2; omega
    have hc := (card_le_card hsub).trans (card_union_le (ctx.S cL) (ctx.A cL))
    rw [← ctx.hw_def cL] at hc; dsimp only [W] at hW0_9 ⊢; omega
  have hsumL_lb : ctx.Light.card * (ctx.W c0 - 1) + (U ∩ ctx.Light).card ≤ ∑ c ∈ ctx.Light, ctx.W c + 3 * Low.card := by
    have hsp : ∑ c ∈ ctx.Light, ctx.W c = ∑ c ∈ Low, ctx.W c + ∑ c ∈ ctx.Light \ Low, ctx.W c :=
      (sum_sdiff (filter_subset _ _)).symm.trans (add_comm _ _)
    have h1 : Low.card * (ctx.W c0 - 4) ≤ ∑ c ∈ Low, ctx.W c := by
      calc _ = ∑ _c ∈ Low, (ctx.W c0 - 4) := by simp
        _ ≤ _ := sum_le_sum hLow_lb
    have hUL_sub : U ∩ ctx.Light ⊆ ctx.Light \ Low := fun c hc =>
      mem_sdiff.mpr ⟨(mem_inter.mp hc).2, fun h => (mem_filter.mp h).2.1 (mem_inter.mp hc).1⟩
    have h2 : (ctx.Light \ Low).card * (ctx.W c0 - 1) + (U ∩ ctx.Light).card ≤ ∑ c ∈ ctx.Light \ Low, ctx.W c := by
      have hsp2 : ∑ c ∈ ctx.Light \ Low, ctx.W c =
          ∑ c ∈ U ∩ ctx.Light, ctx.W c + ∑ c ∈ (ctx.Light \ Low) \ (U ∩ ctx.Light), ctx.W c :=
        (sum_sdiff hUL_sub).symm.trans (add_comm _ _)
      have ha : (U ∩ ctx.Light).card * ctx.W c0 ≤ ∑ c ∈ U ∩ ctx.Light, ctx.W c := by
        calc _ = ∑ _c ∈ U ∩ ctx.Light, ctx.W c0 := by simp
          _ ≤ _ := sum_le_sum fun c hc => hc0_min c hc
      have hb : ((ctx.Light \ Low) \ (U ∩ ctx.Light)).card * (ctx.W c0 - 1) ≤
          ∑ c ∈ (ctx.Light \ Low) \ (U ∩ ctx.Light), ctx.W c := by
        calc _ = ∑ _c ∈ (ctx.Light \ Low) \ (U ∩ ctx.Light), (ctx.W c0 - 1) := by simp
          _ ≤ _ := sum_le_sum fun c hc => by
              have hcDiff := (mem_sdiff.mp hc).1
              have hcL := (mem_sdiff.mp hcDiff).1; have hcNLow := (mem_sdiff.mp hcDiff).2
              by_cases hcU : c ∈ U
              · exact absurd (mem_inter.mpr ⟨hcU, hcL⟩) (mem_sdiff.mp hc).2
              · by_contra hlt; exact hcNLow (mem_filter.mpr ⟨hcL, hcU, by omega⟩)
      have hcs2 : (U ∩ ctx.Light).card + ((ctx.Light \ Low) \ (U ∩ ctx.Light)).card = (ctx.Light \ Low).card := by
        rw [card_sdiff_of_subset hUL_sub]; have := card_le_card hUL_sub; omega
      have hsub1 : ctx.W c0 - 1 + 1 = ctx.W c0 := Nat.sub_add_cancel (by omega)
      nlinarith only [hsp2, ha, hb, hcs2, hsub1]
    have hcs1 : Low.card + (ctx.Light \ Low).card = ctx.Light.card := by
      have hsubL : Low ⊆ ctx.Light := filter_subset _ _
      rw [card_sdiff_of_subset hsubL]; have := card_le_card hsubL; omega
    have hsub3 : ctx.W c0 - 4 + 3 = ctx.W c0 - 1 := by omega
    nlinarith only [hsp, h1, h2, hcs1, hsub3]
  have hUL_pos : 1 ≤ (U ∩ ctx.Light).card := card_pos.mpr ⟨c0, hc0UL⟩
  have hWH_ge_w : ∑ c ∈ ctx.Heavy, ctx.w c ≤ ∑ c ∈ ctx.Heavy, ctx.W c :=
    sum_le_sum fun c _ => by dsimp only [W]; omega
  have hH3 : ctx.Heavy.card = 3 := by
    by_contra hne
    by_cases hH1 : ctx.Heavy.card = 1
    · have hL6 : ctx.Light.card = 6 := by omega
      have := hH1_12 hH1; rw [hL6] at hsumL_lb; omega
    · have hH2 : ctx.Heavy.card = 2 := by omega
      have hL5 : ctx.Light.card = 5 := by omega
      have := hH2_15 hH2; rw [hL5] at hsumL_lb; omega
  have hL4 : ctx.Light.card = 4 := by omega
  rw [hL4] at hsumL_lb
  obtain ⟨hH_eq_aH, haH_ge1⟩ := ctx.heavy3_sum_w_eq hH3
  have hWH_sp : ∑ c ∈ ctx.Heavy, ctx.W c = ∑ c ∈ ctx.Heavy, ctx.w c + ∑ c ∈ ctx.Heavy, (ctx.A c).card := by
    dsimp only [W]; exact sum_add_distrib
  have hP_le6 : ctx.P.card ≤ 6 := by
    by_contra hgt; have := ctx.sumW_P7 (by omega); omega
  have hW0_le10 : ctx.W c0 ≤ 10 := by
    have : (ctx.A c0).card ≤ ctx.P.card := card_le_card (ctx.hAsub c0)
    dsimp only [W] at hW0_9 ⊢; omega
  by_cases hW0_10 : ctx.W c0 = 10
  · have hA0_6 : (ctx.A c0).card = 6 := by
      have : (ctx.A c0).card ≤ ctx.P.card := card_le_card (ctx.hAsub c0)
      dsimp only [W] at hW0_10; omega
    have hP6eq : ctx.P.card = 6 := by have := card_le_card (ctx.hAsub c0); omega
    have h50 := ctx.sumW_P6 hP6eq
    have haH1 : ∑ c ∈ ctx.Heavy, ctx.a c = 1 := by omega
    have hHA0 : ∑ c ∈ ctx.Heavy, (ctx.A c).card = 0 := by omega
    have hH_empty : ∀ cH ∈ ctx.Heavy, ctx.A cH = ∅ := fun cH hcH => by
      rw [← card_eq_zero]
      have := single_le_sum (f := fun c => (ctx.A c).card) (fun _ _ => Nat.zero_le _) hcH; omega
    have hA0_eqP : ctx.A c0 = ctx.P := eq_of_subset_of_card_le (ctx.hAsub c0) (by omega)
    have hsum_need15 : ∑ v ∈ ctx.P, ctx.need v = 15 := by have := ctx.sumW_eq_need; omega
    have hex3 : ∃ v ∈ ctx.P, 3 ≤ ctx.need v := by
      by_contra hall; push Not at hall
      have hle : ∑ v ∈ ctx.P, ctx.need v ≤ 2 * ctx.P.card := by
        calc _ ≤ ∑ _v ∈ ctx.P, 2 := sum_le_sum fun v hv => by have := hall v hv; omega
          _ = 2 * ctx.P.card := by simp [mul_comm]
      omega
    obtain ⟨v, hvP, hnv3⟩ := hex3
    have hd2_8 : 8 ≤ ctx.d2 v := by
      have hnd := ctx.hneed_def v; rw [if_pos hvP] at hnd
      change ctx.need v = if v ∈ ctx.F then ctx.d2 v - 6 else ctx.d2 v - 5 at hnd
      split_ifs at hnd <;> omega
    exact ctx.no_d2_ge8_empty_H3_a1 hH3 haH1 (hA0_eqP.symm ▸ hvP) hW0_9 hd2_8 hH_empty
  · have hW0_9eq : ctx.W c0 = 9 := by omega
    have hLow_eq1 : Low.card = 1 := by omega
    obtain ⟨cLow, hcLow_eq⟩ := card_eq_one.mp hLow_eq1
    have hcLow_m : cLow ∈ Low := hcLow_eq ▸ mem_singleton_self cLow
    have hcLow_L : cLow ∈ ctx.Light := (mem_filter.mp hcLow_m).1
    have hcLow_nU : cLow ∉ U := (mem_filter.mp hcLow_m).2.1
    by_cases hLout_ne : ((ctx.Light \ Low) \ (U ∩ ctx.Light)).Nonempty
    · obtain ⟨cOut, hcOut⟩ := hLout_ne
      have hcOut_L : cOut ∈ ctx.Light := (mem_sdiff.mp (mem_sdiff.mp hcOut).1).1
      have hcOut_nLow : cOut ∉ Low := (mem_sdiff.mp (mem_sdiff.mp hcOut).1).2
      have hcOut_nU : cOut ∉ U := fun hU => (mem_sdiff.mp hcOut).2 (mem_inter.mpr ⟨hU, hcOut_L⟩)
      have hne_OutLow : cOut ≠ cLow := fun h => hcOut_nLow (h ▸ hcLow_m)
      have hWOut_8 : 8 ≤ ctx.W cOut := by
        by_contra hlt; exact hcOut_nLow (mem_filter.mpr ⟨hcOut_L, hcOut_nU, by omega⟩)
      have hAOut_4 : 4 ≤ (ctx.A cOut).card := by have := (mem_filter.mp hcOut_L).2; dsimp only [W] at hWOut_8; omega
      have hsc_all : ∀ v ∈ ctx.A c0, (ctx.A c0).card - 2 ≤ ctx.score U c0 v := fun v hv => by
        have := ctx.master_score hc0U hv; have := hdb v hv; dsimp only [W] at hW0_9eq; omega
      have hdb_out : ∀ v ∈ ctx.A c0, v ∈ ctx.A cOut → 2 ≤ ctx.Hbonus v c0 + ctx.saved U v := fun v hvA hvOut => by
        have hvLow : v ∈ ctx.S cLow ∨ v ∈ ctx.A cLow := by
          by_contra hneither; push Not at hneither
          have hav := ctx.avail_light_ge2 (ctx.hAsub c0 hvA) (mem_filter.mp hcLow_L).2 hneither.1
          have hm := ctx.move1 hvA hneither.1 hneither.2 (by omega); have := (mem_filter.mp hcLow_m).2.2; omega
        rcases hvLow with hvS | hvAL
        · have hne_Low0 : cLow ≠ c0 := fun h => hcLow_nU (h ▸ hc0U)
          have h1 : 1 ≤ (univ.filter fun x : Fin 7 => x ≠ c0 ∧ v ∈ ctx.S x ∧
              (ctx.w x ≤ 4 ∨ ∃ A : ↑ctx.L3, ctx.c3 A = x ∧ v ∈ A.1 ∧ ctx.w c0 + A.1.card < ctx.w x)).card :=
            card_pos.mpr ⟨cLow, mem_filter.mpr ⟨mem_univ cLow, hne_Low0, hvS, Or.inl (mem_filter.mp hcLow_L).2⟩⟩
          have hHb := ctx.Hbonus_ge_light_and_heavy v c0
          have hs1 : 1 ≤ ctx.saved U v := card_pos.mpr ⟨cOut, mem_filter.mpr ⟨mem_univ cOut, hcOut_nU, hvOut⟩⟩
          omega
        · have hs2 : 2 ≤ ctx.saved U v := by
            have hsub : ({cOut, cLow} : Finset (Fin 7)) ⊆ univ.filter fun x : Fin 7 => x ∉ U ∧ v ∈ ctx.A x :=
              insert_subset (mem_filter.mpr ⟨mem_univ cOut, hcOut_nU, hvOut⟩)
                (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ cLow, hcLow_nU, hvAL⟩))
            have := card_le_card hsub; rw [card_pair hne_OutLow] at this; exact this
          omega
      have hno_ge_A0 : ∀ v ∈ ctx.A c0, ctx.score U c0 v ≤ (ctx.A c0).card - 1 := fun v0 hv0A => by
        by_contra hgt
        have hv0ge : (ctx.A c0).card ≤ ctx.score U c0 v0 := by omega
        have hinter3 : 3 ≤ (ctx.A c0 ∩ ctx.A cOut).card := by
          have hu := card_le_card (union_subset (ctx.hAsub c0) (ctx.hAsub cOut))
          have := card_union_add_card_inter (ctx.A c0) (ctx.A cOut); omega
        refine hno c0 hc0U (Or.inl fun b => ?_)
        by_cases hbr : (ctx.A c0).card ≤ b
        · exact (card_le_card (filter_subset _ _)).trans hbr
        · by_cases hbe1 : b = (ctx.A c0).card - 1
          · have hsub : (ctx.A c0).filter (fun x => ctx.score U c0 x ≤ b) ⊆ (ctx.A c0).erase v0 := fun x hx =>
              mem_erase.mpr ⟨fun h => by subst h; have := (mem_filter.mp hx).2; omega, (mem_filter.mp hx).1⟩
            have hc := card_le_card hsub; rw [card_erase_of_mem hv0A] at hc; omega
          · by_cases hbe2 : b = (ctx.A c0).card - 2
            · have hsub : (ctx.A c0).filter (fun x => ctx.score U c0 x ≤ b) ⊆ ctx.A c0 \ (ctx.A c0 ∩ ctx.A cOut) := fun x hx => by
                refine mem_sdiff.mpr ⟨(mem_filter.mp hx).1, fun hI => ?_⟩
                have hms := ctx.master_score hc0U (mem_filter.mp hx).1
                have h2 := hdb_out x (mem_filter.mp hx).1 (mem_inter.mp hI).2
                have := (mem_filter.mp hx).2; dsimp only [W] at hW0_9eq; omega
              have hc := card_le_card hsub; rw [card_sdiff_of_subset inter_subset_left] at hc; omega
            · have h0 : ((ctx.A c0).filter fun x => ctx.score U c0 x ≤ b).card = 0 := by
                rw [card_eq_zero, eq_empty_iff_forall_notMem]
                intro x hx; have := hsc_all x (mem_filter.mp hx).1; have := (mem_filter.mp hx).2; omega
              omega
      have hdisj_FOut : Disjoint (ctx.A c0 ∩ ctx.F) (ctx.A cOut) := disjoint_left.mpr fun f hf hfOut => by
        have hfA0 := (mem_inter.mp hf).1; have hfF := (mem_inter.mp hf).2
        have hms := ctx.master_score hc0U hfA0; rw [if_pos hfF] at hms
        have h2 := hdb_out f hfA0 hfOut
        have hle := hno_ge_A0 f hfA0; dsimp only [W] at hW0_9eq; omega
      have hP6eq : ctx.P.card = 6 := by
        have h1 : (ctx.A c0 ∩ ctx.F).card + (ctx.A cOut).card ≤ ctx.P.card := by
          rw [← card_union_of_disjoint hdisj_FOut]
          exact card_le_card (union_subset (inter_subset_left.trans (ctx.hAsub c0)) (ctx.hAsub cOut))
        have h2 : (ctx.A c0).card + ctx.F.card ≤ ctx.P.card + (ctx.A c0 ∩ ctx.F).card := by
          have := card_union_add_card_inter (ctx.A c0) ctx.F
          have := card_le_card (union_subset (ctx.hAsub c0) ctx.hFsub); omega
        omega
      have h50 := ctx.sumW_P6 hP6eq
      have hne_0Low : c0 ≠ cLow := fun h => hcLow_nU (h ▸ hc0U)
      have hne_0Out : c0 ≠ cOut := fun h => hcOut_nU (h ▸ hc0U)
      have her3 : (((ctx.Light.erase c0).erase cLow).erase cOut).card = 1 := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨hne_OutLow, mem_erase.mpr ⟨hne_0Out.symm, hcOut_L⟩⟩),
            card_erase_of_mem (mem_erase.mpr ⟨hne_0Low.symm, hcLow_L⟩), card_erase_of_mem hc0L, hL4]
      obtain ⟨c2, hc2eq⟩ := card_eq_one.mp her3
      have hc2_m : c2 ∈ ((ctx.Light.erase c0).erase cLow).erase cOut := hc2eq ▸ mem_singleton_self c2
      have hne_2Out : c2 ≠ cOut := (mem_erase.mp hc2_m).1
      have hne_2Low : c2 ≠ cLow := (mem_erase.mp (mem_of_mem_erase hc2_m)).1
      have hne_20 : c2 ≠ c0 := (mem_erase.mp (mem_of_mem_erase (mem_of_mem_erase hc2_m))).1
      have hc2L : c2 ∈ ctx.Light := mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hc2_m))
      by_cases hc2U : c2 ∈ U
      · -- c2 ∈ U => |UL| >= 2 => 48 + a_H + ∑_H |A| + 1 <= 50 => a_H = 1, A cH = empty for all Heavy!
        have hUL_ge2 : 2 ≤ (U ∩ ctx.Light).card := by
          have hsub : ({c0, c2} : Finset (Fin 7)) ⊆ U ∩ ctx.Light :=
            insert_subset hc0UL (singleton_subset_iff.mpr (mem_inter.mpr ⟨hc2U, hc2L⟩))
          have := card_le_card hsub; rw [card_pair hne_20.symm] at this; exact this
        have haH1 : ∑ c ∈ ctx.Heavy, ctx.a c = 1 := by omega
        have hHA0 : ∑ c ∈ ctx.Heavy, (ctx.A c).card = 0 := by omega
        have hH_empty : ∀ cH ∈ ctx.Heavy, ctx.A cH = ∅ := fun cH hcH => by
          rw [← card_eq_zero]
          have := single_le_sum (f := fun c => (ctx.A c).card) (fun _ _ => Nat.zero_le _) hcH; omega
        have hWc2_9 : 9 ≤ ctx.W c2 := hUL9 c2 (mem_inter.mpr ⟨hc2U, hc2L⟩)
        have hAc2_5 : 5 ≤ (ctx.A c2).card := by have := (mem_filter.mp hc2L).2; dsimp only [W] at hWc2_9; omega
        have hinter_ne : (ctx.A c0 ∩ ctx.A cOut ∩ ctx.A c2).Nonempty := by
          have h1 : 3 ≤ (ctx.A c0 ∩ ctx.A cOut).card := by
            have := card_union_add_card_inter (ctx.A c0) (ctx.A cOut)
            have := card_le_card (union_subset (ctx.hAsub c0) (ctx.hAsub cOut)); omega
          have h2 : 2 ≤ (ctx.A c0 ∩ ctx.A cOut ∩ ctx.A c2).card := by
            have := card_union_add_card_inter (ctx.A c0 ∩ ctx.A cOut) (ctx.A c2)
            have hsub0 : ctx.A c0 ∩ ctx.A cOut ⊆ ctx.P := inter_subset_left.trans (ctx.hAsub c0)
            have := card_le_card (union_subset hsub0 (ctx.hAsub c2)); omega
          exact card_pos.mp (by omega)
        obtain ⟨v, hv⟩ := hinter_ne
        have hvA0 := (mem_inter.mp (mem_inter.mp hv).1).1
        have hvOut := (mem_inter.mp (mem_inter.mp hv).1).2
        have hv2 := (mem_inter.mp hv).2
        have hnv3 : 3 ≤ ctx.need v := by
          rw [← ctx.hAdeg v (ctx.hAsub c0 hvA0)]
          have hsub : ({c0, cOut, c2} : Finset (Fin 7)) ⊆ univ.filter fun c => v ∈ ctx.A c :=
            insert_subset (mem_filter.mpr ⟨mem_univ c0, hvA0⟩)
              (insert_subset (mem_filter.mpr ⟨mem_univ cOut, hvOut⟩)
                (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ c2, hv2⟩)))
          have hc := card_le_card hsub
          rw [card_insert_of_notMem (by simp [hne_0Out, hne_20.symm]), card_pair hne_2Out.symm] at hc; exact hc
        have hd2_8 : 8 ≤ ctx.d2 v := by
          have hnd := ctx.hneed_def v; rw [if_pos (ctx.hAsub c0 hvA0)] at hnd
          change ctx.need v = if v ∈ ctx.F then ctx.d2 v - 6 else ctx.d2 v - 5 at hnd
          split_ifs at hnd <;> omega
        exact ctx.no_d2_ge8_empty_H3_a1 hH3 haH1 hvA0 hW0_9 hd2_8 hH_empty
      · -- c2 ∉ U => c2 ∉ Low => W c2 >= 8 => |A c2| >= 4!
        have hc2_nLow : c2 ∉ Low := fun h => hne_2Low (mem_singleton.mp (hcLow_eq ▸ h))
        have hWc2_8 : 8 ≤ ctx.W c2 := by
          by_contra hlt; exact hc2_nLow (mem_filter.mpr ⟨hc2L, hc2U, by omega⟩)
        have hAc2_4 : 4 ≤ (ctx.A c2).card := by have := (mem_filter.mp hc2L).2; dsimp only [W] at hWc2_8; omega
        have hinter_ne : (ctx.A c0 ∩ ctx.A cOut ∩ ctx.A c2).Nonempty := by
          have h1 : 3 ≤ (ctx.A c0 ∩ ctx.A cOut).card := by
            have := card_union_add_card_inter (ctx.A c0) (ctx.A cOut)
            have := card_le_card (union_subset (ctx.hAsub c0) (ctx.hAsub cOut)); omega
          have h2 : 1 ≤ (ctx.A c0 ∩ ctx.A cOut ∩ ctx.A c2).card := by
            have := card_union_add_card_inter (ctx.A c0 ∩ ctx.A cOut) (ctx.A c2)
            have hsub0 : ctx.A c0 ∩ ctx.A cOut ⊆ ctx.P := inter_subset_left.trans (ctx.hAsub c0)
            have := card_le_card (union_subset hsub0 (ctx.hAsub c2)); omega
          exact card_pos.mp h2
        obtain ⟨v, hv⟩ := hinter_ne
        have hvA0 := (mem_inter.mp (mem_inter.mp hv).1).1
        have hvOut := (mem_inter.mp (mem_inter.mp hv).1).2
        have hv2 := (mem_inter.mp hv).2
        have hvLow : v ∈ ctx.S cLow ∨ v ∈ ctx.A cLow := by
          by_contra hneither; push Not at hneither
          have hav := ctx.avail_light_ge2 (ctx.hAsub c0 hvA0) (mem_filter.mp hcLow_L).2 hneither.1
          have hm := ctx.move1 hvA0 hneither.1 hneither.2 (by omega); have := (mem_filter.mp hcLow_m).2.2; omega
        have h3 : 3 ≤ ctx.Hbonus v c0 + ctx.saved U v := by
          rcases hvLow with hvS | hvAL
          · have h1 : 1 ≤ (univ.filter fun x : Fin 7 => x ≠ c0 ∧ v ∈ ctx.S x ∧
                (ctx.w x ≤ 4 ∨ ∃ A : ↑ctx.L3, ctx.c3 A = x ∧ v ∈ A.1 ∧ ctx.w c0 + A.1.card < ctx.w x)).card :=
              card_pos.mpr ⟨cLow, mem_filter.mpr ⟨mem_univ cLow, hne_0Low.symm, hvS, Or.inl (mem_filter.mp hcLow_L).2⟩⟩
            have hHb := ctx.Hbonus_ge_light_and_heavy v c0
            have hs2 : 2 ≤ ctx.saved U v := by
              have hsub : ({cOut, c2} : Finset (Fin 7)) ⊆ univ.filter fun x : Fin 7 => x ∉ U ∧ v ∈ ctx.A x :=
                insert_subset (mem_filter.mpr ⟨mem_univ cOut, hcOut_nU, hvOut⟩)
                  (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ c2, hc2U, hv2⟩))
              have := card_le_card hsub; rw [card_pair hne_2Out.symm] at this; exact this
            omega
          · have hs3 : 3 ≤ ctx.saved U v := by
              have hsub : ({cOut, c2, cLow} : Finset (Fin 7)) ⊆ univ.filter fun x : Fin 7 => x ∉ U ∧ v ∈ ctx.A x :=
                insert_subset (mem_filter.mpr ⟨mem_univ cOut, hcOut_nU, hvOut⟩)
                  (insert_subset (mem_filter.mpr ⟨mem_univ c2, hc2U, hv2⟩)
                    (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ cLow, hcLow_nU, hvAL⟩)))
              have := card_le_card hsub
              rw [card_insert_of_notMem (by simp [hne_2Out.symm, hne_OutLow]), card_pair hne_2Low] at this; exact this
            omega
        have hms := ctx.master_score hc0U hvA0
        have hle := hno_ge_A0 v hvA0; dsimp only [W] at hW0_9eq; omega
    · -- Light \ (U ∪ Low) = empty => |U ∩ Light| = 3 => sumW >= 50 + a_H + ∑_H |A|!
      rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at hLout_ne
      have hUL_sub : U ∩ ctx.Light ⊆ ctx.Light \ Low := fun c hc =>
        mem_sdiff.mpr ⟨(mem_inter.mp hc).2, fun h => (mem_filter.mp h).2.1 (mem_inter.mp hc).1⟩
      have hUL_eq3 : (U ∩ ctx.Light).card = 3 := by
        have hEq : U ∩ ctx.Light = ctx.Light \ Low := Subset.antisymm hUL_sub hLout_ne
        rw [hEq, card_sdiff_of_subset (filter_subset _ _), hL4, hLow_eq1]
      have hP5eq : ctx.P.card = 5 := by
        by_contra hne; have := ctx.sumW_P6 (by omega); omega
      have haH1 : ∑ c ∈ ctx.Heavy, ctx.a c = 1 := by omega
      have hHA0 : ∑ c ∈ ctx.Heavy, (ctx.A c).card = 0 := by omega
      have hH_empty : ∀ cH ∈ ctx.Heavy, ctx.A cH = ∅ := fun cH hcH => by
        rw [← card_eq_zero]
        have := single_le_sum (f := fun c => (ctx.A c).card) (fun _ _ => Nat.zero_le _) hcH; omega
      have hA0_eqP : ctx.A c0 = ctx.P := eq_of_subset_of_card_le (ctx.hAsub c0) (by omega)
      have hsum_need16 : ∑ v ∈ ctx.P, ctx.need v = 16 := by have := ctx.sumW_eq_need; omega
      have hex4 : ∃ v ∈ ctx.P, 4 ≤ ctx.need v := by
        by_contra hall; push Not at hall
        have hle : ∑ v ∈ ctx.P, ctx.need v ≤ 3 * ctx.P.card := by
          calc _ ≤ ∑ _v ∈ ctx.P, 3 := sum_le_sum fun v hv => by have := hall v hv; omega
            _ = 3 * ctx.P.card := by simp [mul_comm]
        omega
      obtain ⟨v, hvP, hnv4⟩ := hex4
      have hd2_8 : 8 ≤ ctx.d2 v := by
        have hnd := ctx.hneed_def v; rw [if_pos hvP] at hnd
        change ctx.need v = if v ∈ ctx.F then ctx.d2 v - 6 else ctx.d2 v - 5 at hnd
        split_ifs at hnd <;> omega
      exact ctx.no_d2_ge8_empty_H3_a1 hH3 haH1 (hA0_eqP.symm ▸ hvP) hW0_9 hd2_8 hH_empty


set_option maxHeartbeats 800000 in
lemma peel_WL_eq8_K0_P4 (ctx : CtxH2) {U : Finset (Fin 7)} (hP4eq : ctx.P.card = 4)
    (hno : ∀ c ∈ U, ¬ ctx.CanLast U c) (hall8L : ∀ c ∈ U ∩ ctx.Light, 8 ≤ ctx.W c)
    {c0 : Fin 7} (hc0U : c0 ∈ U) (hc0L : c0 ∈ ctx.Light) (hW0_8 : ctx.W c0 = 8)
    (hK0 : ∀ c ∈ ctx.Light, c ∉ U → 7 ≤ ctx.W c) : False := by
  let UL := U ∩ ctx.Light
  have hUL_sub : UL ⊆ ctx.Light := inter_subset_right
  let UH := U ∩ ctx.Heavy
  have hLH7 := ctx.light_add_heavy
  have hH_le3 := ctx.heavy_le3
  obtain ⟨hH_ge1, hH1_12, hH2_15, _⟩ := ctx.heavy_profile_5
  have huLH : ctx.Light ∪ ctx.Heavy = univ := by
    ext c; simp only [Light, Heavy, mem_union, mem_filter, mem_univ, true_and, iff_true]; exact ctx.hw_split c
  have hdLH : Disjoint ctx.Light ctx.Heavy := disjoint_left.mpr fun c h1 h2 => by
    have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hsum_all : ∑ c : Fin 7, ctx.W c = ∑ c ∈ ctx.Light, ctx.W c + ∑ c ∈ ctx.Heavy, ctx.W c := by
    conv_lhs => rw [← huLH]; exact sum_union hdLH
  have hU_split : UL.card + UH.card = U.card := by
    have hu : UL ∪ UH = U := by
      ext c; simp only [UL, UH, mem_union, mem_inter]; constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hc; rcases ctx.hw_split c with h4 | h6
        · exact Or.inl ⟨hc, mem_filter.mpr ⟨mem_univ c, h4⟩⟩
        · exact Or.inr ⟨hc, mem_filter.mpr ⟨mem_univ c, h6⟩⟩
    have hd : Disjoint UL UH := disjoint_left.mpr fun c h1 h2 =>
      disjoint_left.mp hdLH (mem_inter.mp h1).2 (mem_inter.mp h2).2
    rw [← card_union_of_disjoint hd, hu]
  have hsumL_lb : 7 * ctx.Light.card + UL.card ≤ ∑ c ∈ ctx.Light, ctx.W c := by
    have hsp : ∑ c ∈ ctx.Light, ctx.W c = ∑ c ∈ UL, ctx.W c + ∑ c ∈ ctx.Light \ UL, ctx.W c :=
      (sum_sdiff inter_subset_right).symm.trans (add_comm _ _)
    have h1 : 8 * UL.card ≤ ∑ c ∈ UL, ctx.W c := by
      calc _ = ∑ _c ∈ UL, 8 := by simp [mul_comm]
        _ ≤ _ := sum_le_sum fun c hc => hall8L c hc
    have h2 : 7 * (ctx.Light \ UL).card ≤ ∑ c ∈ ctx.Light \ UL, ctx.W c := by
      calc _ = ∑ _c ∈ ctx.Light \ UL, 7 := by simp [mul_comm]
        _ ≤ _ := sum_le_sum fun c hc => hK0 c (mem_sdiff.mp hc).1 (fun hU => (mem_sdiff.mp hc).2 (mem_inter.mpr ⟨hU, (mem_sdiff.mp hc).1⟩))
    have hcs : UL.card + (ctx.Light \ UL).card = ctx.Light.card := by
      have hle : UL.card ≤ ctx.Light.card := card_le_card hUL_sub
      rw [card_sdiff_of_subset hUL_sub]; omega
    omega
  have hWH_ge_w : ∑ c ∈ ctx.Heavy, ctx.w c ≤ ∑ c ∈ ctx.Heavy, ctx.W c :=
    sum_le_sum fun c _ => by dsimp only [W]; omega
  have h52 := ctx.sumW_P4 hP4eq
  have hUL_pos : 1 ≤ UL.card := card_pos.mpr ⟨c0, mem_inter.mpr ⟨hc0U, hc0L⟩⟩
  have hH_ge2 : 2 ≤ ctx.Heavy.card := by
    by_contra hlt; have hH1 : ctx.Heavy.card = 1 := by omega
    have := hH1_12 hH1; omega
  have hw0_4 : ctx.w c0 = 4 := by
    have := (mem_filter.mp hc0L).2; have hAle4 : (ctx.A c0).card ≤ 4 := (card_le_card (ctx.hAsub c0)).trans (by omega)
    dsimp only [W] at hW0_8; omega
  have hA0_eqP : ctx.A c0 = ctx.P := eq_of_subset_of_card_le (ctx.hAsub c0) (by dsimp only [W] at hW0_8; omega)
  have hcard4 : (ctx.A c0).card = 4 := by rw [hA0_eqP, hP4eq]
  have hF_subA0 : ctx.F ⊆ ctx.A c0 := hA0_eqP.symm ▸ ctx.hFsub
  have hF2 : 2 ≤ ctx.F.card := ctx.hF_ge2 (by omega)
  have hsc_all : ∀ v ∈ ctx.A c0, 2 ≤ ctx.score U c0 v := fun v hvA => by have := ctx.master_score hc0U hvA; omega
  have hsc_F : ∀ f ∈ ctx.F, 3 ≤ ctx.score U c0 f := fun f hfF => by
    have hms := ctx.master_score hc0U (hF_subA0 hfF); rw [if_pos hfF] at hms; omega
  have hpeel_of_ex4 : (∃ u ∈ ctx.A c0, 4 ≤ ctx.score U c0 u) → False := fun ⟨u, huA, hu4⟩ => by
    obtain ⟨f, hfF, hfu⟩ := exists_mem_ne (by omega : 1 < ctx.F.card) u
    have hfA : f ∈ ctx.A c0 := hF_subA0 hfF
    have hf3 := hsc_F f hfF
    refine hno c0 hc0U (Or.inl fun b => ?_)
    by_cases hb4 : 4 ≤ b
    · exact (card_le_card (filter_subset _ _)).trans (by omega)
    · by_cases hb3 : b = 3
      · have hsub : (ctx.A c0).filter (fun x => ctx.score U c0 x ≤ b) ⊆ (ctx.A c0).erase u := fun x hx =>
          mem_erase.mpr ⟨fun h => by subst h; have := (mem_filter.mp hx).2; omega, (mem_filter.mp hx).1⟩
        have hc := card_le_card hsub; rw [card_erase_of_mem huA, hcard4] at hc; omega
      · by_cases hb2 : b = 2
        · have hsub : (ctx.A c0).filter (fun x => ctx.score U c0 x ≤ b) ⊆ ((ctx.A c0).erase u).erase f := fun x hx =>
            mem_erase.mpr ⟨fun h => by subst h; have := (mem_filter.mp hx).2; omega,
              mem_erase.mpr ⟨fun h => by subst h; have := (mem_filter.mp hx).2; omega, (mem_filter.mp hx).1⟩⟩
          have hc := card_le_card hsub
          rw [card_erase_of_mem (mem_erase.mpr ⟨hfu, hfA⟩), card_erase_of_mem huA, hcard4] at hc; omega
        · have h0 : ((ctx.A c0).filter fun x => ctx.score U c0 x ≤ b).card = 0 := by
            rw [card_eq_zero, eq_empty_iff_forall_notMem]
            intro x hx; have := hsc_all x (mem_filter.mp hx).1; have := (mem_filter.mp hx).2; omega
          omega
  by_cases hLout : (ctx.Light \ UL).Nonempty
  · obtain ⟨co, hco⟩ := hLout
    have hcoL : co ∈ ctx.Light := (mem_sdiff.mp hco).1
    have hcoU : co ∉ U := fun hU => (mem_sdiff.mp hco).2 (mem_inter.mpr ⟨hU, hcoL⟩)
    have hWco7 := hK0 co hcoL hcoU
    have hAco3 : 3 ≤ (ctx.A co).card := by have := (mem_filter.mp hcoL).2; dsimp only [W] at hWco7; omega
    have hinter_ne : (ctx.F ∩ ctx.A co).Nonempty := by
      have hu : ctx.F ∪ ctx.A co ⊆ ctx.P := union_subset ctx.hFsub (ctx.hAsub co)
      have hc := card_le_card hu; have := card_union_add_card_inter ctx.F (ctx.A co)
      exact card_pos.mp (by omega)
    obtain ⟨f, hf⟩ := hinter_ne
    have hfF := (mem_inter.mp hf).1; have hfAco := (mem_inter.mp hf).2
    have hsav1 : 1 ≤ ctx.saved U f := card_pos.mpr ⟨co, mem_filter.mpr ⟨mem_univ co, hcoU, hfAco⟩⟩
    have hms := ctx.master_score hc0U (hF_subA0 hfF); rw [if_pos hfF] at hms
    exact hpeel_of_ex4 ⟨f, hF_subA0 hfF, by omega⟩
  · rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at hLout
    have hUL_eq : UL.card = ctx.Light.card := congrArg Finset.card (Subset.antisymm inter_subset_right hLout)
    have hH3 : ctx.Heavy.card = 3 := by
      by_contra hne; have hH2 : ctx.Heavy.card = 2 := by omega
      have := hH2_15 hH2; omega
    have hL4 : ctx.Light.card = 4 := by omega
    obtain ⟨hH_eq_aH, haH_ge1⟩ := ctx.heavy3_sum_w_eq hH3
    have hWH_sp : ∑ c ∈ ctx.Heavy, ctx.W c = ∑ c ∈ ctx.Heavy, ctx.w c + ∑ c ∈ ctx.Heavy, (ctx.A c).card := by
      dsimp only [W]; exact sum_add_distrib
    have hUH_le : UH.card ≤ ∑ c ∈ ctx.Heavy, (ctx.A c).card := by
      calc UH.card = ∑ _c ∈ UH, 1 := by simp
        _ ≤ ∑ c ∈ UH, (ctx.A c).card := sum_le_sum fun c hc => by
            by_contra h0
            have hAe : ctx.A c = ∅ := card_eq_zero.mp (by omega)
            exact hno c (mem_inter.mp hc).1 (Or.inl fun b => by rw [hAe, filter_empty, card_empty]; omega)
        _ ≤ _ := sum_le_sum_of_subset inter_subset_right
    by_cases h52eq : ∑ c : Fin 7, ctx.W c = 52
    · -- sumW = 52 => 3*∑ d4 + 2*∑ d3 = 63 - 52 - F <= 9; since |W0 ∩ P| <= 2, ∃ u ∈ P with d2 u = 12!
      have hU_le5 : U.card ≤ 5 := by omega
      have hsum_need17 : ∑ v ∈ ctx.P, ctx.need v = 17 := by have := ctx.sumW_eq_need; omega
      have hFsum : ctx.F.card = ∑ v ∈ ctx.P, (if v ∈ ctx.F then 1 else 0) := by
        rw [sum_boole, Nat.cast_id]; congr 1; ext v; simp only [mem_filter]
        exact ⟨fun hv => ⟨ctx.hFsub hv, hv⟩, fun h => h.2⟩
      have hsum_d43 : ∑ v ∈ ctx.P, (3 * ctx.d4 v + 2 * ctx.d3 v) + ctx.F.card = 11 := by
        have h1 : ∑ v ∈ ctx.P, (ctx.need v + (3 * ctx.d4 v + 2 * ctx.d3 v) + (if v ∈ ctx.F then 1 else 0)) = 28 := by
          calc _ = ∑ _v ∈ ctx.P, 7 := sum_congr rfl fun v hv => by
                have hnd := ctx.hneed_def v; rw [if_pos hv] at hnd
                change ctx.need v = if v ∈ ctx.F then ctx.d2 v - 6 else ctx.d2 v - 5 at hnd
                have h12 := ctx.deg12 v; have hd6 := ctx.P_d2_ge6 hv
                split_ifs at hnd ⊢ <;> omega
            _ = 28 := by simp [hP4eq]
        rw [sum_add_distrib, sum_add_distrib, ← hFsum] at h1; omega
      have hex12 : ∃ u ∈ ctx.P, ctx.d2 u = 12 := by
        by_contra hall; push Not at hall
        have hW0_le2 : (ctx.P.filter fun v => ctx.d4 v = 0).card ≤ 2 := by have := ctx.two_W0P_add_P_le9; omega
        have hu : (ctx.P.filter fun v => ctx.d4 v = 1) ∪ (ctx.P.filter fun v => ctx.d4 v = 0) = ctx.P := by
          ext v; simp only [mem_union, mem_filter]; constructor
          · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
          · intro hv; have := ctx.P_q_le3 hv; by_cases h0 : ctx.d4 v = 0; exact Or.inr ⟨hv, h0⟩; exact Or.inl ⟨hv, by omega⟩
        have hd : Disjoint (ctx.P.filter fun v => ctx.d4 v = 1) (ctx.P.filter fun v => ctx.d4 v = 0) :=
          disjoint_left.mpr fun v h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
        have hsp : ∑ v ∈ ctx.P, (3 * ctx.d4 v + 2 * ctx.d3 v) =
            ∑ v ∈ ctx.P.filter (fun v => ctx.d4 v = 1), (3 * ctx.d4 v + 2 * ctx.d3 v) +
            ∑ v ∈ ctx.P.filter (fun v => ctx.d4 v = 0), (3 * ctx.d4 v + 2 * ctx.d3 v) := by
          conv_lhs => rw [← hu]; exact sum_union hd
        have h1 : 3 * (ctx.P.filter fun v => ctx.d4 v = 1).card ≤ ∑ v ∈ ctx.P.filter (fun v => ctx.d4 v = 1), (3 * ctx.d4 v + 2 * ctx.d3 v) := by
          calc _ = ∑ _v ∈ ctx.P.filter (fun v => ctx.d4 v = 1), 3 := by simp [mul_comm]
            _ ≤ _ := sum_le_sum fun v hv => by have := (mem_filter.mp hv).2; omega
        have h0 : 2 * (ctx.P.filter fun v => ctx.d4 v = 0).card ≤ ∑ v ∈ ctx.P.filter (fun v => ctx.d4 v = 0), (3 * ctx.d4 v + 2 * ctx.d3 v) := by
          calc _ = ∑ _v ∈ ctx.P.filter (fun v => ctx.d4 v = 0), 2 := by simp [mul_comm]
            _ ≤ _ := sum_le_sum fun v hv => by
                have hvP := (mem_filter.mp hv).1; have := hall v hvP; have := ctx.deg12 v; omega
        have hcs := card_union_of_disjoint hd; rw [hu, hP4eq] at hcs; omega
      obtain ⟨u, huP, hu12⟩ := hex12
      have huA : u ∈ ctx.A c0 := hA0_eqP.symm ▸ huP
      exact hpeel_of_ex4 ⟨u, huA, by have := ctx.score_ge_of_Ucard hc0U huA; omega⟩
    · -- sumW = 51 => a_H = 1, ∑_H |A| = 0 (all Heavy empty!), no_two_empty_w6_of_A3 kills it in 1 line!
      have haH1 : ∑ c ∈ ctx.Heavy, ctx.a c = 1 := by omega
      have hHA0 : ∑ c ∈ ctx.Heavy, (ctx.A c).card = 0 := by omega
      exact ctx.no_two_empty_w6_of_A3 (c0 := c0) hH3 haH1 (by omega) (by omega) (by omega) fun cH hcH _ => by
        rw [← card_eq_zero]
        have := single_le_sum (f := fun c => (ctx.A c).card) (fun _ _ => Nat.zero_le _) hcH; omega

set_option maxHeartbeats 1600000 in
lemma peel_WL_eq8_K0 (ctx : CtxH2) {U : Finset (Fin 7)} (hUsub : U ⊆ ctx.Active)
    (hP4 : 4 ≤ ctx.P.card) (hno : ∀ c ∈ U, ¬ ctx.CanLast U c) (hall8L : ∀ c ∈ U ∩ ctx.Light, 8 ≤ ctx.W c)
    {c0 : Fin 7} (hc0U : c0 ∈ U) (hc0L : c0 ∈ ctx.Light) (hW0_8 : ctx.W c0 = 8)
    (hK0 : ∀ c ∈ ctx.Light, c ∉ U → 7 ≤ ctx.W c) : False := by
  by_cases hP4eq : ctx.P.card = 4
  · exact ctx.peel_WL_eq8_K0_P4 hP4eq hno hall8L hc0U hc0L hW0_8 hK0
  have hP5 : 5 ≤ ctx.P.card := by omega
  have hP7 := ctx.hP_le7
  have hsum51 := ctx.sumW_P5 hP5
  have hF2 : 2 ≤ ctx.F.card := ctx.hF_ge2 hP4
  let UL := U ∩ ctx.Light
  have hUL_sub : UL ⊆ ctx.Light := inter_subset_right
  let UH := U ∩ ctx.Heavy
  have hLH7 := ctx.light_add_heavy
  have hH_le3 := ctx.heavy_le3
  obtain ⟨hH_ge1, hH1_12, hH2_15, _⟩ := ctx.heavy_profile_5
  have huLH : ctx.Light ∪ ctx.Heavy = univ := by
    ext c; simp only [Light, Heavy, mem_union, mem_filter, mem_univ, true_and, iff_true]; exact ctx.hw_split c
  have hdLH : Disjoint ctx.Light ctx.Heavy := disjoint_left.mpr fun c h1 h2 => by
    have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hsum_all : ∑ c : Fin 7, ctx.W c = ∑ c ∈ ctx.Light, ctx.W c + ∑ c ∈ ctx.Heavy, ctx.W c := by
    conv_lhs => rw [← huLH]; exact sum_union hdLH
  have hU_split : UL.card + UH.card = U.card := by
    have hu : UL ∪ UH = U := by
      ext c; simp only [UL, UH, mem_union, mem_inter]; constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hc; rcases ctx.hw_split c with h4 | h6
        · exact Or.inl ⟨hc, mem_filter.mpr ⟨mem_univ c, h4⟩⟩
        · exact Or.inr ⟨hc, mem_filter.mpr ⟨mem_univ c, h6⟩⟩
    have hd : Disjoint UL UH := disjoint_left.mpr fun c h1 h2 =>
      disjoint_left.mp hdLH (mem_inter.mp h1).2 (mem_inter.mp h2).2
    rw [← card_union_of_disjoint hd, hu]
  have hsumL_lb : 7 * ctx.Light.card + UL.card ≤ ∑ c ∈ ctx.Light, ctx.W c := by
    have hsp : ∑ c ∈ ctx.Light, ctx.W c = ∑ c ∈ UL, ctx.W c + ∑ c ∈ ctx.Light \ UL, ctx.W c :=
      (sum_sdiff inter_subset_right).symm.trans (add_comm _ _)
    have h1 : 8 * UL.card ≤ ∑ c ∈ UL, ctx.W c := by
      calc _ = ∑ _c ∈ UL, 8 := by simp [mul_comm]
        _ ≤ _ := sum_le_sum fun c hc => hall8L c hc
    have h2 : 7 * (ctx.Light \ UL).card ≤ ∑ c ∈ ctx.Light \ UL, ctx.W c := by
      calc _ = ∑ _c ∈ ctx.Light \ UL, 7 := by simp [mul_comm]
        _ ≤ _ := sum_le_sum fun c hc => hK0 c (mem_sdiff.mp hc).1 (fun hU => (mem_sdiff.mp hc).2 (mem_inter.mpr ⟨hU, (mem_sdiff.mp hc).1⟩))
    have hcs : UL.card + (ctx.Light \ UL).card = ctx.Light.card := by
      have hle : UL.card ≤ ctx.Light.card := card_le_card hUL_sub
      rw [card_sdiff_of_subset hUL_sub]; omega
    omega
  have hWH_sp : ∑ c ∈ ctx.Heavy, ctx.W c = ∑ c ∈ ctx.Heavy, ctx.w c + ∑ c ∈ ctx.Heavy, (ctx.A c).card := by
    dsimp only [W]; exact sum_add_distrib
  have hUH_le : UH.card ≤ ∑ c ∈ ctx.Heavy, (ctx.A c).card := by
    calc UH.card = ∑ _c ∈ UH, 1 := by simp
      _ ≤ ∑ c ∈ UH, (ctx.A c).card := sum_le_sum fun c hc => card_pos.mpr (mem_filter.mp (hUsub (mem_inter.mp hc).1)).2
      _ ≤ _ := sum_le_sum_of_subset inter_subset_right
  have hUL_pos : 1 ≤ UL.card := card_pos.mpr ⟨c0, mem_inter.mpr ⟨hc0U, hc0L⟩⟩
  by_cases hH3 : ctx.Heavy.card = 3
  swap
  · by_cases hH1 : ctx.Heavy.card = 1
    · have := hH1_12 hH1; omega
    · have hH2 : ctx.Heavy.card = 2 := by omega
      have hL5 : ctx.Light.card = 5 := by omega
      have hH15 := hH2_15 hH2
      have hU_eq1 : U.card = 1 := by omega
      have hU_sing : U = {c0} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hc0U) (by rw [card_singleton, hU_eq1])).symm
      have hH_sum15 : ∑ c ∈ ctx.Heavy, ctx.w c = 15 := by omega
      have hsumL_w20 : ∑ c ∈ ctx.Light, ctx.w c = 20 := by
        have hsp : ∑ c ∈ ctx.Light, ctx.w c + ∑ c ∈ ctx.Heavy, ctx.w c = 35 := by
          rw [← sum_union hdLH, huLH]; exact ctx.sum_w_eq_35
        omega
      have hallL_w4 : ∀ cL ∈ ctx.Light, ctx.w cL = 4 := fun cL hcL => by
        by_contra hne
        have hle3 : ctx.w cL ≤ 3 := by have := (mem_filter.mp hcL).2; omega
        have hsp := add_sum_erase ctx.Light ctx.w hcL
        have her : ∑ c ∈ ctx.Light.erase cL, ctx.w c ≤ 4 * (ctx.Light.erase cL).card := by
          calc _ ≤ ∑ _c ∈ ctx.Light.erase cL, 4 := sum_le_sum fun c hc => (mem_filter.mp (mem_of_mem_erase hc)).2
            _ = _ := by simp [mul_comm]
        rw [card_erase_of_mem hcL, hL5] at her; omega
      have hw0_4 : ctx.w c0 = 4 := hallL_w4 c0 hc0L
      have hA0_4 : (ctx.A c0).card = 4 := by dsimp only [W] at hW0_8; omega
      have hd3_le2 : ∀ v : Fin 13, ctx.d3 v ≤ 2 := fun v => by
        have hsub : (ctx.L.filter fun b => b.card = 3 ∧ v ∈ b).image (fun b =>
            if h : b ∈ ctx.L3 then ctx.c3 ⟨b, h⟩ else c0) ⊆ ctx.Heavy := by
          intro c hc
          obtain ⟨b, hb, rfl⟩ := mem_image.mp hc
          obtain ⟨hbL, hb3, hvb⟩ := mem_filter.mp hb
          have hL3 : b ∈ ctx.L3 := mem_filter.mpr ⟨hbL, by omega⟩
          rw [dif_pos hL3]
          by_contra hnH
          have hcL : ctx.c3 ⟨b, hL3⟩ ∈ ctx.Light := by
            rcases ctx.hw_split (ctx.c3 ⟨b, hL3⟩) with h4 | h6
            · exact mem_filter.mpr ⟨mem_univ _, h4⟩
            · exact absurd (mem_filter.mpr ⟨mem_univ (ctx.c3 ⟨b, hL3⟩), h6⟩) hnH
          have hwb : ctx.b (ctx.c3 ⟨b, hL3⟩) ≥ 1 := by
            rw [ctx.hb_def]; exact card_pos.mpr ⟨⟨b, hL3⟩, mem_filter.mpr ⟨mem_attach _ _, rfl, hb3⟩⟩
          have hw4 := hallL_w4 _ hcL; have := ctx.hw_ab (ctx.c3 ⟨b, hL3⟩); omega
        have hinj : Set.InjOn (fun b => if h : b ∈ ctx.L3 then ctx.c3 ⟨b, h⟩ else c0)
            ↑(ctx.L.filter fun b => b.card = 3 ∧ v ∈ b) := fun b1 hb1 b2 hb2 hEq => by
          obtain ⟨h1L, h13, hv1⟩ := mem_filter.mp hb1
          obtain ⟨h2L, h23, hv2⟩ := mem_filter.mp hb2
          have hL1 : b1 ∈ ctx.L3 := mem_filter.mpr ⟨h1L, by omega⟩
          have hL2 : b2 ∈ ctx.L3 := mem_filter.mpr ⟨h2L, by omega⟩
          dsimp only at hEq; rw [dif_pos hL1, dif_pos hL2] at hEq
          by_contra hne
          exact ctx.hc3 ⟨b1, hL1⟩ ⟨b2, hL2⟩ (fun h => hne (congrArg Subtype.val h)) ⟨v, mem_inter.mpr ⟨hv1, hv2⟩⟩ hEq
        have hc := card_le_card hsub; rw [card_image_of_injOn hinj, hH2] at hc; exact hc
      have hpast0 : ∀ v ∈ ctx.A c0, ctx.pastA U c0 v = 0 := fun v _ => by
        dsimp only [pastA]; rw [card_eq_zero, eq_empty_iff_forall_notMem]
        intro c hc; exact (mem_filter.mp hc).2.1 (mem_singleton.mp (hU_sing ▸ (mem_filter.mp hc).1))
      refine hno c0 hc0U (Or.inr (Or.inr (Or.inl ⟨by omega, hA0_4, ?_, ?_, ?_, ?_⟩)))
      · intro v hv
        have hdL := ctx.dL3_eq v; have hq := ctx.P_q_le3 (ctx.hAsub c0 hv); have h3 := hd3_le2 v; omega
      · intro v hv
        have hloss0 : ctx.loss U c0 v = 0 := by dsimp only [loss]; rw [hpast0 v hv]; omega
        have hav := ctx.avail_ge_H (ctx.hAval c0 v hv).1
        have h12 := ctx.deg12 v; have hq := ctx.P_q_le3 (ctx.hAsub c0 hv); have h3 := hd3_le2 v; omega
      · have hEq : (ctx.A c0).filter (fun v => 3 + ctx.loss U c0 v ≤ ctx.avail v c0) = ctx.A c0 :=
          filter_true_of_mem fun v hv => by
            have hloss0 : ctx.loss U c0 v = 0 := by dsimp only [loss]; rw [hpast0 v hv]; omega
            have hav := ctx.avail_ge_H (ctx.hAval c0 v hv).1
            have h12 := ctx.deg12 v; have hq := ctx.P_q_le3 (ctx.hAsub c0 hv); have h3 := hd3_le2 v; omega
        rw [hEq, hA0_4]; omega
      · have hEq : (ctx.A c0).filter (fun v => ctx.pastA U c0 v = 0) = ctx.A c0 := filter_true_of_mem hpast0
        rw [hEq, hA0_4]; omega
  have hL4 : ctx.Light.card = 4 := by omega
  obtain ⟨hH_eq_aH, haH_ge1⟩ := ctx.heavy3_sum_w_eq hH3
  have hw0_4le : ctx.w c0 ≤ 4 := (mem_filter.mp hc0L).2
  have hA0_ge4 : 4 ≤ (ctx.A c0).card := by dsimp only [W] at hW0_8; omega
  have hW0_2 := ctx.two_W0P_add_P_le9
  have hsum_saved_lb : (ctx.Light \ UL).card * (3 + (ctx.A c0).card - ctx.P.card) ≤ ∑ v ∈ ctx.A c0, ctx.saved U v := by
    have h1 : ∀ cL ∈ ctx.Light \ UL, 3 + (ctx.A c0).card - ctx.P.card ≤ (ctx.A c0 ∩ ctx.A cL).card := fun cL hcL => by
      have hcL_m := (mem_sdiff.mp hcL).1
      have hcL_nU : cL ∉ U := fun hU => (mem_sdiff.mp hcL).2 (mem_inter.mpr ⟨hU, hcL_m⟩)
      have hW7 := hK0 cL hcL_m hcL_nU
      have hAcL_3 : 3 ≤ (ctx.A cL).card := by have := (mem_filter.mp hcL_m).2; dsimp only [W] at hW7; omega
      have hu := card_le_card (union_subset (ctx.hAsub c0) (ctx.hAsub cL))
      have := card_union_add_card_inter (ctx.A c0) (ctx.A cL); omega
    calc (ctx.Light \ UL).card * (3 + (ctx.A c0).card - ctx.P.card)
        = ∑ _cL ∈ ctx.Light \ UL, (3 + (ctx.A c0).card - ctx.P.card) := by simp
      _ ≤ ∑ cL ∈ ctx.Light \ UL, (ctx.A c0 ∩ ctx.A cL).card := sum_le_sum h1
      _ = ∑ cL ∈ ctx.Light \ UL, ∑ v ∈ ctx.A c0, (if v ∈ ctx.A cL then 1 else 0) :=
          sum_congr rfl fun cL _ => by
            rw [sum_boole, Nat.cast_id]; exact congrArg Finset.card (by ext v; simp [mem_inter, mem_filter])
      _ = ∑ v ∈ ctx.A c0, ∑ cL ∈ ctx.Light \ UL, (if v ∈ ctx.A cL then 1 else 0) := sum_comm
      _ ≤ ∑ v ∈ ctx.A c0, ctx.saved U v := sum_le_sum fun v _ => by
          rw [sum_boole, Nat.cast_id]
          exact card_le_card fun cL hcL => by
            have hm := (mem_filter.mp hcL).1
            exact mem_filter.mpr ⟨mem_univ cL, fun hU => (mem_sdiff.mp hm).2 (mem_inter.mpr ⟨hU, (mem_sdiff.mp hm).1⟩), (mem_filter.mp hcL).2⟩
  have haH_ge2_of_w3 : ctx.w c0 = 3 → 2 ≤ ∑ c ∈ ctx.Heavy, ctx.a c := fun hw3 => by
    have ha0_0 : ctx.a c0 = 0 := by have := ctx.hw_ab c0; omega
    have haL_le3 : ∑ c ∈ ctx.Light, ctx.a c ≤ 3 := by
      have hsp := add_sum_erase ctx.Light ctx.a hc0L
      have her : ∑ c ∈ ctx.Light.erase c0, ctx.a c ≤ (ctx.Light.erase c0).card := by
        calc _ ≤ ∑ _c ∈ ctx.Light.erase c0, 1 := sum_le_sum fun c hc => by
              have := ctx.hlight_sing c (mem_filter.mp (mem_of_mem_erase hc)).2; have := ctx.hcnt_ab c; omega
          _ = _ := by simp
      rw [card_erase_of_mem hc0L, hL4] at her; omega
    have ha_sp : ∑ c ∈ ctx.Light, ctx.a c + ∑ c ∈ ctx.Heavy, ctx.a c = 5 := by rw [← sum_union hdLH, huLH]; exact ctx.hsum_a
    omega
  by_cases hU1 : U.card = 1
  · have hU_sing : U = {c0} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hc0U) (by rw [card_singleton, hU1])).symm
    have hUL1 : UL.card = 1 := by omega
    have hLout3 : (ctx.Light \ UL).card = 3 := by rw [card_sdiff_of_subset hUL_sub, hL4, hUL1]
    have hpast0 : ∀ v ∈ ctx.A c0, ctx.pastA U c0 v = 0 := fun v _ => by
      dsimp only [pastA]; rw [card_eq_zero, eq_empty_iff_forall_notMem]
      intro c hc; exact (mem_filter.mp hc).2.1 (mem_singleton.mp (hU_sing ▸ (mem_filter.mp hc).1))
    by_cases hw0_3 : ctx.w c0 = 3
    · have haH2 := haH_ge2_of_w3 hw0_3
      have hA0_5 : (ctx.A c0).card = 5 := by dsimp only [W] at hW0_8; omega
      have hP_le6 : ctx.P.card ≤ 6 := by by_contra hgt; have := ctx.sumW_P7 (by omega); omega
      refine hno c0 hc0U (Or.inl fun b => ?_)
      by_cases hb5 : 5 ≤ b
      · exact (card_le_card (filter_subset _ _)).trans (by omega)
      · by_cases hb4 : b = 4
        · subst hb4; by_contra hgt
          have hall4 : ∀ v ∈ ctx.A c0, ctx.score U c0 v ≤ 4 := fun v hv => by
            by_contra h5
            have hsub : (ctx.A c0).filter (fun x => ctx.score U c0 x ≤ 4) ⊆ (ctx.A c0).erase v := fun x hx =>
              mem_erase.mpr ⟨fun h => by subst h; have := (mem_filter.mp hx).2; omega, (mem_filter.mp hx).1⟩
            have hc := card_le_card hsub; rw [card_erase_of_mem hv, hA0_5] at hc; omega
          have hA0F_pos : 1 ≤ (ctx.A c0 ∩ ctx.F).card := by
            have := card_union_add_card_inter (ctx.A c0) ctx.F
            have := card_le_card (union_subset (ctx.hAsub c0) ctx.hFsub); omega
          have hsav_le : ∑ v ∈ ctx.A c0, ctx.saved U v ≤ 4 := by
            have h1 : ∀ v ∈ ctx.A c0, ctx.saved U v ≤ if v ∈ ctx.F then 0 else 1 := fun v hv => by
              have hms := ctx.master_score hc0U hv; have h4 := hall4 v hv
              split_ifs at hms ⊢ <;> omega
            calc ∑ v ∈ ctx.A c0, ctx.saved U v ≤ ∑ v ∈ ctx.A c0, (if v ∈ ctx.F then 0 else 1) := sum_le_sum h1
              _ = (ctx.A c0 \ ctx.F).card := by
                  rw [sum_ite, sum_const_zero, zero_add, sum_const, smul_eq_mul, mul_one]; congr 1; ext v; simp [mem_sdiff]
              _ = (ctx.A c0).card - (ctx.A c0 ∩ ctx.F).card := by
                  have := card_sdiff_add_card_inter (ctx.A c0) ctx.F; omega
              _ ≤ 4 := by omega
          rw [hLout3, hA0_5] at hsum_saved_lb; omega
        · by_cases hb3 : b = 3
          · subst hb3; by_contra hgt
            let S3 := (ctx.A c0).filter fun x => ctx.score U c0 x ≤ 3
            have hS3_4 : 4 ≤ S3.card := by change ¬ (S3.card ≤ 3) at hgt; omega
            obtain ⟨cL, hcL⟩ := card_pos.mp (by omega : 0 < (ctx.Light \ UL).card)
            have hcL_m := (mem_sdiff.mp hcL).1
            have hcL_nU : cL ∉ U := fun hU => (mem_sdiff.mp hcL).2 (mem_inter.mpr ⟨hU, hcL_m⟩)
            have hW7 := hK0 cL hcL_m hcL_nU
            have hAcL_3 : 3 ≤ (ctx.A cL).card := by have := (mem_filter.mp hcL_m).2; dsimp only [W] at hW7; omega
            have hdisj : Disjoint S3 (ctx.A cL) := disjoint_left.mpr fun v hv3 hvA => by
              have hms := ctx.master_score hc0U (mem_filter.mp hv3).1
              have hs1 : 1 ≤ ctx.saved U v := card_pos.mpr ⟨cL, mem_filter.mpr ⟨mem_univ cL, hcL_nU, hvA⟩⟩
              have := (mem_filter.mp hv3).2; omega
            have hS3_sub : S3 ⊆ ctx.A c0 := filter_subset _ _
            have hc := card_le_card (union_subset (hS3_sub.trans (ctx.hAsub c0)) (ctx.hAsub cL))
            rw [card_union_of_disjoint hdisj] at hc; omega
          · have h0 : ((ctx.A c0).filter fun x => ctx.score U c0 x ≤ b).card = 0 := by
              rw [card_eq_zero, eq_empty_iff_forall_notMem]
              intro x hx; have := ctx.master_score hc0U (mem_filter.mp hx).1; have := (mem_filter.mp hx).2; omega
            omega
    · have hw0_4 : ctx.w c0 = 4 := by have := ctx.hw_ge3 c0; omega
      have hA0_4 : (ctx.A c0).card = 4 := by dsimp only [W] at hW0_8; omega
      have hd4_sc3 : ∀ v ∈ ctx.A c0, ctx.d4 v = 1 → 3 ≤ ctx.score U c0 v := fun v hvA hd41 => by
        have hms := ctx.master_score hc0U hvA
        by_cases hvF : v ∈ ctx.F
        · rw [if_pos hvF] at hms; omega
        · have hps := ctx.pastA_add_saved hc0U hvA; rw [hpast0 v hvA] at hps
          have hnd := ctx.hneed_def v; rw [if_pos (ctx.hAsub c0 hvA), if_neg hvF] at hnd
          change ctx.need v = ctx.d2 v - 5 at hnd
          have h12 := ctx.deg12 v; have hq := ctx.P_q_le3 (ctx.hAsub c0 hvA); omega
      have hsc2_le_W0 : ((ctx.A c0).filter fun v => ctx.score U c0 v ≤ 2).card ≤ (ctx.P.filter fun v => ctx.d4 v = 0).card :=
        card_le_card fun v hv => by
          refine mem_filter.mpr ⟨ctx.hAsub c0 (mem_filter.mp hv).1, ?_⟩
          by_contra hne0
          have hd41 : ctx.d4 v = 1 := by have := ctx.P_q_le3 (ctx.hAsub c0 (mem_filter.mp hv).1); omega
          have := hd4_sc3 v (mem_filter.mp hv).1 hd41; have := (mem_filter.mp hv).2; omega
      have hall3 : ∀ v ∈ ctx.A c0, ctx.score U c0 v ≤ 3 := fun v hv => by
        by_contra h4
        refine hno c0 hc0U (Or.inl fun b => ?_)
        by_cases hb4 : 4 ≤ b
        · exact (card_le_card (filter_subset _ _)).trans (by omega)
        · by_cases hb3 : b = 3
          · subst hb3
            have hsub : (ctx.A c0).filter (fun x => ctx.score U c0 x ≤ 3) ⊆ (ctx.A c0).erase v := fun x hx =>
              mem_erase.mpr ⟨fun h => by subst h; have := (mem_filter.mp hx).2; omega, (mem_filter.mp hx).1⟩
            have hc := card_le_card hsub; rw [card_erase_of_mem hv, hA0_4] at hc; omega
          · by_cases hb2 : b = 2
            · subst hb2; omega
            · have h0 : ((ctx.A c0).filter fun x => ctx.score U c0 x ≤ b).card = 0 := by
                rw [card_eq_zero, eq_empty_iff_forall_notMem]
                intro x hx; have := ctx.master_score hc0U (mem_filter.mp hx).1; have := (mem_filter.mp hx).2; omega
              omega
      by_cases hP5eq : ctx.P.card = 5
      · have hA0F_pos : 1 ≤ (ctx.A c0 ∩ ctx.F).card := by
          have := card_union_add_card_inter (ctx.A c0) ctx.F
          have := card_le_card (union_subset (ctx.hAsub c0) ctx.hFsub); omega
        have hsav_le3 : ∑ v ∈ ctx.A c0, ctx.saved U v ≤ 3 := by
          have h1 : ∀ v ∈ ctx.A c0, ctx.saved U v ≤ if v ∈ ctx.F then 0 else 1 := fun v hv => by
            have hms := ctx.master_score hc0U hv; have h3 := hall3 v hv
            split_ifs at hms ⊢ <;> omega
          calc ∑ v ∈ ctx.A c0, ctx.saved U v ≤ ∑ v ∈ ctx.A c0, (if v ∈ ctx.F then 0 else 1) := sum_le_sum h1
            _ = (ctx.A c0 \ ctx.F).card := by
                rw [sum_ite, sum_const_zero, zero_add, sum_const, smul_eq_mul, mul_one]; congr 1; ext v; simp [mem_sdiff]
            _ ≤ 3 := by have := card_sdiff_add_card_inter (ctx.A c0) ctx.F; omega
        rw [hLout3, hA0_4, hP5eq] at hsum_saved_lb; omega
      · have hP6 : 6 ≤ ctx.P.card := by omega
        have hW0_le1 : (ctx.P.filter fun v => ctx.d4 v = 0).card ≤ 1 := by omega
        have hex_dL3 : ∃ v0 ∈ ctx.A c0, 3 ≤ ctx.d4 v0 + ctx.d3 v0 := by
          by_contra hall2; push Not at hall2
          refine hno c0 hc0U (Or.inr (Or.inr (Or.inl ⟨by omega, hA0_4, ?_, ?_, ?_, ?_⟩)))
          · intro v hv; rw [ctx.dL3_eq v]; have := hall2 v hv; omega
          · intro v hv; have := ctx.master_score hc0U hv; dsimp only [score] at this; omega
          · have hsp : ((ctx.A c0).filter fun v => 3 + ctx.loss U c0 v ≤ ctx.avail v c0).card +
                ((ctx.A c0).filter fun v => ctx.score U c0 v ≤ 2).card = (ctx.A c0).card := by
              have hu : ((ctx.A c0).filter fun v => 3 + ctx.loss U c0 v ≤ ctx.avail v c0) ∪
                  ((ctx.A c0).filter fun v => ctx.score U c0 v ≤ 2) = ctx.A c0 := by
                ext v; simp only [mem_union, mem_filter]; constructor
                · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
                · intro hv; dsimp only [score]; by_cases h3 : 3 + ctx.loss U c0 v ≤ ctx.avail v c0
                  · exact Or.inl ⟨hv, h3⟩
                  · exact Or.inr ⟨hv, by omega⟩
              have hd : Disjoint ((ctx.A c0).filter fun v => 3 + ctx.loss U c0 v ≤ ctx.avail v c0)
                  ((ctx.A c0).filter fun v => ctx.score U c0 v ≤ 2) :=
                disjoint_left.mpr fun v h1 h2 => by
                  have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; dsimp only [score] at this; omega
              rw [← card_union_of_disjoint hd, hu]
            omega
          · have hEq : (ctx.A c0).filter (fun v => ctx.pastA U c0 v = 0) = ctx.A c0 := filter_true_of_mem hpast0
            rw [hEq, hA0_4]; omega
        obtain ⟨v0, hv0A, hv0_dL3⟩ := hex_dL3
        have hv0_d4_0 : ctx.d4 v0 = 0 := by have := ctx.P_q_le3 (ctx.hAsub c0 hv0A); omega
        have hv0_d2_6 : ctx.d2 v0 = 6 := by have := ctx.deg12 v0; have := ctx.P_q_le3 (ctx.hAsub c0 hv0A); omega
        have hv0_nF : v0 ∉ ctx.F := fun hF => by
          have hnd := ctx.hneed_def v0; rw [if_pos (ctx.hAsub c0 hv0A), if_pos hF] at hnd
          change ctx.need v0 = ctx.d2 v0 - 6 at hnd
          have hpos : 1 ≤ ctx.need v0 := by rw [← ctx.hAdeg v0 (ctx.hAsub c0 hv0A)]; exact card_pos.mpr ⟨c0, mem_filter.mpr ⟨mem_univ c0, hv0A⟩⟩
          omega
        have hv0_sav0 : ctx.saved U v0 = 0 := by
          have hps := ctx.pastA_add_saved hc0U hv0A
          have hnd := ctx.hneed_def v0; rw [if_pos (ctx.hAsub c0 hv0A), if_neg hv0_nF] at hnd
          change ctx.need v0 = ctx.d2 v0 - 5 at hnd; omega
        by_cases hP7eq : ctx.P.card = 7
        · have h48 := ctx.sumW_P7 hP7eq
          have haH1 : ∑ c ∈ ctx.Heavy, ctx.a c = 1 := by omega
          have hHA0 : ∑ c ∈ ctx.Heavy, (ctx.A c).card = 0 := by omega
          exact ctx.no_two_empty_w6_of_A3 (c0 := c0) hH3 haH1 hP4 (by omega) (by omega) fun cH hcH _ => by
            rw [← card_eq_zero]
            have := single_le_sum (f := fun c => (ctx.A c).card) (fun _ _ => Nat.zero_le _) hcH; omega
        · have hP6eq : ctx.P.card = 6 := by omega
          have hsav_le : ∑ v ∈ ctx.A c0, ctx.saved U v ≤ 3 - (ctx.A c0 ∩ ctx.F).card := by
            have h1 : ∀ v ∈ ctx.A c0, ctx.saved U v ≤ if (v = v0 ∨ v ∈ ctx.F) then 0 else 1 := fun v hv => by
              split_ifs with hcond
              · rcases hcond with rfl | hvF
                · omega
                · have hms := ctx.master_score hc0U hv; rw [if_pos hvF] at hms; have := hall3 v hv; omega
              · have hms := ctx.master_score hc0U hv; have := hall3 v hv; omega
            have h2 : ∑ v ∈ ctx.A c0, (if (v = v0 ∨ v ∈ ctx.F) then 0 else 1) =
                ((ctx.A c0).erase v0 \ ctx.F).card := by
              rw [sum_ite, sum_const_zero, zero_add, sum_const, smul_eq_mul, mul_one]
              congr 1; ext v; simp only [mem_filter, mem_sdiff, mem_erase, not_or]; tauto
            have h3 : ((ctx.A c0).erase v0 \ ctx.F).card = 3 - (ctx.A c0 ∩ ctx.F).card := by
              have hEq : (ctx.A c0).erase v0 ∩ ctx.F = ctx.A c0 ∩ ctx.F := by
                ext v; simp only [mem_inter, mem_erase]; exact ⟨fun ⟨⟨_, h1⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨fun h => hv0_nF (h ▸ h2), h1⟩, h2⟩⟩
              have := card_sdiff_add_card_inter ((ctx.A c0).erase v0) ctx.F
              rw [hEq, card_erase_of_mem hv0A, hA0_4] at this; omega
            exact (sum_le_sum h1).trans (by rw [h2, h3])
          rw [hLout3, hA0_4, hP6eq] at hsum_saved_lb
          have hsav_eq3 : ∑ v ∈ ctx.A c0, ctx.saved U v = 3 := by omega
          have hA0F_0 : (ctx.A c0 ∩ ctx.F).card = 0 := by omega
          have hsumL_A_le9 : ∑ cL ∈ ctx.Light \ UL, (ctx.A cL).card ≤ 9 := by
            have hsp : ∀ cL ∈ ctx.Light \ UL, (ctx.A cL).card = (ctx.A c0 ∩ ctx.A cL).card + ((ctx.P \ ctx.A c0) ∩ ctx.A cL).card := fun cL _ => by
              have hu : (ctx.A c0 ∩ ctx.A cL) ∪ ((ctx.P \ ctx.A c0) ∩ ctx.A cL) = ctx.A cL := by
                ext v; simp only [mem_union, mem_inter, mem_sdiff]; constructor
                · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
                · intro hv; by_cases h0 : v ∈ ctx.A c0; exact Or.inl ⟨h0, hv⟩; exact Or.inr ⟨⟨ctx.hAsub cL hv, h0⟩, hv⟩
              have hd : Disjoint (ctx.A c0 ∩ ctx.A cL) ((ctx.P \ ctx.A c0) ∩ ctx.A cL) :=
                disjoint_left.mpr fun v h1 h2 => (mem_sdiff.mp (mem_inter.mp h2).1).2 (mem_inter.mp h1).1
              rw [← card_union_of_disjoint hd, hu]
            have hA0_sum : ∑ cL ∈ ctx.Light \ UL, (ctx.A c0 ∩ ctx.A cL).card ≤ ∑ v ∈ ctx.A c0, ctx.saved U v := by
              calc _ = ∑ cL ∈ ctx.Light \ UL, ∑ v ∈ ctx.A c0, (if v ∈ ctx.A cL then 1 else 0) :=
                    sum_congr rfl fun cL _ => by rw [sum_boole, Nat.cast_id]; exact congrArg Finset.card (by ext v; simp [mem_inter, mem_filter])
                _ = ∑ v ∈ ctx.A c0, ∑ cL ∈ ctx.Light \ UL, (if v ∈ ctx.A cL then 1 else 0) := sum_comm
                _ ≤ ∑ v ∈ ctx.A c0, ctx.saved U v := sum_le_sum fun v _ => by
                    rw [sum_boole, Nat.cast_id]; exact card_le_card fun cL hcL =>
                      mem_filter.mpr ⟨mem_univ cL, fun hU => (mem_sdiff.mp (mem_filter.mp hcL).1).2 (mem_inter.mpr ⟨hU, (mem_sdiff.mp (mem_filter.mp hcL).1).1⟩), (mem_filter.mp hcL).2⟩
            have hPA0_sum : ∑ cL ∈ ctx.Light \ UL, ((ctx.P \ ctx.A c0) ∩ ctx.A cL).card ≤ 6 := by
              calc _ ≤ ∑ _cL ∈ ctx.Light \ UL, 2 := sum_le_sum fun cL _ => by
                    have hle := card_le_card (inter_subset_left (s₁ := ctx.P \ ctx.A c0) (s₂ := ctx.A cL))
                    rw [card_sdiff_of_subset (ctx.hAsub c0), hP6eq, hA0_4] at hle; exact hle
                _ = 6 := by simp [hLout3]
            calc ∑ cL ∈ ctx.Light \ UL, (ctx.A cL).card
                = ∑ cL ∈ ctx.Light \ UL, ((ctx.A c0 ∩ ctx.A cL).card + ((ctx.P \ ctx.A c0) ∩ ctx.A cL).card) := sum_congr rfl hsp
              _ = ∑ cL ∈ ctx.Light \ UL, (ctx.A c0 ∩ ctx.A cL).card + ∑ cL ∈ ctx.Light \ UL, ((ctx.P \ ctx.A c0) ∩ ctx.A cL).card := sum_add_distrib
              _ ≤ 9 := by omega
          have hallL_w4 : ∀ cL ∈ ctx.Light, ctx.w cL = 4 := fun cL hcL => by
            by_cases hEq : cL = c0
            · exact hEq ▸ hw0_4
            · have hcL_diff : cL ∈ ctx.Light \ UL := mem_sdiff.mpr ⟨hcL, fun h => hEq (mem_singleton.mp (hU_sing ▸ (mem_inter.mp h).1))⟩
              have hge3 : ∀ x ∈ ctx.Light \ UL, 3 ≤ (ctx.A x).card := fun x hx => by
                have hxL := (mem_sdiff.mp hx).1
                have hxU : x ∉ U := fun hU => (mem_sdiff.mp hx).2 (mem_inter.mpr ⟨hU, hxL⟩)
                have hW7 := hK0 x hxL hxU; have := (mem_filter.mp hxL).2; dsimp only [W] at hW7; omega
              have hsp := add_sum_erase (ctx.Light \ UL) (fun x => (ctx.A x).card) hcL_diff
              have her : 6 ≤ ∑ x ∈ (ctx.Light \ UL).erase cL, (ctx.A x).card := by
                calc 6 = ∑ _x ∈ (ctx.Light \ UL).erase cL, 3 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hcL_diff, hLout3]
                  _ ≤ _ := sum_le_sum fun x hx => hge3 x (mem_of_mem_erase hx)
              have hW7 := hK0 cL hcL (fun hU => hEq (mem_singleton.mp (hU_sing ▸ hU)))
              have := (mem_filter.mp hcL).2; dsimp only [W] at hW7; omega
          have haH1 : ∑ c ∈ ctx.Heavy, ctx.a c = 1 := by
            have haL4 : ∑ c ∈ ctx.Light, ctx.a c = 4 := by
              calc _ = ∑ _c ∈ ctx.Light, 1 := sum_congr rfl fun c hc => by
                    have hw4 := hallL_w4 c hc; have := ctx.hw_ab c; omega
                _ = 4 := by simp [hL4]
            have ha_sp : ∑ c ∈ ctx.Light, ctx.a c + ∑ c ∈ ctx.Heavy, ctx.a c = 5 := by rw [← sum_union hdLH, huLH]; exact ctx.hsum_a
            omega
          have hA0_disjF : Disjoint (ctx.A c0) ctx.F := disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp hA0F_0)
          have hT_subP : (ctx.A c0).erase v0 ⊆ ctx.P := (erase_subset _ _).trans (ctx.hAsub c0)
          have hT_disjF : Disjoint ((ctx.A c0).erase v0) ctx.F := hA0_disjF.mono_left (erase_subset _ _)
          have hT_d4 : ∀ v ∈ (ctx.A c0).erase v0, ctx.d4 v = 1 := fun v hv => by
            by_contra hne1
            have hd40 : ctx.d4 v = 0 := by have := ctx.P_q_le3 (hT_subP hv); omega
            have hsub2 : ({v, v0} : Finset (Fin 13)) ⊆ ctx.P.filter fun x => ctx.d4 x = 0 :=
              insert_subset (mem_filter.mpr ⟨hT_subP hv, hd40⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨ctx.hAsub c0 hv0A, hv0_d4_0⟩))
            have := card_le_card hsub2; rw [card_pair (mem_erase.mp hv).1] at this; omega
          have hT_notSL : ∀ v ∈ (ctx.A c0).erase v0, ∀ cL ∈ ctx.Light, v ∉ ctx.S cL := fun v hv cL hcL hvS => by
            have hvA := mem_of_mem_erase hv
            by_cases hEq : cL = c0
            · exact (ctx.hAval c0 v hvA).1 (hEq ▸ hvS)
            · have h1 : 1 ≤ (univ.filter fun x : Fin 7 => x ≠ c0 ∧ v ∈ ctx.S x ∧
                  (ctx.w x ≤ 4 ∨ ∃ A : ↑ctx.L3, ctx.c3 A = x ∧ v ∈ A.1 ∧ ctx.w c0 + A.1.card < ctx.w x)).card :=
                card_pos.mpr ⟨cL, mem_filter.mpr ⟨mem_univ cL, hEq, hvS, Or.inl (mem_filter.mp hcL).2⟩⟩
              have hHb := ctx.Hbonus_ge_light_and_heavy v c0
              have hsav1 : 1 ≤ ctx.saved U v := by
                have hps := ctx.pastA_add_saved hc0U hvA; rw [hpast0 v hvA] at hps
                have hnd := ctx.hneed_def v; rw [if_pos (ctx.hAsub c0 hvA), if_neg (disjoint_left.mp hA0_disjF hvA)] at hnd
                change ctx.need v = ctx.d2 v - 5 at hnd
                have h12 := ctx.deg12 v; have hd41 := hT_d4 v hv; have hq := ctx.P_q_le3 (ctx.hAsub c0 hvA); omega
              have hms := ctx.master_score hc0U hvA; have := hall3 v hvA; omega
          have hT_W1_3 : ((ctx.A c0).erase v0 |>.filter fun v => ctx.d4 v = 1).card = 3 := by
            rw [filter_true_of_mem hT_d4, card_erase_of_mem hv0A, hA0_4]
          have hF4 := (ctx.heavy_a_le1_F_lb hT_subP hT_disjF hT_notSL).2 haH1 (by omega)
          have hF_le2 : ctx.F.card ≤ 2 := by
            have hsub : ctx.F ⊆ ctx.P \ ctx.A c0 := subset_sdiff.mpr ⟨ctx.hFsub, hA0_disjF.symm⟩
            have := card_le_card hsub; rw [card_sdiff_of_subset (ctx.hAsub c0), hP6eq, hA0_4] at this; exact this
          omega
  · have hU_ge2 : 2 ≤ U.card := by
      have : 1 ≤ U.card := card_pos.mpr ⟨c0, hc0U⟩; omega
    have hP_le6 : ctx.P.card ≤ 6 := by by_contra hgt; have := ctx.sumW_P7 (by omega); omega
    have hno_UL4 : UL.card ≠ 4 := fun hUL4 => by
      have haH1 : ∑ c ∈ ctx.Heavy, ctx.a c = 1 := by omega
      have hHA0 : ∑ c ∈ ctx.Heavy, (ctx.A c).card = 0 := by omega
      exact ctx.no_two_empty_w6_of_A3 (c0 := c0) hH3 haH1 hP4 (by omega) (by omega) fun cH hcH _ => by
        rw [← card_eq_zero]
        have := single_le_sum (f := fun c => (ctx.A c).card) (fun _ _ => Nat.zero_le _) hcH; omega
    have hUL_le3 : UL.card ≤ 3 := by have := card_le_card ((inter_subset_right : UL ⊆ ctx.Light)); omega
    have hLout_pos : 1 ≤ (ctx.Light \ UL).card := by rw [card_sdiff_of_subset hUL_sub, hL4]; omega
    have hUL_le_L : UL.card ≤ ctx.Light.card := card_le_card hUL_sub
    have hA0_ge4 : 4 ≤ (ctx.A c0).card := by have := (mem_filter.mp hc0L).2; dsimp only [W] at hW0_8; omega
    have hA0_le5 : (ctx.A c0).card ≤ 5 := by have := ctx.hw_ge3 c0; dsimp only [W] at hW0_8; omega
    have hP_le6 : ctx.P.card ≤ 6 := by by_contra hgt; have := ctx.sumW_P7 (by omega); omega
    have hmodes : ((ctx.A c0).card - 1 ≤ ((ctx.A c0).filter fun v => v ∉ ctx.F ∧ ctx.Hbonus v c0 = 0 ∧ ctx.saved U v = 0).card) ∨
        (∀ v ∈ ctx.A c0, (if v ∈ ctx.F then 1 else 0) + ctx.Hbonus v c0 + ctx.saved U v ≤ 1) := by
      by_contra hneither; push Not at hneither
      obtain ⟨hM1, v_hi, hv_hiA, hv_hi_gt⟩ := hneither
      refine hno c0 hc0U (Or.inl fun b => ?_)
      by_cases hbr : (ctx.A c0).card ≤ b
      · exact (card_le_card (filter_subset _ _)).trans hbr
      · by_cases hbe1 : b = (ctx.A c0).card - 1
        · have hsub : (ctx.A c0).filter (fun x => ctx.score U c0 x ≤ b) ⊆ (ctx.A c0).erase v_hi := fun x hx =>
            mem_erase.mpr ⟨fun h => by
              subst h; have hms := ctx.master_score hc0U hv_hiA; have := (mem_filter.mp hx).2
              dsimp only [W] at hW0_8; split_ifs at hms hv_hi_gt <;> omega, (mem_filter.mp hx).1⟩
          have hc := card_le_card hsub; rw [card_erase_of_mem hv_hiA] at hc; omega
        · by_cases hbe2 : b = (ctx.A c0).card - 2
          · have hsub : (ctx.A c0).filter (fun x => ctx.score U c0 x ≤ b) ⊆
                (ctx.A c0).filter fun v => v ∉ ctx.F ∧ ctx.Hbonus v c0 = 0 ∧ ctx.saved U v = 0 := fun x hx => by
              have hxA := (mem_filter.mp hx).1; have hms := ctx.master_score hc0U hxA; have := (mem_filter.mp hx).2
              dsimp only [W] at hW0_8
              have hnF : x ∉ ctx.F := fun hF => by rw [if_pos hF] at hms; omega
              rw [if_neg hnF] at hms
              exact mem_filter.mpr ⟨hxA, hnF, by omega, by omega⟩
            exact (card_le_card hsub).trans (by omega)
          · have h0 : ((ctx.A c0).filter fun x => ctx.score U c0 x ≤ b).card = 0 := by
              rw [card_eq_zero, eq_empty_iff_forall_notMem]
              intro x hx; have := ctx.master_score hc0U (mem_filter.mp hx).1; have := (mem_filter.mp hx).2
              dsimp only [W] at hW0_8; omega
            omega
    rcases hmodes with hMode1 | hMode2
    · -- MODE 1: |B6| >= |A c0| - 1 >= 3!
      let B6 := (ctx.A c0).filter fun v => v ∉ ctx.F ∧ ctx.Hbonus v c0 = 0 ∧ ctx.saved U v = 0
      change (ctx.A c0).card - 1 ≤ B6.card at hMode1
      obtain ⟨cL0, hcL0⟩ := card_pos.mp hLout_pos
      have hLout_sub : ∀ cL ∈ ctx.Light \ UL, ctx.A cL ⊆ ctx.P \ B6 := fun cL hcL v hvA => by
        refine mem_sdiff.mpr ⟨ctx.hAsub cL hvA, fun hvB => ?_⟩
        have hcL_nU : cL ∉ U := fun hU => (mem_sdiff.mp hcL).2 (mem_inter.mpr ⟨hU, (mem_sdiff.mp hcL).1⟩)
        have hs1 : 1 ≤ ctx.saved U v := card_pos.mpr ⟨cL, mem_filter.mpr ⟨mem_univ cL, hcL_nU, hvA⟩⟩
        have := (mem_filter.mp hvB).2.2.2; omega
      have hAcL0_3 : 3 ≤ (ctx.A cL0).card := by
        have hcL0_m := (mem_sdiff.mp hcL0).1
        have hW7 := hK0 cL0 hcL0_m (fun hU => (mem_sdiff.mp hcL0).2 (mem_inter.mpr ⟨hU, hcL0_m⟩))
        have := (mem_filter.mp hcL0_m).2; dsimp only [W] at hW7; omega
      have hB6_subP : B6 ⊆ ctx.P := (filter_subset _ _).trans (ctx.hAsub c0)
      have hPB6_ge3 : 3 ≤ ctx.P.card - B6.card := by
        have := hAcL0_3.trans (card_le_card (hLout_sub cL0 hcL0))
        rw [card_sdiff_of_subset hB6_subP] at this; exact this
      have hP6eq : ctx.P.card = 6 := by omega
      have h50 := ctx.sumW_P6 hP6eq
      have hB6_3 : B6.card = 3 := by omega
      have hA0_4 : (ctx.A c0).card = 4 := by omega
      have hw0_4 : ctx.w c0 = 4 := by dsimp only [W] at hW0_8; omega
      have hLout_eq : ∀ cL ∈ ctx.Light \ UL, ctx.A cL = ctx.P \ B6 ∧ ctx.w cL = 4 ∧ ctx.W cL = 7 := fun cL hcL => by
        have hcL_m := (mem_sdiff.mp hcL).1
        have hcL_nU : cL ∉ U := fun hU => (mem_sdiff.mp hcL).2 (mem_inter.mpr ⟨hU, hcL_m⟩)
        have hW7 := hK0 cL hcL_m hcL_nU
        have h3 : 3 ≤ (ctx.A cL).card := by have := (mem_filter.mp hcL_m).2; dsimp only [W] at hW7; omega
        have hEq : ctx.A cL = ctx.P \ B6 := eq_of_subset_of_card_le (hLout_sub cL hcL) (by rw [card_sdiff_of_subset hB6_subP, hP6eq, hB6_3]; exact h3)
        have hAc3 : (ctx.A cL).card = 3 := by rw [hEq, card_sdiff_of_subset hB6_subP, hP6eq, hB6_3]
        have hw4 : ctx.w cL = 4 := by have := (mem_filter.mp hcL_m).2; dsimp only [W] at hW7; omega
        exact ⟨hEq, hw4, by dsimp only [W]; omega⟩
      have hA0B6_1 : (ctx.A c0 \ B6).card = 1 := by rw [card_sdiff_of_subset (filter_subset _ _), hA0_4, hB6_3]
      obtain ⟨x0, hx0eq⟩ := card_eq_one.mp hA0B6_1
      have hx0_m : x0 ∈ ctx.A c0 \ B6 := hx0eq ▸ mem_singleton_self x0
      have hx0A0 : x0 ∈ ctx.A c0 := (mem_sdiff.mp hx0_m).1
      have hx0nB6 : x0 ∉ B6 := (mem_sdiff.mp hx0_m).2
      have hx0_PB6 : x0 ∈ ctx.P \ B6 := mem_sdiff.mpr ⟨ctx.hAsub c0 hx0A0, hx0nB6⟩
      have hW0_le1 : (ctx.P.filter fun v => ctx.d4 v = 0).card ≤ 1 := by omega
      have hB6_notSL : ∀ v ∈ B6, ∀ cL ∈ ctx.Light, v ∉ ctx.S cL := fun v hv cL hcL hvS => by
        have hvA := (mem_filter.mp hv).1
        by_cases hEq : cL = c0
        · exact (ctx.hAval c0 v hvA).1 (hEq ▸ hvS)
        · have h1 : 1 ≤ (univ.filter fun x : Fin 7 => x ≠ c0 ∧ v ∈ ctx.S x ∧
              (ctx.w x ≤ 4 ∨ ∃ A : ↑ctx.L3, ctx.c3 A = x ∧ v ∈ A.1 ∧ ctx.w c0 + A.1.card < ctx.w x)).card :=
            card_pos.mpr ⟨cL, mem_filter.mpr ⟨mem_univ cL, hEq, hvS, Or.inl (mem_filter.mp hcL).2⟩⟩
          have hHb := ctx.Hbonus_ge_light_and_heavy v c0; have := (mem_filter.mp hv).2.2.1; omega
      have hB6_disjF : Disjoint B6 ctx.F := disjoint_left.mpr fun v hv hF => (mem_filter.mp hv).2.1 hF
      have hB6_W1_ge2 : 2 ≤ (B6.filter fun v => ctx.d4 v = 1).card := by
        have hu : (B6.filter fun v => ctx.d4 v = 0) ∪ (B6.filter fun v => ctx.d4 v = 1) = B6 := by
          ext v; simp only [mem_union, mem_filter]; constructor
          · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
          · intro hv; have := ctx.P_q_le3 (hB6_subP hv); by_cases h0 : ctx.d4 v = 0; exact Or.inl ⟨hv, h0⟩; exact Or.inr ⟨hv, by omega⟩
        have hd : Disjoint (B6.filter fun v => ctx.d4 v = 0) (B6.filter fun v => ctx.d4 v = 1) :=
          disjoint_left.mpr fun v h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
        have hsp := card_union_of_disjoint hd; rw [hu, hB6_3] at hsp
        have hle : (B6.filter fun v => ctx.d4 v = 0).card ≤ (ctx.P.filter fun v => ctx.d4 v = 0).card :=
          card_le_card fun v hv => mem_filter.mpr ⟨hB6_subP (mem_filter.mp hv).1, (mem_filter.mp hv).2⟩
        omega
      by_cases haH1 : ∑ c ∈ ctx.Heavy, ctx.a c = 1
      · -- a_H = 1 => heavy_a_le1_F_lb on B6 gives F.card >= 3 => F = P \ B6!
        have hF_ge3 := (ctx.heavy_a_le1_F_lb hB6_subP hB6_disjF hB6_notSL).2 haH1 hB6_W1_ge2
        have hF_eq : ctx.F = ctx.P \ B6 := eq_of_subset_of_card_le (subset_sdiff.mpr ⟨ctx.hFsub, hB6_disjF.symm⟩)
          (by rw [card_sdiff_of_subset hB6_subP, hP6eq, hB6_3]; omega)
        by_cases hw6_all0 : ∀ cH ∈ ctx.Heavy, ctx.w cH = 6 → ctx.A cH = ∅
        · exact ctx.no_two_empty_w6_of_A3 (c0 := c0) hH3 haH1 hP4 (by omega) (by omega) hw6_all0
        · -- Some w=6 Heavy color cH6 has A cH6 ≠ empty!
          push Not at hw6_all0
          obtain ⟨cH6, hcH6_H, hwH6, hAH6_ne⟩ := hw6_all0
          have hUL_le2 : UL.card ≤ 2 := by
            have hpos : 1 ≤ (ctx.A cH6).card := card_pos.mpr hAH6_ne
            have hle : (ctx.A cH6).card ≤ ∑ c ∈ ctx.Heavy, (ctx.A c).card :=
              single_le_sum (f := fun c => (ctx.A c).card) (fun _ _ => Nat.zero_le _) hcH6_H
            omega
          have hLout_ge2 : 2 ≤ (ctx.Light \ UL).card := by rw [card_sdiff_of_subset hUL_sub, hL4]; omega
          have hx0F : x0 ∈ ctx.F := hF_eq.symm ▸ hx0_PB6
          have hx0_need : 1 + (ctx.Light \ UL).card ≤ ctx.need x0 := by
            rw [← ctx.hAdeg x0 (ctx.hAsub c0 hx0A0)]
            have hsub : insert c0 (ctx.Light \ UL) ⊆ univ.filter fun c : Fin 7 => x0 ∈ ctx.A c :=
              insert_subset (mem_filter.mpr ⟨mem_univ c0, hx0A0⟩)
                (fun cL hcL => mem_filter.mpr ⟨mem_univ cL, (hLout_eq cL hcL).1.symm ▸ hx0_PB6⟩)
            have hc0_n : c0 ∉ ctx.Light \ UL := fun h => (mem_sdiff.mp h).2 (mem_inter.mpr ⟨hc0U, hc0L⟩)
            have := card_le_card hsub; rw [card_insert_of_notMem hc0_n] at this; omega
          have hx0_d2_9 : 9 ≤ ctx.d2 x0 := by
            have hnd := ctx.hneed_def x0; rw [if_pos (ctx.hAsub c0 hx0A0), if_pos hx0F] at hnd
            change ctx.need x0 = ctx.d2 x0 - 6 at hnd; omega
          by_cases hx0_d4 : ctx.d4 x0 = 0
          · -- d4 x0 = 0 => ALL 3 vertices of B6 have d4 = 1 => heavy_a_le1_F_lb gives F >= 4, contradicting |F| = 3!
            have hB6_d4 : ∀ v ∈ B6, ctx.d4 v = 1 := fun v hv => by
              by_contra hne1
              have hd40 : ctx.d4 v = 0 := by have := ctx.P_q_le3 (hB6_subP hv); omega
              have hne : v ≠ x0 := fun h => hx0nB6 (h ▸ hv)
              have hsub2 : ({v, x0} : Finset (Fin 13)) ⊆ ctx.P.filter fun x => ctx.d4 x = 0 :=
                insert_subset (mem_filter.mpr ⟨hB6_subP hv, hd40⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨ctx.hAsub c0 hx0A0, hx0_d4⟩))
              have := card_le_card hsub2; rw [card_pair hne] at this; omega
            have hB6_W1_3 : (B6.filter fun v => ctx.d4 v = 1).card = 3 := by rw [filter_true_of_mem hB6_d4, hB6_3]
            have hF4 := (ctx.heavy_a_le1_F_lb hB6_subP hB6_disjF hB6_notSL).2 haH1 (by omega)
            have hF3 : ctx.F.card = 3 := by rw [hF_eq, card_sdiff_of_subset hB6_subP, hP6eq, hB6_3]
            omega
          · -- d4 x0 = 1 => d2 x0 = 9, d3 x0 = 0, need x0 = 3 => |Light \ UL| = 2, |UL| = 2, ∑_{Heavy} |A| = 1!
            have hx0_d4_1 : ctx.d4 x0 = 1 := by have := ctx.P_q_le3 (ctx.hAsub c0 hx0A0); omega
            have hx0_d3_0 : ctx.d3 x0 = 0 := by have := ctx.deg12 x0; omega
            have hLout2 : (ctx.Light \ UL).card = 2 := by
              have hnd := ctx.hneed_def x0; rw [if_pos (ctx.hAsub c0 hx0A0), if_pos hx0F] at hnd
              change ctx.need x0 = ctx.d2 x0 - 6 at hnd; have := ctx.deg12 x0; omega
            have hUL2 : UL.card = 2 := by rw [card_sdiff_of_subset hUL_sub, hL4] at hLout2; omega
            have hHA_eq1 : ∑ c ∈ ctx.Heavy, (ctx.A c).card = 1 := by
              have hpos : 1 ≤ (ctx.A cH6).card := card_pos.mpr hAH6_ne
              have hle : (ctx.A cH6).card ≤ ∑ c ∈ ctx.Heavy, (ctx.A c).card :=
                single_le_sum (f := fun c => (ctx.A c).card) (fun _ _ => Nat.zero_le _) hcH6_H
              omega
            have h2w6 := ctx.heavy3_two_w6_of_a1 hH3 haH1
            obtain ⟨cH6', hcH6', hne'⟩ := exists_mem_ne (by omega : 1 < (ctx.Heavy.filter fun c => ctx.w c = 6).card) cH6
            have hAH6'_0 : ctx.A cH6' = ∅ := by
              rw [← card_eq_zero]
              have hsub : ({cH6, cH6'} : Finset (Fin 7)) ⊆ ctx.Heavy :=
                insert_subset hcH6_H (singleton_subset_iff.mpr (mem_filter.mp hcH6').1)
              have hle := sum_le_sum_of_subset (f := fun c => (ctx.A c).card) hsub
              rw [sum_pair hne'.symm] at hle
              have hpos : 1 ≤ (ctx.A cH6).card := card_pos.mpr hAH6_ne
              omega
            exact ctx.no_d3_0_of_empty_w6 hx0A0 (by omega) (mem_filter.mp hcH6').2 hAH6'_0 hx0_d3_0 (by omega)
      · -- a_H >= 2 => sumW <= 50 forces a_H = 2, |U| = 2, sumW = 50, |UH| = 0, |UL| = 2, |Light \ UL| = 2, A cH = empty for ALL Heavy!
        have haH2 : ∑ c ∈ ctx.Heavy, ctx.a c = 2 := by omega
        have hU2 : U.card = 2 := by omega
        have hLout_le2 : (ctx.Light \ UL).card ≤ 2 := by
          have haL3 : ∑ c ∈ ctx.Light, ctx.a c = 3 := by
            have ha_sp : ∑ c ∈ ctx.Light, ctx.a c + ∑ c ∈ ctx.Heavy, ctx.a c = 5 := by rw [← sum_union hdLH, huLH]; exact ctx.hsum_a
            omega
          have hsub : insert c0 (ctx.Light \ UL) ⊆ ctx.Light :=
            insert_subset hc0L sdiff_subset
          have hc0_n : c0 ∉ ctx.Light \ UL := fun h => (mem_sdiff.mp h).2 (mem_inter.mpr ⟨hc0U, hc0L⟩)
          have hge : 1 + (ctx.Light \ UL).card ≤ ∑ c ∈ ctx.Light, ctx.a c := by
            calc 1 + (ctx.Light \ UL).card = (insert c0 (ctx.Light \ UL)).card := by rw [card_insert_of_notMem hc0_n]; omega
              _ = ∑ _c ∈ insert c0 (ctx.Light \ UL), 1 := by simp
              _ ≤ ∑ c ∈ insert c0 (ctx.Light \ UL), ctx.a c := sum_le_sum fun c hc => by
                  rcases mem_insert.mp hc with hEq | hc'
                  · rw [hEq]; have := ctx.hw_ab c0; omega
                  · have := (hLout_eq c hc').2.1; have := ctx.hw_ab c; omega
              _ ≤ _ := sum_le_sum_of_subset hsub
          omega
        have hUL2 : UL.card = 2 := by rw [card_sdiff_of_subset hUL_sub, hL4] at hLout_le2; omega
        have hLout2 : (ctx.Light \ UL).card = 2 := by rw [card_sdiff_of_subset hUL_sub, hL4, hUL2]
        have hHA0 : ∑ c ∈ ctx.Heavy, (ctx.A c).card = 0 := by omega
        have hH_empty : ∀ cH ∈ ctx.Heavy, ctx.A cH = ∅ := fun cH hcH => by
          rw [← card_eq_zero]; have := single_le_sum (f := fun c => (ctx.A c).card) (fun _ _ => Nat.zero_le _) hcH; omega
        obtain ⟨cH6, hcH6⟩ := card_pos.mp (ctx.heavy3_one_w6_of_a2 hH3 haH2)
        obtain ⟨c1, hc1UL, hne10⟩ := exists_mem_ne (by omega : 1 < UL.card) c0
        have hc1U := (mem_inter.mp hc1UL).1; have hc1L := (mem_inter.mp hc1UL).2
        have hw1_3 : ctx.w c1 = 3 := by
          have haL3 : ∑ c ∈ ctx.Light, ctx.a c = 3 := by
            have ha_sp : ∑ c ∈ ctx.Light, ctx.a c + ∑ c ∈ ctx.Heavy, ctx.a c = 5 := by rw [← sum_union hdLH, huLH]; exact ctx.hsum_a
            omega
          have hsp := add_sum_erase ctx.Light ctx.a hc1L
          have hsub : insert c0 (ctx.Light \ UL) ⊆ ctx.Light.erase c1 :=
            insert_subset (mem_erase.mpr ⟨hne10.symm, hc0L⟩)
              (fun c hc => mem_erase.mpr ⟨fun h => (mem_sdiff.mp hc).2 (h ▸ hc1UL), (mem_sdiff.mp hc).1⟩)
          have hc0_n : c0 ∉ ctx.Light \ UL := fun h => (mem_sdiff.mp h).2 (mem_inter.mpr ⟨hc0U, hc0L⟩)
          have hge3 : 3 ≤ ∑ c ∈ ctx.Light.erase c1, ctx.a c := by
            calc 3 = (insert c0 (ctx.Light \ UL)).card := by rw [card_insert_of_notMem hc0_n, hLout2]
              _ = ∑ _c ∈ insert c0 (ctx.Light \ UL), 1 := by simp
              _ ≤ ∑ c ∈ insert c0 (ctx.Light \ UL), ctx.a c := sum_le_sum fun c hc => by
                  rcases mem_insert.mp hc with hEq | hc'
                  · rw [hEq]; have := ctx.hw_ab c0; omega
                  · have := (hLout_eq c hc').2.1; have := ctx.hw_ab c; omega
              _ ≤ _ := sum_le_sum_of_subset hsub
          have ha1_0 : ctx.a c1 = 0 := by omega
          have := ctx.hw_ge3 c1; have := ctx.hw_ab c1; have := (mem_filter.mp hc1L).2; omega
        have hW1_8 : 8 ≤ ctx.W c1 := hall8L c1 hc1UL
        have hA1_5 : 5 ≤ (ctx.A c1).card := by dsimp only [W] at hW1_8; omega
        by_cases hx0_d4 : ctx.d4 x0 = 1
        · -- x0 ∈ A c0 has need x0 >= 3 (in c0 + both Light \ UL), d4 x0 = 1 => d2 x0 = 9, d3 x0 = 0 => no_d3_0_of_empty_w6!
          have hx0_need : 3 ≤ ctx.need x0 := by
            rw [← ctx.hAdeg x0 (ctx.hAsub c0 hx0A0)]
            have hsub : insert c0 (ctx.Light \ UL) ⊆ univ.filter fun c : Fin 7 => x0 ∈ ctx.A c :=
              insert_subset (mem_filter.mpr ⟨mem_univ c0, hx0A0⟩)
                (fun cL hcL => mem_filter.mpr ⟨mem_univ cL, (hLout_eq cL hcL).1.symm ▸ hx0_PB6⟩)
            have hc0_n : c0 ∉ ctx.Light \ UL := fun h => (mem_sdiff.mp h).2 (mem_inter.mpr ⟨hc0U, hc0L⟩)
            have := card_le_card hsub; rw [card_insert_of_notMem hc0_n, hLout2] at this; exact this
          have hx0_d2_9 : 9 ≤ ctx.d2 x0 := by
            have hnd := ctx.hneed_def x0; rw [if_pos (ctx.hAsub c0 hx0A0)] at hnd
            change ctx.need x0 = if x0 ∈ ctx.F then ctx.d2 x0 - 6 else ctx.d2 x0 - 5 at hnd
            have h12 := ctx.deg12 x0; split_ifs at hnd <;> omega
          have hx0_d3_0 : ctx.d3 x0 = 0 := by have := ctx.deg12 x0; omega
          exact ctx.no_d3_0_of_empty_w6 hx0A0 (by omega) (mem_filter.mp hcH6).2
            (hH_empty cH6 (mem_filter.mp hcH6).1) hx0_d3_0 (by omega)
        · -- d4 x0 = 0 => EVERY y in (P \ B6).erase x0 (2 vertices!) has d4 y = 1!
          have hx0_d4_0 : ctx.d4 x0 = 0 := by have := ctx.P_q_le3 (ctx.hAsub c0 hx0A0); omega
          have h2y : 2 ≤ ((ctx.P \ B6).erase x0).card := by
            rw [card_erase_of_mem hx0_PB6, card_sdiff_of_subset hB6_subP, hP6eq, hB6_3]
          have hinter_ne : (((ctx.P \ B6).erase x0) ∩ ctx.A c1).Nonempty := by
            have := card_union_add_card_inter ((ctx.P \ B6).erase x0) (ctx.A c1)
            have := card_le_card (union_subset ((erase_subset x0 (ctx.P \ B6)).trans sdiff_subset) (ctx.hAsub c1))
            exact card_pos.mp (by omega)
          obtain ⟨y, hy⟩ := hinter_ne
          have hy_er := (mem_inter.mp hy).1; have hyA1 := (mem_inter.mp hy).2
          have hy_PB6 := mem_of_mem_erase hy_er; have hy_ne := (mem_erase.mp hy_er).1
          have hy_d4_1 : ctx.d4 y = 1 := by
            by_contra hne1
            have hd40 : ctx.d4 y = 0 := by have := ctx.P_q_le3 (ctx.hAsub c1 hyA1); omega
            have hsub2 : ({y, x0} : Finset (Fin 13)) ⊆ ctx.P.filter fun x => ctx.d4 x = 0 :=
              insert_subset (mem_filter.mpr ⟨ctx.hAsub c1 hyA1, hd40⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨ctx.hAsub c0 hx0A0, hx0_d4_0⟩))
            have := card_le_card hsub2; rw [card_pair hy_ne] at this; omega
          have hy_need3 : 3 ≤ ctx.need y := by
            rw [← ctx.hAdeg y (ctx.hAsub c1 hyA1)]
            have hsub : insert c1 (ctx.Light \ UL) ⊆ univ.filter fun c : Fin 7 => y ∈ ctx.A c :=
              insert_subset (mem_filter.mpr ⟨mem_univ c1, hyA1⟩)
                (fun cL hcL => mem_filter.mpr ⟨mem_univ cL, (hLout_eq cL hcL).1.symm ▸ hy_PB6⟩)
            have hc1_n : c1 ∉ ctx.Light \ UL := fun h => (mem_sdiff.mp h).2 hc1UL
            have := card_le_card hsub; rw [card_insert_of_notMem hc1_n, hLout2] at this; exact this
          have hy_d2_9 : 9 ≤ ctx.d2 y := by
            have hnd := ctx.hneed_def y; rw [if_pos (ctx.hAsub c1 hyA1)] at hnd
            change ctx.need y = if y ∈ ctx.F then ctx.d2 y - 6 else ctx.d2 y - 5 at hnd
            have h12 := ctx.deg12 y; split_ifs at hnd <;> omega
          have hy_d3_0 : ctx.d3 y = 0 := by have := ctx.deg12 y; omega
          exact ctx.no_d3_0_of_empty_w6 hyA1 hW1_8 (mem_filter.mp hcH6).2
            (hH_empty cH6 (mem_filter.mp hcH6).1) hy_d3_0 (by omega)
    · -- MODE 2: ∀ v ∈ A c0, [v ∈ F] + Hbonus v c0 + saved U v <= 1!
      have hsav_le_diff : ∑ v ∈ ctx.A c0, ctx.saved U v ≤ (ctx.A c0 \ ctx.F).card := by
        have h1 : ∀ v ∈ ctx.A c0, ctx.saved U v ≤ if v ∈ ctx.F then 0 else 1 := fun v hv => by
          have := hMode2 v hv; split_ifs at this ⊢ <;> omega
        calc ∑ v ∈ ctx.A c0, ctx.saved U v ≤ ∑ v ∈ ctx.A c0, (if v ∈ ctx.F then 0 else 1) := sum_le_sum h1
          _ = (ctx.A c0 \ ctx.F).card := by
              rw [sum_ite, sum_const_zero, zero_add, sum_const, smul_eq_mul, mul_one]; congr 1; ext v; simp [mem_sdiff]
      by_cases hP5eq : ctx.P.card = 5
      · -- P = 5: |A c0| ∈ {4, 5}, |A c0 ∩ F| >= |A c0| + 2 - 5 >= |A c0| - 3 => |A c0 \ F| <= 3!
        have hdiff_le3 : (ctx.A c0 \ ctx.F).card ≤ 3 := by
          have := card_union_add_card_inter (ctx.A c0) ctx.F
          have := card_le_card (union_subset (ctx.hAsub c0) ctx.hFsub)
          have := card_sdiff_add_card_inter (ctx.A c0) ctx.F; omega
        have hLout1 : (ctx.Light \ UL).card = 1 := by
          rw [hP5eq] at hsum_saved_lb
          have : 2 * (ctx.Light \ UL).card ≤ 3 := by
            have hle : 2 ≤ 3 + (ctx.A c0).card - 5 := by omega
            have hmul : (ctx.Light \ UL).card * 2 ≤ (ctx.Light \ UL).card * (3 + (ctx.A c0).card - 5) :=
              Nat.mul_le_mul_left _ hle
            omega
          omega
        have hUL3 : UL.card = 3 := by rw [card_sdiff_of_subset hUL_sub, hL4] at hLout1; omega
        have hex_empty_w6 : ∃ cH6 ∈ ctx.Heavy, ctx.w cH6 = 6 ∧ ctx.A cH6 = ∅ := by
          by_cases haH1 : ∑ c ∈ ctx.Heavy, ctx.a c = 1
          · have h2w6 := ctx.heavy3_two_w6_of_a1 hH3 haH1
            have hHA_le1 : ∑ c ∈ ctx.Heavy, (ctx.A c).card ≤ 1 := by omega
            by_contra hall; push Not at hall
            have hge2 : 2 ≤ ∑ c ∈ ctx.Heavy, (ctx.A c).card := by
              calc 2 = (ctx.Heavy.filter fun c => ctx.w c = 6).card := h2w6.symm
                _ = ∑ _c ∈ ctx.Heavy.filter (fun c => ctx.w c = 6), 1 := by simp
                _ ≤ ∑ c ∈ ctx.Heavy.filter (fun c => ctx.w c = 6), (ctx.A c).card := sum_le_sum fun c hc =>
                    card_pos.mpr (hall c (mem_filter.mp hc).1 (mem_filter.mp hc).2)
                _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)
            omega
          · have haH2 : ∑ c ∈ ctx.Heavy, ctx.a c = 2 := by omega
            have hHA0 : ∑ c ∈ ctx.Heavy, (ctx.A c).card = 0 := by omega
            obtain ⟨cH6, hcH6⟩ := card_pos.mp (ctx.heavy3_one_w6_of_a2 hH3 haH2)
            exact ⟨cH6, (mem_filter.mp hcH6).1, (mem_filter.mp hcH6).2, by
              rw [← card_eq_zero]; have := single_le_sum (f := fun c => (ctx.A c).card) (fun _ _ => Nat.zero_le _) (mem_filter.mp hcH6).1; omega⟩
        obtain ⟨cH6, hcH6_H, hwH6, hAH6_0⟩ := hex_empty_w6
        have hA0_W1_nd2 : ∀ v ∈ ctx.A c0, ctx.d4 v = 1 → ctx.need v ≤ 2 := fun v hvA hd41 => by
          by_contra h3
          have hd2_9 : 9 ≤ ctx.d2 v := by
            have hnd := ctx.hneed_def v; rw [if_pos (ctx.hAsub c0 hvA)] at hnd
            change ctx.need v = if v ∈ ctx.F then ctx.d2 v - 6 else ctx.d2 v - 5 at hnd
            have h12 := ctx.deg12 v; split_ifs at hnd <;> omega
          have hd3_0 : ctx.d3 v = 0 := by have := ctx.deg12 v; omega
          exact ctx.no_d3_0_of_empty_w6 hvA (by omega) hwH6 hAH6_0 hd3_0 (by omega)
        have hW0_le2 : (ctx.P.filter fun v => ctx.d4 v = 0).card ≤ 2 := by omega
        by_cases hUH0 : UH.card = 0
        · -- |UH| = 0 => |U| = 3, sumW >= 50 (∑_P need >= 15); every v in P \ A c0 (<= 1 vertex) has need v <= 3 (only 2 other UL + 1 Lout)!
          have hA0_W0_nd3 : ∀ v ∈ ctx.A c0, ctx.d4 v = 0 → ctx.need v ≤ 3 := fun v hvA hd40 => by
            have hps := ctx.pastA_add_saved hc0U hvA
            have hp_le : ctx.pastA U c0 v ≤ 2 := by
              have hsub : U.filter (fun c' => c' ≠ c0 ∧ v ∈ ctx.A c') ⊆ U.erase c0 := fun c hc =>
                mem_erase.mpr ⟨(mem_filter.mp hc).2.1, (mem_filter.mp hc).1⟩
              have := card_le_card hsub; rw [card_erase_of_mem hc0U] at this; dsimp only [pastA]; omega
            have hm2 := hMode2 v hvA
            have h12 := ctx.deg12 v
            have hnd := ctx.hneed_def v; rw [if_pos (ctx.hAsub c0 hvA)] at hnd
            change ctx.need v = if v ∈ ctx.F then ctx.d2 v - 6 else ctx.d2 v - 5 at hnd
            split_ifs at hnd hm2 <;> omega
          have hsumA0_le : ∑ v ∈ ctx.A c0, ctx.need v ≤ 2 * (ctx.A c0).card + 2 := by
            have hu : (ctx.A c0 |>.filter fun v => ctx.d4 v = 1) ∪ (ctx.A c0 |>.filter fun v => ctx.d4 v = 0) = ctx.A c0 := by
              ext v; simp only [mem_union, mem_filter]; constructor
              · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
              · intro hv; have := ctx.P_q_le3 (ctx.hAsub c0 hv); by_cases h0 : ctx.d4 v = 0; exact Or.inr ⟨hv, h0⟩; exact Or.inl ⟨hv, by omega⟩
            have hd : Disjoint (ctx.A c0 |>.filter fun v => ctx.d4 v = 1) (ctx.A c0 |>.filter fun v => ctx.d4 v = 0) :=
              disjoint_left.mpr fun v h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
            have hsp : ∑ v ∈ ctx.A c0, ctx.need v =
                ∑ v ∈ ctx.A c0 |>.filter (fun v => ctx.d4 v = 1), ctx.need v +
                ∑ v ∈ ctx.A c0 |>.filter (fun v => ctx.d4 v = 0), ctx.need v := by conv_lhs => rw [← hu]; exact sum_union hd
            have h1 : ∑ v ∈ ctx.A c0 |>.filter (fun v => ctx.d4 v = 1), ctx.need v ≤ 2 * (ctx.A c0 |>.filter fun v => ctx.d4 v = 1).card := by
              calc _ ≤ ∑ _v ∈ ctx.A c0 |>.filter (fun v => ctx.d4 v = 1), 2 := sum_le_sum fun v hv => hA0_W1_nd2 v (mem_filter.mp hv).1 (mem_filter.mp hv).2
                _ = _ := by simp [mul_comm]
            have h0 : ∑ v ∈ ctx.A c0 |>.filter (fun v => ctx.d4 v = 0), ctx.need v ≤ 3 * (ctx.A c0 |>.filter fun v => ctx.d4 v = 0).card := by
              calc _ ≤ ∑ _v ∈ ctx.A c0 |>.filter (fun v => ctx.d4 v = 0), 3 := sum_le_sum fun v hv => hA0_W0_nd3 v (mem_filter.mp hv).1 (mem_filter.mp hv).2
                _ = _ := by simp [mul_comm]
            have hcs := card_union_of_disjoint hd; rw [hu] at hcs
            have hleW0 : (ctx.A c0 |>.filter fun v => ctx.d4 v = 0).card ≤ 2 :=
              (card_le_card fun v hv => mem_filter.mpr ⟨ctx.hAsub c0 (mem_filter.mp hv).1, (mem_filter.mp hv).2⟩).trans hW0_le2
            omega
          by_cases hA0_5 : (ctx.A c0).card = 5
          · have hA0_eqP : ctx.A c0 = ctx.P := eq_of_subset_of_card_le (ctx.hAsub c0) (by omega)
            have hsw := ctx.sumW_eq_need; rw [← hA0_eqP] at hsw; omega
          · have hA0_4 : (ctx.A c0).card = 4 := by omega
            have hPA0_1 : (ctx.P \ ctx.A c0).card = 1 := by rw [card_sdiff_of_subset (ctx.hAsub c0), hP5eq, hA0_4]
            obtain ⟨z, hzeq⟩ := card_eq_one.mp hPA0_1
            have hz_m : z ∈ ctx.P \ ctx.A c0 := hzeq ▸ mem_singleton_self z
            have hzP := (mem_sdiff.mp hz_m).1; have hznA0 := (mem_sdiff.mp hz_m).2
            have hz_nd4 : ctx.need z ≤ 4 := by
              have hHA_le1 : ∑ c ∈ ctx.Heavy, (ctx.A c).card ≤ 1 := by omega
              have hH_z : (ctx.Heavy.filter fun c => z ∈ ctx.A c).card ≤ 1 := by
                calc _ = ∑ _c ∈ ctx.Heavy.filter (fun c => z ∈ ctx.A c), 1 := by simp
                  _ ≤ ∑ c ∈ ctx.Heavy.filter (fun c => z ∈ ctx.A c), (ctx.A c).card :=
                      sum_le_sum fun c hc => card_pos.mpr ⟨z, (mem_filter.mp hc).2⟩
                  _ ≤ ∑ c ∈ ctx.Heavy, (ctx.A c).card := sum_le_sum_of_subset (filter_subset _ _)
                  _ ≤ 1 := hHA_le1
              have hL_z : (ctx.Light.filter fun c => z ∈ ctx.A c).card ≤ 3 := by
                have hsub : ctx.Light.filter (fun c => z ∈ ctx.A c) ⊆ ctx.Light.erase c0 := fun c hc =>
                  mem_erase.mpr ⟨fun h => hznA0 (h ▸ (mem_filter.mp hc).2), (mem_filter.mp hc).1⟩
                have := card_le_card hsub; rw [card_erase_of_mem hc0L, hL4] at this; exact this
              have hsp : (univ.filter fun c : Fin 7 => z ∈ ctx.A c).card =
                  (ctx.Light.filter fun c => z ∈ ctx.A c).card + (ctx.Heavy.filter fun c => z ∈ ctx.A c).card := by
                have hu : (ctx.Light.filter fun c => z ∈ ctx.A c) ∪ (ctx.Heavy.filter fun c => z ∈ ctx.A c) =
                    univ.filter fun c : Fin 7 => z ∈ ctx.A c := by
                  ext c; simp only [mem_union, mem_filter, mem_univ, true_and]; constructor
                  · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
                  · intro h; rcases ctx.hw_split c with h4 | h6
                    · exact Or.inl ⟨mem_filter.mpr ⟨mem_univ c, h4⟩, h⟩
                    · exact Or.inr ⟨mem_filter.mpr ⟨mem_univ c, h6⟩, h⟩
                have hd : Disjoint (ctx.Light.filter fun c => z ∈ ctx.A c) (ctx.Heavy.filter fun c => z ∈ ctx.A c) :=
                  hdLH.mono (filter_subset _ _) (filter_subset _ _)
                rw [← card_union_of_disjoint hd, hu]
              rw [← ctx.hAdeg z hzP]; omega
            have hsumP_le14 : ∑ v ∈ ctx.P, ctx.need v ≤ 14 := by
              have hsp := (sum_sdiff (f := ctx.need) (ctx.hAsub c0)).symm
              rw [hzeq, sum_singleton] at hsp; omega
            have hsw := ctx.sumW_eq_need; omega
        · -- |UH| = 1 => a_H = 1, sumW = 51, ∑_H |A| = 1!
          have haH1 : ∑ c ∈ ctx.Heavy, ctx.a c = 1 := by omega
          have hUH1 : UH.card = 1 := by omega
          have hHA_1 : ∑ c ∈ ctx.Heavy, (ctx.A c).card = 1 := by omega
          obtain ⟨cH1, hcH1eq⟩ := card_eq_one.mp hUH1
          have hcH1_m : cH1 ∈ UH := hcH1eq ▸ mem_singleton_self cH1
          have hcH1_U : cH1 ∈ U := (mem_inter.mp hcH1_m).1
          have hcH1_H : cH1 ∈ ctx.Heavy := (mem_inter.mp hcH1_m).2
          have hA1_1 : (ctx.A cH1).card = 1 := by
            have hpos : 1 ≤ (ctx.A cH1).card := card_pos.mpr (mem_filter.mp (hUsub hcH1_U)).2
            have hle := single_le_sum (f := fun c => (ctx.A c).card) (fun _ _ => Nat.zero_le _) hcH1_H; omega
          by_cases hwH1_6 : ctx.w cH1 = 6
          · -- W cH1 = 7! So A cH1 = {v_h} with saved U v_h = 0, v_h notin F!
            have hWH1_7 : ctx.W cH1 = 7 := by dsimp only [W]; omega
            obtain ⟨vh, hvheq⟩ := card_eq_one.mp hA1_1
            have hvhA : vh ∈ ctx.A cH1 := hvheq ▸ mem_singleton_self vh
            have hst_h := ctx.stuck_W7_char hcH1_U hWH1_7 (hno cH1 hcH1_U) vh hvhA
            have hA0_W0_nd3 : ∀ v ∈ ctx.A c0, ctx.d4 v = 0 → ctx.need v ≤ 3 := fun v hvA hd40 => by
              have hps := ctx.pastA_add_saved hc0U hvA
              have hm2 := hMode2 v hvA; have h12 := ctx.deg12 v
              have hnd := ctx.hneed_def v; rw [if_pos (ctx.hAsub c0 hvA)] at hnd
              change ctx.need v = if v ∈ ctx.F then ctx.d2 v - 6 else ctx.d2 v - 5 at hnd
              by_cases hveq : v = vh
              · subst hveq
                have hp3 : ctx.pastA U c0 v ≤ 3 := by
                  have hsub : U.filter (fun c' => c' ≠ c0 ∧ v ∈ ctx.A c') ⊆ U.erase c0 := fun c hc =>
                    mem_erase.mpr ⟨(mem_filter.mp hc).2.1, (mem_filter.mp hc).1⟩
                  have := card_le_card hsub; rw [card_erase_of_mem hc0U] at this; dsimp only [pastA]; omega
                rw [if_neg hst_h.2.1] at hnd; omega
              · have hp2 : ctx.pastA U c0 v ≤ 2 := by
                  have hsub : U.filter (fun c' => c' ≠ c0 ∧ v ∈ ctx.A c') ⊆ (U.erase c0).erase cH1 := fun c hc =>
                    mem_erase.mpr ⟨fun h => hveq (mem_singleton.mp (hvheq ▸ (h ▸ (mem_filter.mp hc).2.2))),
                      mem_erase.mpr ⟨(mem_filter.mp hc).2.1, (mem_filter.mp hc).1⟩⟩
                  have hneH0 : cH1 ≠ c0 := fun h => disjoint_left.mp hdLH hc0L (h ▸ hcH1_H)
                  have := card_le_card hsub; rw [card_erase_of_mem (mem_erase.mpr ⟨hneH0, hcH1_U⟩), card_erase_of_mem hc0U] at this; dsimp only [pastA]; omega
                split_ifs at hnd hm2 <;> omega
            have hsumA0_le : ∑ v ∈ ctx.A c0, ctx.need v ≤ 2 * (ctx.A c0).card + 2 := by
              have hu : (ctx.A c0 |>.filter fun v => ctx.d4 v = 1) ∪ (ctx.A c0 |>.filter fun v => ctx.d4 v = 0) = ctx.A c0 := by
                ext v; simp only [mem_union, mem_filter]; constructor
                · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
                · intro hv; have := ctx.P_q_le3 (ctx.hAsub c0 hv); by_cases h0 : ctx.d4 v = 0; exact Or.inr ⟨hv, h0⟩; exact Or.inl ⟨hv, by omega⟩
              have hd : Disjoint (ctx.A c0 |>.filter fun v => ctx.d4 v = 1) (ctx.A c0 |>.filter fun v => ctx.d4 v = 0) :=
                disjoint_left.mpr fun v h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
              have hsp : ∑ v ∈ ctx.A c0, ctx.need v =
                  ∑ v ∈ ctx.A c0 |>.filter (fun v => ctx.d4 v = 1), ctx.need v +
                  ∑ v ∈ ctx.A c0 |>.filter (fun v => ctx.d4 v = 0), ctx.need v := by conv_lhs => rw [← hu]; exact sum_union hd
              have h1 : ∑ v ∈ ctx.A c0 |>.filter (fun v => ctx.d4 v = 1), ctx.need v ≤ 2 * (ctx.A c0 |>.filter fun v => ctx.d4 v = 1).card := by
                calc _ ≤ ∑ _v ∈ ctx.A c0 |>.filter (fun v => ctx.d4 v = 1), 2 := sum_le_sum fun v hv => hA0_W1_nd2 v (mem_filter.mp hv).1 (mem_filter.mp hv).2
                  _ = _ := by simp [mul_comm]
              have h0 : ∑ v ∈ ctx.A c0 |>.filter (fun v => ctx.d4 v = 0), ctx.need v ≤ 3 * (ctx.A c0 |>.filter fun v => ctx.d4 v = 0).card := by
                calc _ ≤ ∑ _v ∈ ctx.A c0 |>.filter (fun v => ctx.d4 v = 0), 3 := sum_le_sum fun v hv => hA0_W0_nd3 v (mem_filter.mp hv).1 (mem_filter.mp hv).2
                  _ = _ := by simp [mul_comm]
              have hcs := card_union_of_disjoint hd; rw [hu] at hcs
              have hleW0 : (ctx.A c0 |>.filter fun v => ctx.d4 v = 0).card ≤ 2 :=
                (card_le_card fun v hv => mem_filter.mpr ⟨ctx.hAsub c0 (mem_filter.mp hv).1, (mem_filter.mp hv).2⟩).trans hW0_le2
              omega
            by_cases hA0_5 : (ctx.A c0).card = 5
            · have hA0_eqP : ctx.A c0 = ctx.P := eq_of_subset_of_card_le (ctx.hAsub c0) (by omega)
              have hsw := ctx.sumW_eq_need; rw [← hA0_eqP] at hsw; omega
            · have hA0_4 : (ctx.A c0).card = 4 := by omega
              have hPA0_1 : (ctx.P \ ctx.A c0).card = 1 := by rw [card_sdiff_of_subset (ctx.hAsub c0), hP5eq, hA0_4]
              obtain ⟨z, hzeq⟩ := card_eq_one.mp hPA0_1
              have hz_m : z ∈ ctx.P \ ctx.A c0 := hzeq ▸ mem_singleton_self z
              have hzP := (mem_sdiff.mp hz_m).1; have hznA0 := (mem_sdiff.mp hz_m).2
              have hz_nd3 : ctx.need z ≤ 3 := by
                rw [← ctx.hAdeg z hzP]
                by_cases hze : z = vh
                · subst hze
                  have hsub : univ.filter (fun c : Fin 7 => z ∈ ctx.A c) ⊆ U.erase c0 := fun c hc => by
                    have hzA := (mem_filter.mp hc).2
                    have hcU : c ∈ U := by
                      by_contra hnU; have : 1 ≤ ctx.saved U z := card_pos.mpr ⟨c, mem_filter.mpr ⟨mem_univ c, hnU, hzA⟩⟩; omega
                    exact mem_erase.mpr ⟨fun h => hznA0 (h ▸ hzA), hcU⟩
                  have := card_le_card hsub; rw [card_erase_of_mem hc0U] at this; omega
                · have hsub : univ.filter (fun c : Fin 7 => z ∈ ctx.A c) ⊆ ctx.Light.erase c0 := fun c hc => by
                    have hzA := (mem_filter.mp hc).2
                    rcases ctx.hw_split c with h4 | h6
                    · exact mem_erase.mpr ⟨fun h => hznA0 (h ▸ hzA), mem_filter.mpr ⟨mem_univ c, h4⟩⟩
                    · exfalso
                      by_cases hEq : c = cH1
                      · exact hze (mem_singleton.mp (hvheq ▸ (hEq ▸ hzA)))
                      · have hsub2 : ({c, cH1} : Finset (Fin 7)) ⊆ ctx.Heavy :=
                          insert_subset (mem_filter.mpr ⟨mem_univ c, h6⟩) (singleton_subset_iff.mpr hcH1_H)
                        have hle := sum_le_sum_of_subset (f := fun x => (ctx.A x).card) hsub2
                        rw [sum_pair hEq] at hle; have := card_pos.mpr ⟨z, hzA⟩; omega
                  have := card_le_card hsub; rw [card_erase_of_mem hc0L, hL4] at this; exact this
              have hsumP_le13 : ∑ v ∈ ctx.P, ctx.need v ≤ 13 := by
                have hsp := (sum_sdiff (f := ctx.need) (ctx.hAsub c0)).symm
                rw [hzeq, sum_singleton] at hsp; omega
              have hsw := ctx.sumW_eq_need; omega
          · exact ctx.no_two_empty_w6_of_A3 (c0 := c0) hH3 haH1 hP4 (by omega) (by omega) fun cH hcH hw6 => by
              have hne : cH ≠ cH1 := fun h => hwH1_6 (h ▸ hw6)
              rw [← card_eq_zero]
              have hsub : ({cH, cH1} : Finset (Fin 7)) ⊆ ctx.Heavy := insert_subset hcH (singleton_subset_iff.mpr hcH1_H)
              have hle := sum_le_sum_of_subset (f := fun c => (ctx.A c).card) hsub
              rw [sum_pair hne] at hle; omega
      · have hP6eq : ctx.P.card = 6 := by omega
        have h50 := ctx.sumW_P6 hP6eq
        have hW0_le1 : (ctx.P.filter fun v => ctx.d4 v = 0).card ≤ 1 := by omega
        by_cases hUL_ge2 : 2 ≤ UL.card
        · -- UL.card >= 2 => 46 + a_H + 2 + ∑_H |A| <= 50 => a_H + ∑_H |A| <= 2 => ALWAYS ∃ empty w=6 Heavy!
          have hex_empty_w6 : ∃ cH6 ∈ ctx.Heavy, ctx.w cH6 = 6 ∧ ctx.A cH6 = ∅ := by
            by_cases haH1 : ∑ c ∈ ctx.Heavy, ctx.a c = 1
            · have h2w6 := ctx.heavy3_two_w6_of_a1 hH3 haH1
              have hHA_le1 : ∑ c ∈ ctx.Heavy, (ctx.A c).card ≤ 1 := by omega
              obtain ⟨c1, hc1, c2, hc2, hne12⟩ := one_lt_card.mp (by omega : 1 < (ctx.Heavy.filter fun c => ctx.w c = 6).card)
              by_cases hE1 : ctx.A c1 = ∅
              · exact ⟨c1, (mem_filter.mp hc1).1, (mem_filter.mp hc1).2, hE1⟩
              · have hE2 : ctx.A c2 = ∅ := by
                  rw [← card_eq_zero]
                  have hsub12 : ({c1, c2} : Finset (Fin 7)) ⊆ ctx.Heavy := insert_subset (mem_filter.mp hc1).1 (singleton_subset_iff.mpr (mem_filter.mp hc2).1)
                  have hle := sum_le_sum_of_subset (f := fun c => (ctx.A c).card) hsub12
                  rw [sum_pair hne12] at hle; have := card_pos.mpr (nonempty_iff_ne_empty.mpr hE1); omega
                exact ⟨c2, (mem_filter.mp hc2).1, (mem_filter.mp hc2).2, hE2⟩
            · have haH2 : ∑ c ∈ ctx.Heavy, ctx.a c = 2 := by omega
              have hHA0 : ∑ c ∈ ctx.Heavy, (ctx.A c).card = 0 := by omega
              obtain ⟨cH6, hcH6⟩ := card_pos.mp (ctx.heavy3_one_w6_of_a2 hH3 haH2)
              have hE : ctx.A cH6 = ∅ := by
                rw [← card_eq_zero]; have := single_le_sum (f := fun c => (ctx.A c).card) (fun _ _ => Nat.zero_le _) (mem_filter.mp hcH6).1; omega
              exact ⟨cH6, (mem_filter.mp hcH6).1, (mem_filter.mp hcH6).2, hE⟩
          obtain ⟨cH6, hcH6_H, hwH6, hAH6_0⟩ := hex_empty_w6
          have hA0_W1_nd2 : ∀ v ∈ ctx.A c0, ctx.d4 v = 1 → ctx.need v ≤ 2 := fun v hvA hd41 => by
            by_contra h3
            have hd2_9 : 9 ≤ ctx.d2 v := by
              have hnd := ctx.hneed_def v; rw [if_pos (ctx.hAsub c0 hvA)] at hnd
              change ctx.need v = if v ∈ ctx.F then ctx.d2 v - 6 else ctx.d2 v - 5 at hnd
              have h12 := ctx.deg12 v; split_ifs at hnd <;> omega
            have hd3_0 : ctx.d3 v = 0 := by have := ctx.deg12 v; omega
            exact ctx.no_d3_0_of_empty_w6 hvA (by omega) hwH6 hAH6_0 hd3_0 (by omega)
          have hA0_W0_nd3 : ∀ v ∈ ctx.A c0, ctx.d4 v = 0 → ctx.need v ≤ 3 := fun v hvA hd40 => by
            have hU_le3 : U.card ≤ 3 := by omega
            have hps := ctx.pastA_add_saved hc0U hvA
            have hp_le : ctx.pastA U c0 v ≤ 2 := by
              have hsub : U.filter (fun c' => c' ≠ c0 ∧ v ∈ ctx.A c') ⊆ U.erase c0 := fun c hc =>
                mem_erase.mpr ⟨(mem_filter.mp hc).2.1, (mem_filter.mp hc).1⟩
              have := card_le_card hsub; rw [card_erase_of_mem hc0U] at this; dsimp only [pastA]; omega
            have hm2 := hMode2 v hvA; have h12 := ctx.deg12 v
            have hnd := ctx.hneed_def v; rw [if_pos (ctx.hAsub c0 hvA)] at hnd
            change ctx.need v = if v ∈ ctx.F then ctx.d2 v - 6 else ctx.d2 v - 5 at hnd
            split_ifs at hnd hm2 <;> omega
          have hsumA0_le : ∑ v ∈ ctx.A c0, ctx.need v ≤ 2 * (ctx.A c0).card + 1 := by
            have hu : (ctx.A c0 |>.filter fun v => ctx.d4 v = 1) ∪ (ctx.A c0 |>.filter fun v => ctx.d4 v = 0) = ctx.A c0 := by
              ext v; simp only [mem_union, mem_filter]; constructor
              · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
              · intro hv; have := ctx.P_q_le3 (ctx.hAsub c0 hv); by_cases h0 : ctx.d4 v = 0; exact Or.inr ⟨hv, h0⟩; exact Or.inl ⟨hv, by omega⟩
            have hd : Disjoint (ctx.A c0 |>.filter fun v => ctx.d4 v = 1) (ctx.A c0 |>.filter fun v => ctx.d4 v = 0) :=
              disjoint_left.mpr fun v h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
            have hsp : ∑ v ∈ ctx.A c0, ctx.need v =
                ∑ v ∈ ctx.A c0 |>.filter (fun v => ctx.d4 v = 1), ctx.need v +
                ∑ v ∈ ctx.A c0 |>.filter (fun v => ctx.d4 v = 0), ctx.need v := by conv_lhs => rw [← hu]; exact sum_union hd
            have h1 : ∑ v ∈ ctx.A c0 |>.filter (fun v => ctx.d4 v = 1), ctx.need v ≤ 2 * (ctx.A c0 |>.filter fun v => ctx.d4 v = 1).card := by
              calc _ ≤ ∑ _v ∈ ctx.A c0 |>.filter (fun v => ctx.d4 v = 1), 2 := sum_le_sum fun v hv => hA0_W1_nd2 v (mem_filter.mp hv).1 (mem_filter.mp hv).2
                _ = _ := by simp [mul_comm]
            have h0 : ∑ v ∈ ctx.A c0 |>.filter (fun v => ctx.d4 v = 0), ctx.need v ≤ 3 * (ctx.A c0 |>.filter fun v => ctx.d4 v = 0).card := by
              calc _ ≤ ∑ _v ∈ ctx.A c0 |>.filter (fun v => ctx.d4 v = 0), 3 := sum_le_sum fun v hv => hA0_W0_nd3 v (mem_filter.mp hv).1 (mem_filter.mp hv).2
                _ = _ := by simp [mul_comm]
            have hcs := card_union_of_disjoint hd; rw [hu] at hcs
            have hleW0 : (ctx.A c0 |>.filter fun v => ctx.d4 v = 0).card ≤ 1 :=
              (card_le_card fun v hv => mem_filter.mpr ⟨ctx.hAsub c0 (mem_filter.mp hv).1, (mem_filter.mp hv).2⟩).trans hW0_le1
            omega
          by_cases hA0_5 : (ctx.A c0).card = 5
          · have hw0_3 : ctx.w c0 = 3 := by dsimp only [W] at hW0_8; omega
            have haH2_ge := haH_ge2_of_w3 hw0_3
            have hHA0 : ∑ c ∈ ctx.Heavy, (ctx.A c).card = 0 := by omega
            have hPA0_1 : (ctx.P \ ctx.A c0).card = 1 := by rw [card_sdiff_of_subset (ctx.hAsub c0), hP6eq, hA0_5]
            obtain ⟨z, hzeq⟩ := card_eq_one.mp hPA0_1
            have hz_m : z ∈ ctx.P \ ctx.A c0 := hzeq ▸ mem_singleton_self z
            have hzP := (mem_sdiff.mp hz_m).1; have hznA0 := (mem_sdiff.mp hz_m).2
            have hz_nd3 : ctx.need z ≤ 3 := by
              rw [← ctx.hAdeg z hzP]
              have hsub : univ.filter (fun c : Fin 7 => z ∈ ctx.A c) ⊆ ctx.Light.erase c0 := fun c hc => by
                have hzA := (mem_filter.mp hc).2
                rcases ctx.hw_split c with h4 | h6
                · exact mem_erase.mpr ⟨fun h => hznA0 (h ▸ hzA), mem_filter.mpr ⟨mem_univ c, h4⟩⟩
                · exfalso
                  have hpos : 1 ≤ (ctx.A c).card := card_pos.mpr ⟨z, hzA⟩
                  have hle := single_le_sum (s := ctx.Heavy) (f := fun x => (ctx.A x).card) (fun _ _ => Nat.zero_le _) (mem_filter.mpr ⟨mem_univ c, h6⟩)
                  omega
              have := card_le_card hsub; rw [card_erase_of_mem hc0L, hL4] at this; exact this
            have hsumP_le14 : ∑ v ∈ ctx.P, ctx.need v ≤ 14 := by
              have hsp := (sum_sdiff (f := ctx.need) (ctx.hAsub c0)).symm
              rw [hzeq, sum_singleton] at hsp; omega
            have hsw := ctx.sumW_eq_need; omega
          · have hA0_4 : (ctx.A c0).card = 4 := by omega
            have hno_z_W1_nd3_in_UL : ∀ c ∈ UL, ∀ z ∈ ctx.P \ ctx.A c0, z ∈ ctx.A c → ctx.d4 z = 1 → ctx.need z ≤ 2 := fun c hcUL z hz hzAc hd41 => by
              by_contra h3
              have hzP := (mem_sdiff.mp hz).1
              have hd2_9 : 9 ≤ ctx.d2 z := by
                have hnd := ctx.hneed_def z; rw [if_pos hzP] at hnd
                change ctx.need z = if z ∈ ctx.F then ctx.d2 z - 6 else ctx.d2 z - 5 at hnd
                have h12 := ctx.deg12 z; split_ifs at hnd <;> omega
              have hd3_0 : ctx.d3 z = 0 := by have := ctx.deg12 z; omega
              exact ctx.no_d3_0_of_empty_w6 hzAc (hall8L c hcUL) hwH6 hAH6_0 hd3_0 (by omega)
            obtain ⟨c1, hc1UL, hne10⟩ := exists_mem_ne (by omega : 1 < UL.card) c0
            have hc1U := (mem_inter.mp hc1UL).1; have hc1L := (mem_inter.mp hc1UL).2
            have hHA_le1 : ∑ c ∈ ctx.Heavy, (ctx.A c).card ≤ 1 := by omega
            have hPA0_2 : (ctx.P \ ctx.A c0).card = 2 := by rw [card_sdiff_of_subset (ctx.hAsub c0), hP6eq, hA0_4]
            obtain ⟨z1, hz1, z2, hz2, hne12⟩ := one_lt_card.mp (by omega : 1 < (ctx.P \ ctx.A c0).card)
            have hPA0_pair : ctx.P \ ctx.A c0 = {z1, z2} :=
              (eq_of_subset_of_card_le (insert_subset hz1 (singleton_subset_iff.mpr hz2))
                (by rw [card_pair hne12, hPA0_2])).symm
            have hz_ub : ∀ z ∈ ctx.P \ ctx.A c0,
                ctx.need z ≤ (if z ∈ ctx.A c1 then 3 else 2) + (ctx.Heavy.filter fun c => z ∈ ctx.A c).card := fun z hz => by
              have hzP := (mem_sdiff.mp hz).1; have hzn0 := (mem_sdiff.mp hz).2
              have hsp : (univ.filter fun c : Fin 7 => z ∈ ctx.A c).card =
                  (ctx.Light.filter fun c => z ∈ ctx.A c).card + (ctx.Heavy.filter fun c => z ∈ ctx.A c).card := by
                have hu : (ctx.Light.filter fun c => z ∈ ctx.A c) ∪ (ctx.Heavy.filter fun c => z ∈ ctx.A c) =
                    univ.filter fun c : Fin 7 => z ∈ ctx.A c := by
                  ext c; simp only [mem_union, mem_filter, mem_univ, true_and]; constructor
                  · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
                  · intro h; rcases ctx.hw_split c with h4 | h6
                    · exact Or.inl ⟨mem_filter.mpr ⟨mem_univ c, h4⟩, h⟩
                    · exact Or.inr ⟨mem_filter.mpr ⟨mem_univ c, h6⟩, h⟩
                rw [← card_union_of_disjoint (hdLH.mono (filter_subset _ _) (filter_subset _ _)), hu]
              have hL_le : (ctx.Light.filter fun c => z ∈ ctx.A c).card ≤ if z ∈ ctx.A c1 then 3 else 2 := by
                split_ifs with hz1A
                · have hsub : ctx.Light.filter (fun c => z ∈ ctx.A c) ⊆ ctx.Light.erase c0 := fun c hc =>
                    mem_erase.mpr ⟨fun h => hzn0 (h ▸ (mem_filter.mp hc).2), (mem_filter.mp hc).1⟩
                  have := card_le_card hsub; rw [card_erase_of_mem hc0L, hL4] at this; exact this
                · have hsub : ctx.Light.filter (fun c => z ∈ ctx.A c) ⊆ (ctx.Light.erase c0).erase c1 := fun c hc =>
                    mem_erase.mpr ⟨fun h => hz1A (h ▸ (mem_filter.mp hc).2),
                      mem_erase.mpr ⟨fun h => hzn0 (h ▸ (mem_filter.mp hc).2), (mem_filter.mp hc).1⟩⟩
                  have := card_le_card hsub
                  rw [card_erase_of_mem (mem_erase.mpr ⟨hne10, hc1L⟩), card_erase_of_mem hc0L, hL4] at this; exact this
              rw [← ctx.hAdeg z hzP]; omega
            have hH_z12 : (ctx.Heavy.filter fun c => z1 ∈ ctx.A c).card + (ctx.Heavy.filter fun c => z2 ∈ ctx.A c).card ≤
                ∑ c ∈ ctx.Heavy, (ctx.A c).card := by
              calc _ = ∑ c ∈ ctx.Heavy, ((if z1 ∈ ctx.A c then 1 else 0) + (if z2 ∈ ctx.A c then 1 else 0)) := by
                    rw [sum_add_distrib, sum_boole, sum_boole, Nat.cast_id, Nat.cast_id]
                _ ≤ ∑ c ∈ ctx.Heavy, (ctx.A c).card := sum_le_sum fun c _ => by
                    split_ifs with h1 h2 h3
                    · have hsub : ({z1, z2} : Finset (Fin 13)) ⊆ ctx.A c := insert_subset h1 (singleton_subset_iff.mpr h2)
                      have := card_le_card hsub; rw [card_pair hne12] at this; exact this
                    · exact card_pos.mpr ⟨z1, h1⟩
                    · exact card_pos.mpr ⟨z2, h3⟩
                    · omega
            have hsum_z12 : ctx.need z1 + ctx.need z2 = ∑ z ∈ ctx.P \ ctx.A c0, ctx.need z := by
              rw [hPA0_pair, sum_pair hne12]
            have hsumP_ge : 14 + ∑ c ∈ ctx.Heavy, (ctx.A c).card ≤ ∑ v ∈ ctx.P, ctx.need v := by
              have hsw := ctx.sumW_eq_need; omega
            have hsumA0_noW0 : (ctx.A c0 |>.filter fun v => ctx.d4 v = 0).card = 0 → ∑ v ∈ ctx.A c0, ctx.need v ≤ 8 := fun h0 => by
              calc ∑ v ∈ ctx.A c0, ctx.need v ≤ ∑ _v ∈ ctx.A c0, 2 := sum_le_sum fun v hv => by
                    have hd41 : ctx.d4 v = 1 := by
                      by_contra hne1; have hd40 : ctx.d4 v = 0 := by have := ctx.P_q_le3 (ctx.hAsub c0 hv); omega
                      have : 1 ≤ (ctx.A c0 |>.filter fun v => ctx.d4 v = 0).card := card_pos.mpr ⟨v, mem_filter.mpr ⟨hv, hd40⟩⟩
                      omega
                    exact hA0_W1_nd2 v hv hd41
                _ = 8 := by simp [hA0_4]
            have hspP := (sum_sdiff (f := ctx.need) (ctx.hAsub c0)).symm
            have hub1 := hz_ub z1 hz1; have hub2 := hz_ub z2 hz2
            by_cases hz1_d4 : ctx.d4 z1 = 1
            · by_cases hz2_d4 : ctx.d4 z2 = 1
              · have hnd1 : ctx.need z1 ≤ 2 + (ctx.Heavy.filter fun c => z1 ∈ ctx.A c).card := by
                  by_cases h1 : z1 ∈ ctx.A c1
                  · have := hno_z_W1_nd3_in_UL c1 hc1UL z1 hz1 h1 hz1_d4; omega
                  · rw [if_neg h1] at hub1; exact hub1
                have hnd2 : ctx.need z2 ≤ 2 + (ctx.Heavy.filter fun c => z2 ∈ ctx.A c).card := by
                  by_cases h2 : z2 ∈ ctx.A c1
                  · have := hno_z_W1_nd3_in_UL c1 hc1UL z2 hz2 h2 hz2_d4; omega
                  · rw [if_neg h2] at hub2; exact hub2
                omega
              · have hz2_d4_0 : ctx.d4 z2 = 0 := by have := ctx.P_q_le3 (mem_sdiff.mp hz2).1; omega
                have hA0_noW0 : (ctx.A c0 |>.filter fun v => ctx.d4 v = 0).card = 0 := by
                  rw [card_eq_zero, eq_empty_iff_forall_notMem]
                  intro v hv; have hne : v ≠ z2 := fun h => (mem_sdiff.mp hz2).2 (h ▸ (mem_filter.mp hv).1)
                  have hsub2 : ({v, z2} : Finset (Fin 13)) ⊆ ctx.P.filter fun x => ctx.d4 x = 0 :=
                    insert_subset (mem_filter.mpr ⟨ctx.hAsub c0 (mem_filter.mp hv).1, (mem_filter.mp hv).2⟩)
                      (singleton_subset_iff.mpr (mem_filter.mpr ⟨(mem_sdiff.mp hz2).1, hz2_d4_0⟩))
                  have := card_le_card hsub2; rw [card_pair hne] at this; omega
                have h8 := hsumA0_noW0 hA0_noW0
                have hnd1 : ctx.need z1 ≤ 2 + (ctx.Heavy.filter fun c => z1 ∈ ctx.A c).card := by
                  by_cases h1 : z1 ∈ ctx.A c1
                  · have := hno_z_W1_nd3_in_UL c1 hc1UL z1 hz1 h1 hz1_d4; omega
                  · rw [if_neg h1] at hub1; exact hub1
                have hnd2 : ctx.need z2 ≤ 3 + (ctx.Heavy.filter fun c => z2 ∈ ctx.A c).card := by split_ifs at hub2 <;> omega
                omega
            · have hz1_d4_0 : ctx.d4 z1 = 0 := by have := ctx.P_q_le3 (mem_sdiff.mp hz1).1; omega
              have hz2_d4_1 : ctx.d4 z2 = 1 := by
                by_contra hne1; have hd40 : ctx.d4 z2 = 0 := by have := ctx.P_q_le3 (mem_sdiff.mp hz2).1; omega
                have hsub2 : ({z1, z2} : Finset (Fin 13)) ⊆ ctx.P.filter fun x => ctx.d4 x = 0 :=
                  insert_subset (mem_filter.mpr ⟨(mem_sdiff.mp hz1).1, hz1_d4_0⟩)
                    (singleton_subset_iff.mpr (mem_filter.mpr ⟨(mem_sdiff.mp hz2).1, hd40⟩))
                have := card_le_card hsub2; rw [card_pair hne12] at this; omega
              have hA0_noW0 : (ctx.A c0 |>.filter fun v => ctx.d4 v = 0).card = 0 := by
                rw [card_eq_zero, eq_empty_iff_forall_notMem]
                intro v hv; have hne : v ≠ z1 := fun h => (mem_sdiff.mp hz1).2 (h ▸ (mem_filter.mp hv).1)
                have hsub2 : ({v, z1} : Finset (Fin 13)) ⊆ ctx.P.filter fun x => ctx.d4 x = 0 :=
                  insert_subset (mem_filter.mpr ⟨ctx.hAsub c0 (mem_filter.mp hv).1, (mem_filter.mp hv).2⟩)
                    (singleton_subset_iff.mpr (mem_filter.mpr ⟨(mem_sdiff.mp hz1).1, hz1_d4_0⟩))
                have := card_le_card hsub2; rw [card_pair hne] at this; omega
              have h8 := hsumA0_noW0 hA0_noW0
              have hnd1 : ctx.need z1 ≤ 3 + (ctx.Heavy.filter fun c => z1 ∈ ctx.A c).card := by split_ifs at hub1 <;> omega
              have hnd2 : ctx.need z2 ≤ 2 + (ctx.Heavy.filter fun c => z2 ∈ ctx.A c).card := by
                by_cases h2 : z2 ∈ ctx.A c1
                · have := hno_z_W1_nd3_in_UL c1 hc1UL z2 hz2 h2 hz2_d4_1; omega
                · rw [if_neg h2] at hub2; exact hub2
              omega
        · -- UL.card = 1 => |Light \ UL| = 3, |UH| >= 1!
          have hUL1 : UL.card = 1 := by omega
          have hLout3 : (ctx.Light \ UL).card = 3 := by rw [card_sdiff_of_subset hUL_sub, hL4, hUL1]
          by_cases hA0_5 : (ctx.A c0).card = 5
          · rw [hLout3, hA0_5, hP6eq] at hsum_saved_lb
            have hle5 : ∑ v ∈ ctx.A c0, ctx.saved U v ≤ 5 := by
              calc _ ≤ ∑ _v ∈ ctx.A c0, 1 := sum_le_sum fun v hv => by have := hMode2 v hv; omega
                _ = 5 := by simp [hA0_5]
            omega
          · have hA0_4 : (ctx.A c0).card = 4 := by omega
            rw [hLout3, hA0_4, hP6eq] at hsum_saved_lb
            by_cases haH1 : ∑ c ∈ ctx.Heavy, ctx.a c = 1
            · -- Prove: every v in A c0 with (v ∈ F ∨ 1 ≤ saved U v) has Hbonus = 0 (so v ∉ S cL for all Light cL)!
              let T := (ctx.A c0).filter fun v => ctx.d4 v = 1 ∧ (v ∈ ctx.F ∨ 1 ≤ ctx.saved U v)
              have hT_notSL : ∀ v ∈ T, ∀ cL ∈ ctx.Light, v ∉ ctx.S cL := fun v hv cL hcL hvS => by
                have hvA := (mem_filter.mp hv).1; have hor := (mem_filter.mp hv).2.2
                have hHb0 : ctx.Hbonus v c0 = 0 := by
                  have hm := hMode2 v hvA
                  rcases hor with hvF | hs1
                  · rw [if_pos hvF] at hm; omega
                  · omega
                by_cases hEq : cL = c0
                · exact (ctx.hAval c0 v hvA).1 (hEq ▸ hvS)
                · have h1 : 1 ≤ (univ.filter fun x : Fin 7 => x ≠ c0 ∧ v ∈ ctx.S x ∧
                      (ctx.w x ≤ 4 ∨ ∃ A : ↑ctx.L3, ctx.c3 A = x ∧ v ∈ A.1 ∧ ctx.w c0 + A.1.card < ctx.w x)).card :=
                    card_pos.mpr ⟨cL, mem_filter.mpr ⟨mem_univ cL, hEq, hvS, Or.inl (mem_filter.mp hcL).2⟩⟩
                  have := ctx.Hbonus_ge_light_and_heavy v c0; omega
              let L4H := ctx.L3.attach.filter fun A => ctx.c3 A ∈ ctx.Heavy ∧ A.1.card = 4
              have hL4H_1 : L4H.card = 1 := by
                have hbi : L4H = ctx.Heavy.biUnion fun c => ctx.L3.attach.filter fun A => ctx.c3 A = c ∧ A.1.card = 4 := by
                  ext A; simp only [L4H, mem_filter, mem_attach, true_and, mem_biUnion]
                  exact ⟨fun ⟨hH, h4⟩ => ⟨ctx.c3 A, hH, rfl, h4⟩, fun ⟨c, hcH, hEq, h4⟩ => ⟨hEq ▸ hcH, h4⟩⟩
                have hpw : (ctx.Heavy : Set (Fin 7)).PairwiseDisjoint fun c => ctx.L3.attach.filter fun A => ctx.c3 A = c ∧ A.1.card = 4 :=
                  fun c₁ _ c₂ _ hne => disjoint_left.mpr fun A h1 h2 => hne (((mem_filter.mp h1).2.1).symm.trans (mem_filter.mp h2).2.1)
                rw [hbi, card_biUnion hpw, ← haH1]
                exact sum_congr rfl fun c _ => (ctx.ha_def c).symm
              obtain ⟨AH, hAHeq⟩ := card_eq_one.mp hL4H_1
              have hAHm : AH ∈ L4H := hAHeq ▸ mem_singleton_self AH
              have hAH4 : AH.1.card = 4 := (mem_filter.mp hAHm).2.2
              have hT_subAH : T ⊆ AH.1 ∩ ctx.P := fun v hv => by
                have hvA := (mem_filter.mp hv).1; have hd41 := (mem_filter.mp hv).2.1
                obtain ⟨blk, hblk⟩ := card_pos.mp (by omega : 0 < ctx.d4 v)
                obtain ⟨hblkL, hblk4, hvblk⟩ := mem_filter.mp hblk
                let B : ↑ctx.L3 := ⟨blk, mem_filter.mpr ⟨hblkL, by omega⟩⟩
                have hcH : ctx.c3 B ∈ ctx.Heavy := by
                  rcases ctx.hw_split (ctx.c3 B) with h4 | h6
                  · exfalso
                    have hvS : v ∈ ctx.S (ctx.c3 B) := by rw [ctx.hS_def]; exact mem_biUnion.mpr ⟨B, mem_filter.mpr ⟨mem_attach _ _, rfl⟩, hvblk⟩
                    exact hT_notSL v hv (ctx.c3 B) (mem_filter.mpr ⟨mem_univ _, h4⟩) hvS
                  · exact mem_filter.mpr ⟨mem_univ _, h6⟩
                have hBA : B = AH := mem_singleton.mp (hAHeq ▸ mem_filter.mpr ⟨mem_attach _ _, hcH, hblk4⟩)
                exact mem_inter.mpr ⟨hBA ▸ hvblk, ctx.hAsub c0 hvA⟩
              have hF_ne_P : ctx.F.card ≠ ctx.P.card := by
                have h1 : 3 ≤ (ctx.A c0 \ ctx.F).card := by omega
                obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < (ctx.A c0 \ ctx.F).card)
                have hsub : ctx.F ⊆ ctx.P.erase v := fun x hx =>
                  mem_erase.mpr ⟨fun h => (mem_sdiff.mp hv).2 (h ▸ hx), ctx.hFsub hx⟩
                have := card_le_card hsub; rw [card_erase_of_mem (ctx.hAsub c0 (mem_sdiff.mp hv).1), hP6eq] at this; omega
              have hgood_card : 3 + (ctx.A c0 ∩ ctx.F).card ≤ ((ctx.A c0).filter fun v => v ∈ ctx.F ∨ 1 ≤ ctx.saved U v).card := by
                have h1 : 3 ≤ ((ctx.A c0 \ ctx.F).filter fun v => 1 ≤ ctx.saved U v).card := by
                  have hsum_le : ∑ v ∈ ctx.A c0, ctx.saved U v ≤ ((ctx.A c0 \ ctx.F).filter fun v => 1 ≤ ctx.saved U v).card := by
                    calc ∑ v ∈ ctx.A c0, ctx.saved U v ≤ ∑ v ∈ ctx.A c0, (if v ∉ ctx.F ∧ 1 ≤ ctx.saved U v then 1 else 0) :=
                          sum_le_sum fun v hv => by
                            have hm := hMode2 v hv
                            by_cases hvF : v ∈ ctx.F
                            · rw [if_pos hvF] at hm; rw [if_neg (by simp [hvF])]; omega
                            · rw [if_neg hvF] at hm
                              by_cases hs : 1 ≤ ctx.saved U v
                              · rw [if_pos ⟨hvF, hs⟩]; omega
                              · rw [if_neg (by simp [hs])]; omega
                      _ = ((ctx.A c0).filter fun v => v ∉ ctx.F ∧ 1 ≤ ctx.saved U v).card := by rw [sum_boole, Nat.cast_id]
                      _ = ((ctx.A c0 \ ctx.F).filter fun v => 1 ≤ ctx.saved U v).card := by congr 1; ext v; simp [mem_sdiff, and_assoc]
                  omega
                have hsub : (ctx.A c0 ∩ ctx.F) ∪ ((ctx.A c0 \ ctx.F).filter fun v => 1 ≤ ctx.saved U v) ⊆
                    (ctx.A c0).filter fun v => v ∈ ctx.F ∨ 1 ≤ ctx.saved U v := by
                  intro v hv
                  rcases mem_union.mp hv with h1' | h2'
                  · exact mem_filter.mpr ⟨(mem_inter.mp h1').1, Or.inl (mem_inter.mp h1').2⟩
                  · exact mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp h2').1).1, Or.inr (mem_filter.mp h2').2⟩
                have hd : Disjoint (ctx.A c0 ∩ ctx.F) ((ctx.A c0 \ ctx.F).filter fun v => 1 ≤ ctx.saved U v) :=
                  disjoint_left.mpr fun v h1' h2' => (mem_sdiff.mp (mem_filter.mp h2').1).2 (mem_inter.mp h1').2
                have := card_le_card hsub; rw [card_union_of_disjoint hd] at this; omega
              have hT_card : 2 + (ctx.A c0 ∩ ctx.F).card ≤ T.card := by
                have hsub : ((ctx.A c0).filter fun v => v ∈ ctx.F ∨ 1 ≤ ctx.saved U v) ⊆ T ∪ (ctx.P.filter fun v => ctx.d4 v = 0) := fun v hv => by
                  have hvA := (mem_filter.mp hv).1; have hor := (mem_filter.mp hv).2
                  by_cases h0 : ctx.d4 v = 0
                  · exact mem_union_right _ (mem_filter.mpr ⟨ctx.hAsub c0 hvA, h0⟩)
                  · exact mem_union_left _ (mem_filter.mpr ⟨hvA, by have := ctx.P_q_le3 (ctx.hAsub c0 hvA); omega, hor⟩)
                have := (card_le_card hsub).trans (card_union_le _ _); omega
              have hF_lb : 3 + (ctx.A c0 ∩ ctx.F).card ≤ ctx.F.card := by
                have hle := card_le_card hT_subAH
                rcases ctx.hF_blk AH.1 (mem_filter.mpr ⟨(mem_filter.mp AH.2).1, hAH4⟩) (by omega) with heq | hge
                · exact absurd heq hF_ne_P
                · omega
              have hF_ub : ctx.F.card ≤ (ctx.A c0 ∩ ctx.F).card + 2 := by
                have h1 := card_sdiff_add_card_inter ctx.F (ctx.A c0)
                have hsub : ctx.F \ ctx.A c0 ⊆ ctx.P \ ctx.A c0 := sdiff_subset_sdiff ctx.hFsub Subset.rfl
                have h2 := card_le_card hsub; rw [card_sdiff_of_subset (ctx.hAsub c0), hP6eq, hA0_4] at h2
                rw [inter_comm] at h1; omega
              omega
            · -- a_H >= 2 => a_H = 2, |U| = 2, |UH| = 1, sumW = 50, |UH ∩ {w=6}| = 0, ∑_H |A| = 1!
              have haH2 : ∑ c ∈ ctx.Heavy, ctx.a c = 2 := by omega
              have hU2 : U.card = 2 := by omega
              have hUH1 : UH.card = 1 := by omega
              have hHA_1 : ∑ c ∈ ctx.Heavy, (ctx.A c).card = 1 := by omega
              have hsumL_29 : ∑ c ∈ ctx.Light, ctx.W c = 29 := by omega
              have hex_w3 : ∃ cL1 ∈ ctx.Light \ UL, ctx.w cL1 = 3 := by
                by_contra hall; push Not at hall
                have haL4 : ∑ c ∈ ctx.Light, ctx.a c = 4 := by
                  calc _ = ∑ _c ∈ ctx.Light, 1 := sum_congr rfl fun c hc => by
                        by_cases hEq : c = c0
                        · rw [hEq]; have := ctx.hw_ab c0; have := (mem_filter.mp hc0L).2; dsimp only [W] at hW0_8; omega
                        · have hmem : c ∈ ctx.Light \ UL := mem_sdiff.mpr ⟨hc, fun h => by
                            have hUL_eq : UL = {c0} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_inter.mpr ⟨hc0U, hc0L⟩))
                              (by rw [card_singleton, hUL1])).symm
                            exact hEq (mem_singleton.mp (hUL_eq ▸ h))⟩
                          have hne3 := hall c hmem; have := ctx.hw_ge3 c; have := (mem_filter.mp hc).2; have := ctx.hw_ab c; omega
                    _ = 4 := by simp [hL4]
                have ha_sp : ∑ c ∈ ctx.Light, ctx.a c + ∑ c ∈ ctx.Heavy, ctx.a c = 5 := by rw [← sum_union hdLH, huLH]; exact ctx.hsum_a
                omega
              obtain ⟨cL1, hcL1, hwL1_3⟩ := hex_w3
              have hsumLout_10 : 10 ≤ ∑ cL ∈ ctx.Light \ UL, (ctx.A cL).card := by
                have hsp := add_sum_erase (ctx.Light \ UL) (fun c => (ctx.A c).card) hcL1
                have h1 : 4 ≤ (ctx.A cL1).card := by
                  have hW7 := hK0 cL1 (mem_sdiff.mp hcL1).1 (fun hU => (mem_sdiff.mp hcL1).2 (mem_inter.mpr ⟨hU, (mem_sdiff.mp hcL1).1⟩))
                  dsimp only [W] at hW7; omega
                have h2 : 6 ≤ ∑ cL ∈ (ctx.Light \ UL).erase cL1, (ctx.A cL).card := by
                  calc 6 = ∑ _cL ∈ (ctx.Light \ UL).erase cL1, 3 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hcL1, hLout3]
                    _ ≤ _ := sum_le_sum fun cL hcL => by
                        have hm := (mem_sdiff.mp (mem_of_mem_erase hcL)).1
                        have hW7 := hK0 cL hm (fun hU => (mem_sdiff.mp (mem_of_mem_erase hcL)).2 (mem_inter.mpr ⟨hU, hm⟩))
                        have := (mem_filter.mp hm).2; dsimp only [W] at hW7; omega
                omega
              have hsav4 : 4 ≤ ∑ v ∈ ctx.A c0, ctx.saved U v := by
                have hsp : ∀ cL ∈ ctx.Light \ UL, (ctx.A cL).card = (ctx.A c0 ∩ ctx.A cL).card + ((ctx.P \ ctx.A c0) ∩ ctx.A cL).card := fun cL _ => by
                  have hu : (ctx.A c0 ∩ ctx.A cL) ∪ ((ctx.P \ ctx.A c0) ∩ ctx.A cL) = ctx.A cL := by
                    ext v; simp only [mem_union, mem_inter, mem_sdiff]; constructor
                    · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
                    · intro hv; by_cases h0 : v ∈ ctx.A c0; exact Or.inl ⟨h0, hv⟩; exact Or.inr ⟨⟨ctx.hAsub cL hv, h0⟩, hv⟩
                  have hd : Disjoint (ctx.A c0 ∩ ctx.A cL) ((ctx.P \ ctx.A c0) ∩ ctx.A cL) :=
                    disjoint_left.mpr fun v h1 h2 => (mem_sdiff.mp (mem_inter.mp h2).1).2 (mem_inter.mp h1).1
                  rw [← card_union_of_disjoint hd, hu]
                have hA0_sum : ∑ cL ∈ ctx.Light \ UL, (ctx.A c0 ∩ ctx.A cL).card ≤ ∑ v ∈ ctx.A c0, ctx.saved U v := by
                  calc _ = ∑ cL ∈ ctx.Light \ UL, ∑ v ∈ ctx.A c0, (if v ∈ ctx.A cL then 1 else 0) :=
                        sum_congr rfl fun cL _ => by rw [sum_boole, Nat.cast_id]; exact congrArg Finset.card (by ext v; simp [mem_inter, mem_filter])
                    _ = ∑ v ∈ ctx.A c0, ∑ cL ∈ ctx.Light \ UL, (if v ∈ ctx.A cL then 1 else 0) := sum_comm
                    _ ≤ ∑ v ∈ ctx.A c0, ctx.saved U v := sum_le_sum fun v _ => by
                        rw [sum_boole, Nat.cast_id]; exact card_le_card fun cL hcL =>
                          mem_filter.mpr ⟨mem_univ cL, fun hU => (mem_sdiff.mp (mem_filter.mp hcL).1).2 (mem_inter.mpr ⟨hU, (mem_sdiff.mp (mem_filter.mp hcL).1).1⟩), (mem_filter.mp hcL).2⟩
                have hPA0_sum : ∑ cL ∈ ctx.Light \ UL, ((ctx.P \ ctx.A c0) ∩ ctx.A cL).card ≤ 6 := by
                  calc _ ≤ ∑ _cL ∈ ctx.Light \ UL, 2 := sum_le_sum fun cL _ => by
                        have hle := card_le_card (inter_subset_left (s₁ := ctx.P \ ctx.A c0) (s₂ := ctx.A cL))
                        rw [card_sdiff_of_subset (ctx.hAsub c0), hP6eq, hA0_4] at hle; exact hle
                    _ = 6 := by simp [hLout3]
                have htot : ∑ cL ∈ ctx.Light \ UL, (ctx.A cL).card =
                    ∑ cL ∈ ctx.Light \ UL, (ctx.A c0 ∩ ctx.A cL).card + ∑ cL ∈ ctx.Light \ UL, ((ctx.P \ ctx.A c0) ∩ ctx.A cL).card := by
                  rw [← sum_add_distrib]; exact sum_congr rfl hsp
                omega
              have hA0_disjF : Disjoint (ctx.A c0) ctx.F := by
                have hdiff4 : (ctx.A c0 \ ctx.F).card = 4 := by
                  have := card_le_card (sdiff_subset (s := ctx.A c0) (t := ctx.F)); omega
                have h0 : (ctx.A c0 ∩ ctx.F).card = 0 := by have := card_sdiff_add_card_inter (ctx.A c0) ctx.F; omega
                exact disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp h0)
              have hF_le2 : ctx.F.card ≤ 2 := by
                have hsub : ctx.F ⊆ ctx.P \ ctx.A c0 := subset_sdiff.mpr ⟨ctx.hFsub, hA0_disjF.symm⟩
                have := card_le_card hsub; rw [card_sdiff_of_subset (ctx.hAsub c0), hP6eq, hA0_4] at this; exact this
              have hall_notSL : ∀ v ∈ ctx.A c0, ∀ cL ∈ ctx.Light, v ∉ ctx.S cL := fun v hvA cL hcL hvS => by
                have hs1 : ctx.saved U v = 1 := by
                  by_contra hne
                  have hs0 : ctx.saved U v = 0 := by have := hMode2 v hvA; omega
                  have hsp := add_sum_erase (ctx.A c0) (ctx.saved U) hvA
                  have her : ∑ x ∈ (ctx.A c0).erase v, ctx.saved U x ≤ 3 := by
                    calc _ ≤ ∑ _x ∈ (ctx.A c0).erase v, 1 := sum_le_sum fun x hx => by have := hMode2 x (mem_of_mem_erase hx); omega
                      _ = 3 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hvA, hA0_4]
                  omega
                have hHb0 : ctx.Hbonus v c0 = 0 := by have := hMode2 v hvA; omega
                by_cases hEq : cL = c0
                · exact (ctx.hAval c0 v hvA).1 (hEq ▸ hvS)
                · have h1 : 1 ≤ (univ.filter fun x : Fin 7 => x ≠ c0 ∧ v ∈ ctx.S x ∧
                      (ctx.w x ≤ 4 ∨ ∃ A : ↑ctx.L3, ctx.c3 A = x ∧ v ∈ A.1 ∧ ctx.w c0 + A.1.card < ctx.w x)).card :=
                    card_pos.mpr ⟨cL, mem_filter.mpr ⟨mem_univ cL, hEq, hvS, Or.inl (mem_filter.mp hcL).2⟩⟩
                  have := ctx.Hbonus_ge_light_and_heavy v c0; omega
              let L4H := ctx.L3.attach.filter fun A => ctx.c3 A ∈ ctx.Heavy ∧ A.1.card = 4
              have hL4H_2 : L4H.card = 2 := by
                have hbi : L4H = ctx.Heavy.biUnion fun c => ctx.L3.attach.filter fun A => ctx.c3 A = c ∧ A.1.card = 4 := by
                  ext A; simp only [L4H, mem_filter, mem_attach, true_and, mem_biUnion]
                  exact ⟨fun ⟨hH, h4⟩ => ⟨ctx.c3 A, hH, rfl, h4⟩, fun ⟨c, hcH, hEq, h4⟩ => ⟨hEq ▸ hcH, h4⟩⟩
                have hpw : (ctx.Heavy : Set (Fin 7)).PairwiseDisjoint fun c => ctx.L3.attach.filter fun A => ctx.c3 A = c ∧ A.1.card = 4 :=
                  fun c₁ _ c₂ _ hne => disjoint_left.mpr fun A h1 h2 => hne (((mem_filter.mp h1).2.1).symm.trans (mem_filter.mp h2).2.1)
                rw [hbi, card_biUnion hpw, ← haH2]
                exact sum_congr rfl fun c _ => (ctx.ha_def c).symm
              have hA0_W1_3 : 3 ≤ (ctx.A c0 |>.filter fun v => ctx.d4 v = 1).card := by
                have hsub : ctx.A c0 ⊆ (ctx.A c0 |>.filter fun v => ctx.d4 v = 1) ∪ (ctx.P.filter fun v => ctx.d4 v = 0) := fun v hv => by
                  by_cases h0 : ctx.d4 v = 0
                  · exact mem_union_right _ (mem_filter.mpr ⟨ctx.hAsub c0 hv, h0⟩)
                  · exact mem_union_left _ (mem_filter.mpr ⟨hv, by have := ctx.P_q_le3 (ctx.hAsub c0 hv); omega⟩)
                have := (card_le_card hsub).trans (card_union_le _ _); omega
              have hsum_L4H : 3 ≤ ∑ A ∈ L4H, (A.1 ∩ ctx.P).card := by
                have hsub_bi : (ctx.A c0 |>.filter fun v => ctx.d4 v = 1) ⊆ L4H.biUnion fun A => A.1 ∩ ctx.P := fun v hv => by
                  obtain ⟨hvA, hd41⟩ := mem_filter.mp hv
                  obtain ⟨blk, hblk⟩ := card_pos.mp (by omega : 0 < ctx.d4 v)
                  obtain ⟨hblkL, hblk4, hvblk⟩ := mem_filter.mp hblk
                  let B : ↑ctx.L3 := ⟨blk, mem_filter.mpr ⟨hblkL, by omega⟩⟩
                  have hcH : ctx.c3 B ∈ ctx.Heavy := by
                    rcases ctx.hw_split (ctx.c3 B) with h4 | h6
                    · exfalso
                      have hvS : v ∈ ctx.S (ctx.c3 B) := by rw [ctx.hS_def]; exact mem_biUnion.mpr ⟨B, mem_filter.mpr ⟨mem_attach _ _, rfl⟩, hvblk⟩
                      exact hall_notSL v hvA (ctx.c3 B) (mem_filter.mpr ⟨mem_univ _, h4⟩) hvS
                    · exact mem_filter.mpr ⟨mem_univ _, h6⟩
                  exact mem_biUnion.mpr ⟨B, mem_filter.mpr ⟨mem_attach _ _, hcH, hblk4⟩, mem_inter.mpr ⟨hvblk, ctx.hAsub c0 hvA⟩⟩
                exact hA0_W1_3.trans ((card_le_card hsub_bi).trans card_biUnion_le)
              have hex2 : ∃ A ∈ L4H, 2 ≤ (A.1 ∩ ctx.P).card := by
                by_contra hall; push Not at hall
                have : ∑ A ∈ L4H, (A.1 ∩ ctx.P).card ≤ ∑ _A ∈ L4H, 1 := sum_le_sum fun A hA => by have := hall A hA; omega
                simp only [sum_const, smul_eq_mul, hL4H_2] at this; omega
              obtain ⟨AH, hAH, hAH2⟩ := hex2
              rcases ctx.hF_blk AH.1 (mem_filter.mpr ⟨(mem_filter.mp AH.2).1, (mem_filter.mp hAH).2.2⟩) hAH2 with heq | hge <;> omega

set_option maxHeartbeats 1600000 in
lemma no_WL7_and_WL8 (ctx : CtxH2) {U : Finset (Fin 7)} (hUsub : U ⊆ ctx.Active)
    (hP4 : 4 ≤ ctx.P.card) (hno : ∀ c ∈ U, ¬ ctx.CanLast U c)
    {c0 c1 : Fin 7} (hc0U : c0 ∈ U) (hc0L : c0 ∈ ctx.Light) (hW0_7 : ctx.W c0 = 7)
    (hc1U : c1 ∈ U) (hc1L : c1 ∈ ctx.Light) (hW1_8 : 8 ≤ ctx.W c1) : False := by
  have hw0_4 : ctx.w c0 ≤ 4 := (mem_filter.mp hc0L).2
  have hw1_4 : ctx.w c1 ≤ 4 := (mem_filter.mp hc1L).2
  have hst0 := ctx.stuck_W7_char hc0U hW0_7 (hno c0 hc0U)
  have hA0_notSL : ∀ v ∈ ctx.A c0, ∀ cL ∈ ctx.Light, v ∉ ctx.S cL := fun v hvA cL hcL hvS => by
    by_cases hEq : cL = c0
    · exact (ctx.hAval c0 v hvA).1 (hEq ▸ hvS)
    · have h1 : 1 ≤ (univ.filter fun x : Fin 7 => x ≠ c0 ∧ v ∈ ctx.S x ∧
          (ctx.w x ≤ 4 ∨ ∃ A : ↑ctx.L3, ctx.c3 A = x ∧ v ∈ A.1 ∧ ctx.w c0 + A.1.card < ctx.w x)).card :=
        card_pos.mpr ⟨cL, mem_filter.mpr ⟨mem_univ cL, hEq, hvS, Or.inl (mem_filter.mp hcL).2⟩⟩
      have := ctx.Hbonus_ge_light_and_heavy v c0; have := (hst0 v hvA).1; omega
  have hA0_disjF : Disjoint (ctx.A c0) ctx.F := disjoint_left.mpr fun v hvA hvF => (hst0 v hvA).2.1 hvF
  have hA0_ge3 : 3 ≤ (ctx.A c0).card := by dsimp only [W] at hW0_7; omega
  have hF2 : 2 ≤ ctx.F.card := ctx.hF_ge2 hP4
  have hP5 : 5 ≤ ctx.P.card := by
    have := card_le_card (union_subset (ctx.hAsub c0) ctx.hFsub)
    rw [card_union_of_disjoint hA0_disjF] at this; omega
  have hP7 := ctx.hP_le7
  have h51 := ctx.sumW_P5 hP5
  by_cases hK1 : ∃ cLow ∈ ctx.Light, cLow ∉ U ∧ ctx.W cLow ≤ 6
  · obtain ⟨cLow, hcLowL, hcLowU, hWLow6⟩ := hK1
    by_cases hex8 : ∃ c ∈ U ∩ ctx.Light, ctx.W c = 8
    · obtain ⟨c8, hc8UL, hW8⟩ := hex8
      exact ctx.peel_WL_eq8_K1 hUsub hP4 hno (mem_inter.mp hc8UL).1 (mem_inter.mp hc8UL).2 hW8 hcLowL hcLowU hWLow6
    · push Not at hex8
      have hW1_9 : 9 ≤ ctx.W c1 := by have := hex8 c1 (mem_inter.mpr ⟨hc1U, hc1L⟩); omega
      have hA1_5 : 5 ≤ (ctx.A c1).card := by dsimp only [W] at hW1_9; omega
      have hsubLow : ctx.A c1 ⊆ ctx.S cLow ∪ ctx.A cLow := fun v hvA => by
        by_cases hvS : v ∈ ctx.S cLow
        · exact mem_union_left _ hvS
        · by_cases hvA' : v ∈ ctx.A cLow
          · exact mem_union_right _ hvA'
          · exfalso
            have hav := ctx.avail_light_ge2 (ctx.hAsub c1 hvA) (mem_filter.mp hcLowL).2 hvS
            have hm := ctx.move1 hvA hvS hvA' (by omega); omega
      have hsub0 : ctx.A c1 ⊆ ctx.S c0 ∪ ctx.A c0 := fun v hvA => by
        by_cases hvS : v ∈ ctx.S c0
        · exact mem_union_left _ hvS
        · by_cases hvA' : v ∈ ctx.A c0
          · exact mem_union_right _ hvA'
          · exfalso
            have hav := ctx.avail_light_ge2 (ctx.hAsub c1 hvA) hw0_4 hvS
            have hm := ctx.move1 hvA hvS hvA' (by omega); omega
      have hA1_subS0 : ctx.A c1 ⊆ ctx.S c0 := fun v hvA1 => by
        rcases mem_union.mp (hsub0 hvA1) with hS0 | hA0
        · exact hS0
        · exfalso
          rcases mem_union.mp (hsubLow hvA1) with hSLow | hALow
          · exact hA0_notSL v hA0 cLow hcLowL hSLow
          · have : 1 ≤ ctx.saved U v := card_pos.mpr ⟨cLow, mem_filter.mpr ⟨mem_univ cLow, hcLowU, hALow⟩⟩
            have := (hst0 v hA0).2.2.1; omega
      have hc := card_le_card hA1_subS0; rw [← ctx.hw_def c0] at hc; omega
  push Not at hK1
  have hL_ge7 : ∀ cL ∈ ctx.Light, 7 ≤ ctx.W cL := fun cL hcL => by
    by_cases hcU : cL ∈ U
    · exact ctx.all_W_ge7 hno cL hcU
    · exact hK1 cL hcL hcU
  let UL := U ∩ ctx.Light
  let UL8 := UL.filter fun c => 8 ≤ ctx.W c
  let UL7 := UL.filter fun c => ctx.W c = 7
  have hc1_UL8 : c1 ∈ UL8 := mem_filter.mpr ⟨mem_inter.mpr ⟨hc1U, hc1L⟩, hW1_8⟩
  have hUL8_pos : 1 ≤ UL8.card := card_pos.mpr ⟨c1, hc1_UL8⟩
  have huLH : ctx.Light ∪ ctx.Heavy = univ := by
    ext c; simp only [Light, Heavy, mem_union, mem_filter, mem_univ, true_and, iff_true]; exact ctx.hw_split c
  have hdLH : Disjoint ctx.Light ctx.Heavy := disjoint_left.mpr fun c h1 h2 => by
    have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hsum_all : ∑ c : Fin 7, ctx.W c = ∑ c ∈ ctx.Light, ctx.W c + ∑ c ∈ ctx.Heavy, ctx.W c := by
    conv_lhs => rw [← huLH]; exact sum_union hdLH
  have hWH_sp : ∑ c ∈ ctx.Heavy, ctx.W c = ∑ c ∈ ctx.Heavy, ctx.w c + ∑ c ∈ ctx.Heavy, (ctx.A c).card := by
    dsimp only [W]; exact sum_add_distrib
  have hsumL_lb : 7 * ctx.Light.card + UL8.card ≤ ∑ c ∈ ctx.Light, ctx.W c := by
    have hsub8 : UL8 ⊆ ctx.Light := (filter_subset _ _).trans inter_subset_right
    have hsp : ∑ c ∈ ctx.Light, ctx.W c = ∑ c ∈ UL8, ctx.W c + ∑ c ∈ ctx.Light \ UL8, ctx.W c :=
      (sum_sdiff hsub8).symm.trans (add_comm _ _)
    have h1 : 8 * UL8.card ≤ ∑ c ∈ UL8, ctx.W c := by
      calc _ = ∑ _c ∈ UL8, 8 := by simp [mul_comm]
        _ ≤ _ := sum_le_sum fun c hc => (mem_filter.mp hc).2
    have h2 : 7 * (ctx.Light \ UL8).card ≤ ∑ c ∈ ctx.Light \ UL8, ctx.W c := by
      calc _ = ∑ _c ∈ ctx.Light \ UL8, 7 := by simp [mul_comm]
        _ ≤ _ := sum_le_sum fun c hc => hL_ge7 c (mem_sdiff.mp hc).1
    have hcs : UL8.card + (ctx.Light \ UL8).card = ctx.Light.card := by
      rw [card_sdiff_of_subset hsub8]; have := card_le_card hsub8; omega
    omega
  obtain ⟨hH_ge1, hH1_12, hH2_15, _⟩ := ctx.heavy_profile_5
  have hLH7 := ctx.light_add_heavy; have hH_le3 := ctx.heavy_le3
  by_cases hH3 : ctx.Heavy.card = 3
  swap
  · by_cases hH1 : ctx.Heavy.card = 1
    · have := hH1_12 hH1; omega
    · have hH2 : ctx.Heavy.card = 2 := by omega
      have hL5 : ctx.Light.card = 5 := by omega
      have hH15 := hH2_15 hH2
      have hHA0 : ∑ c ∈ ctx.Heavy, (ctx.A c).card = 0 := by omega
      have hUL8_1 : UL8.card = 1 := by omega
      have hsum51 : ∑ c : Fin 7, ctx.W c = 51 := by omega
      have hP5eq : ctx.P.card = 5 := by
        by_contra hne
        by_cases h6 : ctx.P.card = 6
        · have := ctx.sumW_P6 h6; omega
        · have := ctx.sumW_P7 (by omega); omega
      have hF2eq : ctx.F.card = 2 := by
        have := card_le_card (union_subset (ctx.hAsub c0) ctx.hFsub)
        rw [card_union_of_disjoint hA0_disjF] at this; omega
      have hA0_3 : (ctx.A c0).card = 3 := by
        have := card_le_card (union_subset (ctx.hAsub c0) ctx.hFsub)
        rw [card_union_of_disjoint hA0_disjF] at this; omega
      have hL_in_U : ∀ cL ∈ ctx.Light, cL ∈ U := fun cL hcL => by
        by_contra hcU
        have hW7 := hK1 cL hcL hcU
        have h3 : 3 ≤ (ctx.A cL).card := by have := (mem_filter.mp hcL).2; dsimp only [W] at hW7; omega
        have hdisj : Disjoint (ctx.A c0) (ctx.A cL) := disjoint_left.mpr fun v hv0 hvL => by
          have : 1 ≤ ctx.saved U v := card_pos.mpr ⟨cL, mem_filter.mpr ⟨mem_univ cL, hcU, hvL⟩⟩
          have := (hst0 v hv0).2.2.1; omega
        have hc := card_le_card (union_subset (ctx.hAsub c0) (ctx.hAsub cL))
        rw [card_union_of_disjoint hdisj] at hc; omega
      have hns_le1 : ctx.need ctx.s ≤ 1 := by
        rw [← ctx.hAdeg ctx.s (ctx.hFsub ctx.hsF)]
        have hsub : univ.filter (fun c : Fin 7 => ctx.s ∈ ctx.A c) ⊆ UL8 := fun c hc => by
          have hsA := (mem_filter.mp hc).2
          rcases ctx.hw_split c with h4 | h6
          · have hcL : c ∈ ctx.Light := mem_filter.mpr ⟨mem_univ c, h4⟩
            have hcU := hL_in_U c hcL
            have hW7 := ctx.all_W_ge7 hno c hcU
            have hW8 : 8 ≤ ctx.W c := by
              by_contra hlt
              have h7 : ctx.W c = 7 := by omega
              exact (ctx.stuck_W7_char hcU h7 (hno c hcU) ctx.s hsA).2.1 ctx.hsF
            exact mem_filter.mpr ⟨mem_inter.mpr ⟨hcU, hcL⟩, hW8⟩
          · exfalso
            have hpos : 1 ≤ (ctx.A c).card := card_pos.mpr ⟨ctx.s, hsA⟩
            have := single_le_sum (s := ctx.Heavy) (f := fun x => (ctx.A x).card) (fun _ _ => Nat.zero_le _) (mem_filter.mpr ⟨mem_univ c, h6⟩)
            omega
        exact (card_le_card hsub).trans (by omega)
      have hds7 : ctx.d2 ctx.s ≤ 7 := by
        have hnd := ctx.hneed_def ctx.s; rw [if_pos (ctx.hFsub ctx.hsF), if_pos ctx.hsF] at hnd
        change ctx.need ctx.s = ctx.d2 ctx.s - 6 at hnd; omega
      have hsumP_le10 : ∑ v ∈ ctx.P, ctx.need v ≤ 10 := by
        calc _ ≤ ∑ _v ∈ ctx.P, 2 := sum_le_sum fun v hv => by
              have hle := ctx.hsmax v hv; change ctx.d2 v ≤ ctx.d2 ctx.s at hle
              have hnd := ctx.hneed_def v; rw [if_pos hv] at hnd
              change ctx.need v = if v ∈ ctx.F then ctx.d2 v - 6 else ctx.d2 v - 5 at hnd
              split_ifs at hnd <;> omega
          _ = 10 := by simp [hP5eq]
      have hsw := ctx.sumW_eq_need; omega
  have hL4 : ctx.Light.card = 4 := by omega
  obtain ⟨hH_eq_aH, haH_ge1⟩ := ctx.heavy3_sum_w_eq hH3
  by_cases hP7eq : ctx.P.card = 7
  · have h48 := ctx.sumW_P7 hP7eq
    have haH1 : ∑ c ∈ ctx.Heavy, ctx.a c = 1 := by omega
    have hHA0 : ∑ c ∈ ctx.Heavy, (ctx.A c).card = 0 := by omega
    have hA1_4 : 4 ≤ (ctx.A c1).card := by dsimp only [W] at hW1_8; omega
    exact ctx.no_two_empty_w6_of_A3 hH3 haH1 hP4 hW1_8 (by omega) fun cH hcH _ => by
      rw [← card_eq_zero]; have := single_le_sum (f := fun c => (ctx.A c).card) (fun _ _ => Nat.zero_le _) hcH; omega
  have hP56 : ctx.P.card = 5 ∨ ctx.P.card = 6 := by omega
  by_cases hLout : (ctx.Light \ U).Nonempty
  · obtain ⟨cL, hcL_m⟩ := hLout
    have hcL_L : cL ∈ ctx.Light := (mem_sdiff.mp hcL_m).1
    have hcL_nU : cL ∉ U := (mem_sdiff.mp hcL_m).2
    have hWL_7 := hK1 cL hcL_L hcL_nU
    have hwL_4 : ctx.w cL ≤ 4 := (mem_filter.mp hcL_L).2
    have hAL_3 : 3 ≤ (ctx.A cL).card := by dsimp only [W] at hWL_7; omega
    have hA0_disjL : Disjoint (ctx.A c0) (ctx.A cL) := disjoint_left.mpr fun v hv0 hvL => by
      have : 1 ≤ ctx.saved U v := card_pos.mpr ⟨cL, mem_filter.mpr ⟨mem_univ cL, hcL_nU, hvL⟩⟩
      have := (hst0 v hv0).2.2.1; omega
    have hcard_u := card_le_card (union_subset (ctx.hAsub c0) (ctx.hAsub cL))
    rw [card_union_of_disjoint hA0_disjL] at hcard_u
    have hP6eq : ctx.P.card = 6 := by omega
    have h50 := ctx.sumW_P6 hP6eq
    have hA0_3 : (ctx.A c0).card = 3 := by omega
    have hAL_3eq : (ctx.A cL).card = 3 := by omega
    have hw0_4eq : ctx.w c0 = 4 := by dsimp only [W] at hW0_7; omega
    have hwL_4eq : ctx.w cL = 4 := by dsimp only [W] at hWL_7; omega
    have hWL_7eq : ctx.W cL = 7 := by dsimp only [W]; omega
    have hAL_eq : ctx.A cL = ctx.P \ ctx.A c0 :=
      eq_of_subset_of_card_le (subset_sdiff.mpr ⟨ctx.hAsub cL, hA0_disjL.symm⟩)
        (by rw [card_sdiff_of_subset (ctx.hAsub c0), hP6eq, hA0_3, hAL_3eq])
    have hF_subAL : ctx.F ⊆ ctx.A cL := hAL_eq.symm ▸ subset_sdiff.mpr ⟨ctx.hFsub, hA0_disjF.symm⟩
    have hUL8_char : ∀ c ∈ UL8, ctx.W c = 8 ∧ ctx.w c = 4 ∧ (ctx.A c).card = 4 := fun c hc8 => by
      have hcU := (mem_inter.mp (mem_filter.mp hc8).1).1
      have hcL' := (mem_inter.mp (mem_filter.mp hc8).1).2
      have hWc8 := (mem_filter.mp hc8).2
      have hwc4 : ctx.w c ≤ 4 := (mem_filter.mp hcL').2
      have hWc_le8 : ctx.W c ≤ 8 := by
        by_contra hgt
        have hsubL : ctx.A c ⊆ ctx.S cL ∪ ctx.A cL := fun v hvA => by
          by_cases hvS : v ∈ ctx.S cL; exact mem_union_left _ hvS
          by_cases hvA' : v ∈ ctx.A cL; exact mem_union_right _ hvA'
          exfalso
          have hav := ctx.avail_light_ge2 (ctx.hAsub c hvA) hwL_4 hvS
          have hm := ctx.move1 hvA hvS hvA' (by omega); omega
        have hdisj0 : Disjoint (ctx.A c) (ctx.A c0) := disjoint_left.mpr fun v hvc hv0 => by
          rcases mem_union.mp (hsubL hvc) with hS | hA
          · exact hA0_notSL v hv0 cL hcL_L hS
          · exact disjoint_left.mp hA0_disjL hv0 hA
        have hc := card_le_card (union_subset (ctx.hAsub c) (ctx.hAsub c0))
        rw [card_union_of_disjoint hdisj0] at hc; dsimp only [W] at hgt; omega
      have hWc8eq : ctx.W c = 8 := by omega
      have hnot_peel : ¬ (2 ≤ (ctx.A c \ ctx.A c0).card ∧ (ctx.A c ∩ ctx.F).Nonempty) := fun ⟨h2, ⟨f, hf⟩⟩ => by
        have hfA := (mem_inter.mp hf).1; have hfF := (mem_inter.mp hf).2
        have hfn0 : f ∉ ctx.A c0 := fun h => disjoint_left.mp hA0_disjF h hfF
        have hfm : f ∈ ctx.A c \ ctx.A c0 := mem_sdiff.mpr ⟨hfA, hfn0⟩
        obtain ⟨x, hx⟩ := card_pos.mp (by rw [card_erase_of_mem hfm]; omega : 0 < ((ctx.A c \ ctx.A c0).erase f).card)
        have hxf : x ≠ f := (mem_erase.mp hx).1
        have hxA : x ∈ ctx.A c := (mem_sdiff.mp (mem_of_mem_erase hx)).1
        have hxn0 : x ∉ ctx.A c0 := (mem_sdiff.mp (mem_of_mem_erase hx)).2
        have hxAL : x ∈ ctx.A cL := hAL_eq.symm ▸ mem_sdiff.mpr ⟨ctx.hAsub c hxA, hxn0⟩
        have hfAL : f ∈ ctx.A cL := hF_subAL hfF
        have hsav_x : 1 ≤ ctx.saved U x := card_pos.mpr ⟨cL, mem_filter.mpr ⟨mem_univ cL, hcL_nU, hxAL⟩⟩
        have hsav_f : 1 ≤ ctx.saved U f := card_pos.mpr ⟨cL, mem_filter.mpr ⟨mem_univ cL, hcL_nU, hfAL⟩⟩
        have hsc_all : ∀ v ∈ ctx.A c, (ctx.A c).card - 2 ≤ ctx.score U c v := fun v hv => by
          have := ctx.master_score hcU hv; dsimp only [W] at hWc8eq; omega
        have hsc_x : (ctx.A c).card - 1 ≤ ctx.score U c x := by
          have := ctx.master_score hcU hxA; dsimp only [W] at hWc8eq; omega
        have hsc_f : (ctx.A c).card ≤ ctx.score U c f := by
          have hms := ctx.master_score hcU hfA; rw [if_pos hfF] at hms; dsimp only [W] at hWc8eq; omega
        have hAc4 : 4 ≤ (ctx.A c).card := by dsimp only [W] at hWc8eq; omega
        refine hno c hcU (Or.inl fun b => ?_)
        by_cases hbr : (ctx.A c).card ≤ b
        · exact (card_le_card (filter_subset _ _)).trans hbr
        · by_cases hb1 : b = (ctx.A c).card - 1
          · have hsub : (ctx.A c).filter (fun v => ctx.score U c v ≤ b) ⊆ (ctx.A c).erase f := fun v hv =>
              mem_erase.mpr ⟨fun h => by subst h; have := (mem_filter.mp hv).2; omega, (mem_filter.mp hv).1⟩
            have hc := card_le_card hsub; rw [card_erase_of_mem hfA] at hc; omega
          · by_cases hb2 : b = (ctx.A c).card - 2
            · have hsub : (ctx.A c).filter (fun v => ctx.score U c v ≤ b) ⊆ ((ctx.A c).erase f).erase x := fun v hv =>
                mem_erase.mpr ⟨fun h => by subst h; have := (mem_filter.mp hv).2; omega,
                  mem_erase.mpr ⟨fun h => by subst h; have := (mem_filter.mp hv).2; omega, (mem_filter.mp hv).1⟩⟩
              have hc := card_le_card hsub
              rw [card_erase_of_mem (mem_erase.mpr ⟨hxf, hxA⟩), card_erase_of_mem hfA] at hc; omega
            · have h0 : ((ctx.A c).filter fun v => ctx.score U c v ≤ b).card = 0 := by
                rw [card_eq_zero, eq_empty_iff_forall_notMem]
                intro v hv; have := hsc_all v (mem_filter.mp hv).1; have := (mem_filter.mp hv).2; omega
              omega
      have hAc4 : (ctx.A c).card = 4 := by
        have hge4 : 4 ≤ (ctx.A c).card := by dsimp only [W] at hWc8eq; omega
        by_contra hne4
        have h5 : 5 ≤ (ctx.A c).card := by omega
        have hsd2 : 2 ≤ (ctx.A c \ ctx.A c0).card := by
          have := card_sdiff_add_card_inter (ctx.A c) (ctx.A c0)
          have hle := card_le_card (inter_subset_right (s₁ := ctx.A c) (s₂ := ctx.A c0)); omega
        have hFne : (ctx.A c ∩ ctx.F).Nonempty := by
          have hc := card_le_card (union_subset (ctx.hAsub c) ctx.hFsub)
          have := card_union_add_card_inter (ctx.A c) ctx.F
          exact card_pos.mp (by omega)
        exact hnot_peel ⟨hsd2, hFne⟩
      exact ⟨hWc8eq, by dsimp only [W] at hWc8eq; omega, hAc4⟩
    have hw1_4eq : ctx.w c1 = 4 := (hUL8_char c1 hc1_UL8).2.1
    by_cases haH1 : ∑ c ∈ ctx.Heavy, ctx.a c = 1
    · -- heavy_a_le1_F_lb on A c0 gives F.card >= 3 => F = A cL => swap2NF(c0 -> cL) gives F ⊆ S c0 => F.card >= 4!
      have hW0_1 : (ctx.P.filter fun v => ctx.d4 v = 0).card ≤ 1 := by have := ctx.two_W0P_add_P_le9; omega
      have hA0_W1_2 : 2 ≤ (ctx.A c0 |>.filter fun v => ctx.d4 v = 1).card := by
        have hsub : ctx.A c0 ⊆ (ctx.A c0 |>.filter fun v => ctx.d4 v = 1) ∪ (ctx.P.filter fun v => ctx.d4 v = 0) := fun v hv => by
          by_cases h0 : ctx.d4 v = 0
          · exact mem_union_right _ (mem_filter.mpr ⟨ctx.hAsub c0 hv, h0⟩)
          · exact mem_union_left _ (mem_filter.mpr ⟨hv, by have := ctx.P_q_le3 (ctx.hAsub c0 hv); omega⟩)
        have := (card_le_card hsub).trans (card_union_le _ _); omega
      have hF3 : 3 ≤ ctx.F.card := by have := (ctx.heavy_a_le1_F_lb (ctx.hAsub c0) hA0_disjF hA0_notSL).2 haH1 hA0_W1_2; omega
      have hF3eq : ctx.F.card = 3 := le_antisymm ((card_le_card hF_subAL).trans (by omega)) hF3
      have hAL_eqF : ctx.A cL = ctx.F := (eq_of_subset_of_card_le hF_subAL (by omega)).symm
      have hWnfL4 : ctx.Wnf cL = 4 := by
        have hsd : ctx.A cL \ ctx.F = ∅ := sdiff_eq_empty_iff_subset.mpr (by rw [hAL_eqF])
        dsimp only [Wnf]; rw [hsd, card_empty, add_zero]; exact hwL_4eq
      have hWnf0_7 : ctx.Wnf c0 = 7 := by
        have hsd : ctx.A c0 \ ctx.F = ctx.A c0 := sdiff_eq_left.mpr hA0_disjF
        dsimp only [Wnf]; rw [hsd]; exact hW0_7
      obtain ⟨v0, hv0A⟩ := card_pos.mp (by omega : 0 < (ctx.A c0).card)
      have hv0_notSL : v0 ∉ ctx.S cL := hA0_notSL v0 hv0A cL hcL_L
      have hv0_notAL : v0 ∉ ctx.A cL := disjoint_left.mp hA0_disjL hv0A
      have hav_v0 : 1 ≤ ctx.avail v0 cL := by have := ctx.avail_light_ge2 (ctx.hAsub c0 hv0A) hwL_4 hv0_notSL; omega
      have hF_subS0 : ctx.F ⊆ ctx.S c0 := fun f hfF => by
        by_contra hfnotS0
        have hav_f : 1 ≤ ctx.avail f c0 := by have := ctx.avail_light_ge2 (ctx.hFsub hfF) hw0_4 hfnotS0; omega
        have hsw := ctx.swap2NF hw0_4 hwL_4 hv0A (hst0 v0 hv0A).2.1 hv0_notSL hv0_notAL hav_v0
          (hAL_eqF.symm ▸ hfF) hfF hfnotS0 (fun h => disjoint_left.mp hA0_disjF h hfF) hav_f
        omega
      obtain ⟨B0, hB0eq⟩ := card_eq_one.mp (ctx.hlight_sing c0 hw0_4)
      have hS0_eq : ctx.S c0 = B0.1 := by rw [ctx.hS_def c0, hB0eq, singleton_biUnion]
      have hB0_4 : B0.1.card = 4 := by rw [ctx.hw_def c0, hS0_eq] at hw0_4eq; exact hw0_4eq
      have hsubBP : ctx.F ⊆ B0.1 ∩ ctx.P := fun x hx => mem_inter.mpr ⟨hS0_eq ▸ hF_subS0 hx, ctx.hFsub hx⟩
      have h3le : 3 ≤ (B0.1 ∩ ctx.P).card := by have := card_le_card hsubBP; omega
      rcases ctx.hF_blk B0.1 (mem_filter.mpr ⟨(mem_filter.mp B0.2).1, hB0_4⟩) (by omega) with heq | hge <;> omega
    · -- a_H >= 2 => 4th Light color c2 has w c2 = 3 => |A c2| >= 4, impossible in all 3 roles (∉ U, UL7, UL8)!
      have haH_ge2 : 2 ≤ ∑ c ∈ ctx.Heavy, ctx.a c := by omega
      have hne0L : c0 ≠ cL := fun h => hcL_nU (h ▸ hc0U)
      have hne1L : c1 ≠ cL := fun h => hcL_nU (h ▸ hc1U)
      have hne10 : c1 ≠ c0 := fun h => by subst h; omega
      have h3sub : ({c0, c1, cL} : Finset (Fin 7)) ⊆ ctx.Light :=
        insert_subset hc0L (insert_subset hc1L (singleton_subset_iff.mpr hcL_L))
      have hrem1 : (ctx.Light \ {c0, c1, cL}).card = 1 := by
        rw [card_sdiff_of_subset h3sub, hL4, card_insert_of_notMem (by simp [hne10.symm, hne0L]), card_pair hne1L]
      obtain ⟨c2, hc2eq⟩ := card_eq_one.mp hrem1
      have hc2_m : c2 ∈ ctx.Light \ {c0, c1, cL} := hc2eq ▸ mem_singleton_self c2
      have hc2L : c2 ∈ ctx.Light := (mem_sdiff.mp hc2_m).1
      have hne20 : c2 ≠ c0 := fun h => (mem_sdiff.mp hc2_m).2 (by simp [h])
      have hne21 : c2 ≠ c1 := fun h => (mem_sdiff.mp hc2_m).2 (by simp [h])
      have hne2L : c2 ≠ cL := fun h => (mem_sdiff.mp hc2_m).2 (by simp [h])
      have hw2_3 : ctx.w c2 = 3 := by
        have hL_eq : ctx.Light = {c2, c0, c1, cL} := by
          ext x; simp only [mem_insert, mem_singleton]; constructor
          · intro hx
            by_cases h0 : x = c0; exact Or.inr (Or.inl h0)
            by_cases h1 : x = c1; exact Or.inr (Or.inr (Or.inl h1))
            by_cases hL : x = cL; exact Or.inr (Or.inr (Or.inr hL))
            exact Or.inl (mem_singleton.mp (hc2eq ▸ mem_sdiff.mpr ⟨hx, by simp [h0, h1, hL]⟩))
          · rintro (rfl | rfl | rfl | rfl); exact hc2L; exact hc0L; exact hc1L; exact hcL_L
        have haL : ∑ c ∈ ctx.Light, ctx.a c = ctx.a c2 + ctx.a c0 + ctx.a c1 + ctx.a cL := by
          rw [hL_eq, sum_insert (by simp [hne20, hne21, hne2L]), sum_insert (by simp [hne10.symm, hne0L]), sum_pair hne1L]; ring
        have ha_sp : ∑ c ∈ ctx.Light, ctx.a c + ∑ c ∈ ctx.Heavy, ctx.a c = 5 := by rw [← sum_union hdLH, huLH]; exact ctx.hsum_a
        have ha0 : ctx.a c0 = 1 := by have := ctx.hw_ab c0; omega
        have ha1 : ctx.a c1 = 1 := by have := ctx.hw_ab c1; omega
        have haL' : ctx.a cL = 1 := by have := ctx.hw_ab cL; omega
        have ha2 : ctx.a c2 = 0 := by omega
        have := ctx.hw_ab c2; have := ctx.hw_ge3 c2; have := (mem_filter.mp hc2L).2; omega
      have hW2_7 := hL_ge7 c2 hc2L
      have hA2_4 : 4 ≤ (ctx.A c2).card := by dsimp only [W] at hW2_7; omega
      by_cases hc2U : c2 ∈ U
      · by_cases hW2_8 : 8 ≤ ctx.W c2
        · have := (hUL8_char c2 (mem_filter.mpr ⟨mem_inter.mpr ⟨hc2U, hc2L⟩, hW2_8⟩)).2.1; omega
        · have hW2_7eq : ctx.W c2 = 7 := by omega
          have hst2 := ctx.stuck_W7_char hc2U hW2_7eq (hno c2 hc2U)
          have hdisj2L : Disjoint (ctx.A c2) (ctx.A cL) := disjoint_left.mpr fun v hv2 hvL => by
            have : 1 ≤ ctx.saved U v := card_pos.mpr ⟨cL, mem_filter.mpr ⟨mem_univ cL, hcL_nU, hvL⟩⟩
            have := (hst2 v hv2).2.2.1; omega
          have hc := card_le_card (union_subset (ctx.hAsub c2) (ctx.hAsub cL))
          rw [card_union_of_disjoint hdisj2L] at hc; omega
      · have hdisj02 : Disjoint (ctx.A c0) (ctx.A c2) := disjoint_left.mpr fun v hv0 hv2 => by
          have : 1 ≤ ctx.saved U v := card_pos.mpr ⟨c2, mem_filter.mpr ⟨mem_univ c2, hc2U, hv2⟩⟩
          have := (hst0 v hv0).2.2.1; omega
        have hc := card_le_card (union_subset (ctx.hAsub c0) (ctx.hAsub c2))
        rw [card_union_of_disjoint hdisj02] at hc; omega
  · rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at hLout
    have hF_in_UL8_H : ∀ f ∈ ctx.F, ctx.need f ≤ UL8.card + (ctx.Heavy.filter fun c => f ∈ ctx.A c).card := fun f hfF => by
      rw [← ctx.hAdeg f (ctx.hFsub hfF)]
      have hsub : univ.filter (fun c : Fin 7 => f ∈ ctx.A c) ⊆ UL8 ∪ (ctx.Heavy.filter fun c => f ∈ ctx.A c) := fun c hc => by
        have hfA := (mem_filter.mp hc).2
        rcases ctx.hw_split c with h4 | h6
        · have hcL : c ∈ ctx.Light := mem_filter.mpr ⟨mem_univ c, h4⟩
          have hcU : c ∈ U := hLout hcL
          have hW7 := ctx.all_W_ge7 hno c hcU
          have hW8 : 8 ≤ ctx.W c := by
            by_contra hlt
            exact (ctx.stuck_W7_char hcU (by omega) (hno c hcU) f hfA).2.1 hfF
          exact mem_union_left _ (mem_filter.mpr ⟨mem_inter.mpr ⟨hcU, hcL⟩, hW8⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ c, h6⟩, hfA⟩)
      exact (card_le_card hsub).trans (card_union_le _ _)
    have hH_f_le : ∀ f : Fin 13, (ctx.Heavy.filter fun c => f ∈ ctx.A c).card ≤ ∑ c ∈ ctx.Heavy, (ctx.A c).card := fun f => by
      calc _ = ∑ _c ∈ ctx.Heavy.filter (fun c => f ∈ ctx.A c), 1 := by simp
        _ ≤ ∑ c ∈ ctx.Heavy.filter (fun c => f ∈ ctx.A c), (ctx.A c).card := sum_le_sum fun c hc => card_pos.mpr ⟨f, (mem_filter.mp hc).2⟩
        _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)
    rcases hP56 with hP5eq | hP6eq
    · -- Subcase 3a: P = 5, Light ⊆ U!
      have hA0_3 : (ctx.A c0).card = 3 := by
        have := card_le_card (union_subset (ctx.hAsub c0) ctx.hFsub)
        rw [card_union_of_disjoint hA0_disjF] at this; omega
      have hF2eq : ctx.F.card = 2 := by
        have := card_le_card (union_subset (ctx.hAsub c0) ctx.hFsub)
        rw [card_union_of_disjoint hA0_disjF] at this; omega
      have hA0_eqPF : ctx.A c0 = ctx.P \ ctx.F :=
        eq_of_subset_of_card_le (subset_sdiff.mpr ⟨ctx.hAsub c0, hA0_disjF⟩)
          (by rw [card_sdiff_of_subset ctx.hFsub, hP5eq, hF2eq, hA0_3])
      have hUL8_eq8 : ∀ c ∈ UL8, ctx.W c = 8 := fun c hc8 => by
        have hcL := (mem_inter.mp (mem_filter.mp hc8).1).2
        have hW8 := (mem_filter.mp hc8).2
        by_contra hne
        have hW9 : 9 ≤ ctx.W c := by omega
        have hAc5 : (ctx.A c).card = 5 := le_antisymm ((card_le_card (ctx.hAsub c)).trans (by omega))
          (by have := (mem_filter.mp hcL).2; dsimp only [W] at hW9; omega)
        have hAcP : ctx.A c = ctx.P := eq_of_subset_of_card_le (ctx.hAsub c) (by omega)
        have hF_subS0 : ctx.F ⊆ ctx.S c0 := fun f hfF => by
          by_contra hfnotS0
          have hfAc : f ∈ ctx.A c := hAcP.symm ▸ ctx.hFsub hfF
          have hfnotA0 : f ∉ ctx.A c0 := fun h => disjoint_left.mp hA0_disjF h hfF
          have hav := ctx.avail_light_ge2 (ctx.hFsub hfF) hw0_4 hfnotS0
          have hm := ctx.move1 hfAc hfnotS0 hfnotA0 (by omega); omega
        have hw0_4eq : ctx.w c0 = 4 := by dsimp only [W] at hW0_7; omega
        obtain ⟨B0, hB0eq⟩ := card_eq_one.mp (ctx.hlight_sing c0 hw0_4)
        have hS0_eq : ctx.S c0 = B0.1 := by rw [ctx.hS_def c0, hB0eq, singleton_biUnion]
        have hB0_4 : B0.1.card = 4 := by rw [ctx.hw_def c0, hS0_eq] at hw0_4eq; exact hw0_4eq
        have hsubBP : ctx.F ⊆ B0.1 ∩ ctx.P := fun x hx => mem_inter.mpr ⟨hS0_eq ▸ hF_subS0 hx, ctx.hFsub hx⟩
        have h2le : 2 ≤ (B0.1 ∩ ctx.P).card := by have := card_le_card hsubBP; omega
        rcases ctx.hF_blk B0.1 (mem_filter.mpr ⟨(mem_filter.mp B0.2).1, hB0_4⟩) h2le with heq | hge <;> omega
      have hno_F_saved : ∀ c ∈ UL8, ctx.F ⊆ ctx.A c → ∀ f ∈ ctx.F, ctx.saved U f = 0 := fun c hc8 hFA f hfF => by
        by_contra hne
        have hsav1 : 1 ≤ ctx.saved U f := by omega
        have hcU := (mem_inter.mp (mem_filter.mp hc8).1).1
        have hcL := (mem_inter.mp (mem_filter.mp hc8).1).2
        have hW8 := hUL8_eq8 c hc8
        have hAc4 : 4 ≤ (ctx.A c).card := by have := (mem_filter.mp hcL).2; dsimp only [W] at hW8; omega
        obtain ⟨f2, hf2F, hf2ne⟩ := exists_mem_ne (by omega : 1 < ctx.F.card) f
        have hsc_all : ∀ v ∈ ctx.A c, (ctx.A c).card - 2 ≤ ctx.score U c v := fun v hv => by
          have := ctx.master_score hcU hv; dsimp only [W] at hW8; omega
        have hsc_f2 : (ctx.A c).card - 1 ≤ ctx.score U c f2 := by
          have hms := ctx.master_score hcU (hFA hf2F); rw [if_pos hf2F] at hms; dsimp only [W] at hW8; omega
        have hsc_f : (ctx.A c).card ≤ ctx.score U c f := by
          have hms := ctx.master_score hcU (hFA hfF); rw [if_pos hfF] at hms; dsimp only [W] at hW8; omega
        refine hno c hcU (Or.inl fun b => ?_)
        by_cases hbr : (ctx.A c).card ≤ b
        · exact (card_le_card (filter_subset _ _)).trans hbr
        · by_cases hb1 : b = (ctx.A c).card - 1
          · have hsub : (ctx.A c).filter (fun v => ctx.score U c v ≤ b) ⊆ (ctx.A c).erase f := fun v hv =>
              mem_erase.mpr ⟨fun h => by subst h; have := (mem_filter.mp hv).2; omega, (mem_filter.mp hv).1⟩
            have hc := card_le_card hsub; rw [card_erase_of_mem (hFA hfF)] at hc; omega
          · by_cases hb2 : b = (ctx.A c).card - 2
            · have hsub : (ctx.A c).filter (fun v => ctx.score U c v ≤ b) ⊆ ((ctx.A c).erase f).erase f2 := fun v hv =>
                mem_erase.mpr ⟨fun h => by subst h; have := (mem_filter.mp hv).2; omega,
                  mem_erase.mpr ⟨fun h => by subst h; have := (mem_filter.mp hv).2; omega, (mem_filter.mp hv).1⟩⟩
              have hc := card_le_card hsub
              rw [card_erase_of_mem (mem_erase.mpr ⟨hf2ne, hFA hf2F⟩), card_erase_of_mem (hFA hfF)] at hc; omega
            · have h0 : ((ctx.A c).filter fun v => ctx.score U c v ≤ b).card = 0 := by
                rw [card_eq_zero, eq_empty_iff_forall_notMem]
                intro v hv; have := hsc_all v (mem_filter.mp hv).1; have := (mem_filter.mp hv).2; omega
              omega
      have hns_ge3 : 3 ≤ ctx.need ctx.s := by
        by_contra hlt
        have hds8 : ctx.d2 ctx.s ≤ 8 := by
          have hnd := ctx.hneed_def ctx.s; rw [if_pos (ctx.hFsub ctx.hsF), if_pos ctx.hsF] at hnd
          change ctx.need ctx.s = ctx.d2 ctx.s - 6 at hnd; omega
        have hW0_2 : (ctx.P.filter fun v => ctx.d4 v = 0).card ≤ 2 := by have := ctx.two_W0P_add_P_le9; omega
        have hexW1 : ∃ v1 ∈ ctx.A c0, ctx.d4 v1 = 1 := by
          by_contra hall; push Not at hall
          have hsub : ctx.A c0 ⊆ ctx.P.filter fun v => ctx.d4 v = 0 := fun v hv =>
            mem_filter.mpr ⟨ctx.hAsub c0 hv, by have := ctx.P_q_le3 (ctx.hAsub c0 hv); have := hall v hv; omega⟩
          have := card_le_card hsub; omega
        obtain ⟨v1, hv1A, hv1d4⟩ := hexW1
        have hv1nd2 : ctx.need v1 ≤ 2 := by
          have hle := ctx.hsmax v1 (ctx.hAsub c0 hv1A); change ctx.d2 v1 ≤ ctx.d2 ctx.s at hle
          have h12 := ctx.deg12 v1
          have hnd := ctx.hneed_def v1; rw [if_pos (ctx.hAsub c0 hv1A), if_neg (hst0 v1 hv1A).2.1] at hnd
          change ctx.need v1 = ctx.d2 v1 - 5 at hnd; omega
        have hsumP_12 : ∑ v ∈ ctx.P, ctx.need v ≤ 12 := by
          have hsp : ∑ v ∈ ctx.P, ctx.need v = ∑ v ∈ ctx.A c0, ctx.need v + ∑ f ∈ ctx.F, ctx.need f := by
            rw [← sum_union hA0_disjF, hA0_eqPF, sdiff_union_of_subset ctx.hFsub]
          have hA0_8 : ∑ v ∈ ctx.A c0, ctx.need v ≤ 8 := by
            have hsp1 := add_sum_erase (ctx.A c0) ctx.need hv1A
            have her : ∑ v ∈ (ctx.A c0).erase v1, ctx.need v ≤ 6 := by
              calc _ ≤ ∑ _v ∈ (ctx.A c0).erase v1, 3 := sum_le_sum fun v hv => by
                    have hle := ctx.hsmax v (ctx.hAsub c0 (mem_of_mem_erase hv)); change ctx.d2 v ≤ ctx.d2 ctx.s at hle
                    have hnd := ctx.hneed_def v; rw [if_pos (ctx.hAsub c0 (mem_of_mem_erase hv)), if_neg (hst0 v (mem_of_mem_erase hv)).2.1] at hnd
                    change ctx.need v = ctx.d2 v - 5 at hnd; omega
                _ = 6 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hv1A, hA0_3]
            omega
          have hF_4 : ∑ f ∈ ctx.F, ctx.need f ≤ 4 := by
            calc _ ≤ ∑ _f ∈ ctx.F, 2 := sum_le_sum fun f hf => by
                  have hle := ctx.hsmax f (ctx.hFsub hf); change ctx.d2 f ≤ ctx.d2 ctx.s at hle
                  have hnd := ctx.hneed_def f; rw [if_pos (ctx.hFsub hf), if_pos hf] at hnd
                  change ctx.need f = ctx.d2 f - 6 at hnd; omega
              _ = 4 := by simp [hF2eq]
          omega
        have hsw := ctx.sumW_eq_need
        have haH1 : ∑ c ∈ ctx.Heavy, ctx.a c = 1 := by omega
        have hHA0 : ∑ c ∈ ctx.Heavy, (ctx.A c).card = 0 := by omega
        have hA1_4 : 4 ≤ (ctx.A c1).card := by dsimp only [W] at hW1_8; omega
        exact ctx.no_two_empty_w6_of_A3 hH3 haH1 hP4 hW1_8 (by omega) fun cH hcH _ => by
          rw [← card_eq_zero]; have := single_le_sum (f := fun c => (ctx.A c).card) (fun _ _ => Nat.zero_le _) hcH; omega
      have hns_ub := (hF_in_UL8_H ctx.s ctx.hsF).trans (Nat.add_le_add_left (hH_f_le ctx.s) _)
      by_cases haH1 : ∑ c ∈ ctx.Heavy, ctx.a c = 1
      · -- a_H = 1: all Light have w = 4, |A c0 ∩ W1| <= 1 => |A c0 ∩ W0| = 2 => BOTH s, f2 ∈ F have d4 = 1!
        have hA0_W1_le1 : (ctx.A c0 |>.filter fun v => ctx.d4 v = 1).card ≤ 1 := by
          by_contra h2
          have := (ctx.heavy_a_le1_F_lb (ctx.hAsub c0) hA0_disjF hA0_notSL).2 haH1 (by omega); omega
        have hW0_2 : (ctx.P.filter fun v => ctx.d4 v = 0).card ≤ 2 := by have := ctx.two_W0P_add_P_le9; omega
        have hA0_W0_2 : (ctx.A c0 |>.filter fun v => ctx.d4 v = 0).card = 2 := by
          have hu : (ctx.A c0 |>.filter fun v => ctx.d4 v = 0) ∪ (ctx.A c0 |>.filter fun v => ctx.d4 v = 1) = ctx.A c0 := by
            ext v; simp only [mem_union, mem_filter]; constructor
            · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
            · intro hv; have := ctx.P_q_le3 (ctx.hAsub c0 hv); by_cases h0 : ctx.d4 v = 0; exact Or.inl ⟨hv, h0⟩; exact Or.inr ⟨hv, by omega⟩
          have hd : Disjoint (ctx.A c0 |>.filter fun v => ctx.d4 v = 0) (ctx.A c0 |>.filter fun v => ctx.d4 v = 1) :=
            disjoint_left.mpr fun v h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
          have hsp := card_union_of_disjoint hd; rw [hu, hA0_3] at hsp
          have hle := card_le_card (fun v hv => mem_filter.mpr ⟨ctx.hAsub c0 (mem_filter.mp hv).1, (mem_filter.mp hv).2⟩ :
            (ctx.A c0 |>.filter fun v => ctx.d4 v = 0) ⊆ ctx.P.filter fun v => ctx.d4 v = 0)
          omega
        have hF_d4_1 : ∀ f ∈ ctx.F, ctx.d4 f = 1 := fun f hfF => by
          by_contra hne
          have h0 : ctx.d4 f = 0 := by have := ctx.P_q_le3 (ctx.hFsub hfF); omega
          have hsub : insert f (ctx.A c0 |>.filter fun v => ctx.d4 v = 0) ⊆ ctx.P.filter fun v => ctx.d4 v = 0 :=
            insert_subset (mem_filter.mpr ⟨ctx.hFsub hfF, h0⟩)
              (fun v hv => mem_filter.mpr ⟨ctx.hAsub c0 (mem_filter.mp hv).1, (mem_filter.mp hv).2⟩)
          have hnf : f ∉ (ctx.A c0 |>.filter fun v => ctx.d4 v = 0) := fun h => disjoint_left.mp hA0_disjF (mem_filter.mp h).1 hfF
          have := card_le_card hsub; rw [card_insert_of_notMem hnf, hA0_W0_2] at this; omega
        have hds9 : ctx.d2 ctx.s = 9 ∧ ctx.d3 ctx.s = 0 ∧ ctx.need ctx.s = 3 := by
          have hd4 := hF_d4_1 ctx.s ctx.hsF; have h12 := ctx.deg12 ctx.s
          have hnd := ctx.hneed_def ctx.s; rw [if_pos (ctx.hFsub ctx.hsF), if_pos ctx.hsF] at hnd
          change ctx.need ctx.s = ctx.d2 ctx.s - 6 at hnd; omega
        have hallL_w4 : ∀ cL ∈ ctx.Light, ctx.w cL = 4 := fun cL hcL => by
          have ha_sp : ∑ c ∈ ctx.Light, ctx.a c + ∑ c ∈ ctx.Heavy, ctx.a c = 5 := by rw [← sum_union hdLH, huLH]; exact ctx.hsum_a
          by_contra hne
          have ha0 : ctx.a cL = 0 := by have := ctx.hw_ab cL; have := ctx.hw_ge3 cL; have := (mem_filter.mp hcL).2; omega
          have hsp := add_sum_erase ctx.Light ctx.a hcL
          have her : ∑ c ∈ ctx.Light.erase cL, ctx.a c ≤ 3 := by
            calc _ ≤ ∑ _c ∈ ctx.Light.erase cL, 1 := sum_le_sum fun c hc => by
                  have := ctx.hlight_sing c (mem_filter.mp (mem_of_mem_erase hc)).2; have := ctx.hcnt_ab c; omega
              _ = 3 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hcL, hL4]
          omega
        by_cases hexE : ∃ cH6 ∈ ctx.Heavy, ctx.w cH6 = 6 ∧ ctx.A cH6 = ∅
        · obtain ⟨cH6, hcH6_H, hwH6, hAH6_0⟩ := hexE
          have hs_not_UL8 : ∀ c ∈ UL8, ctx.s ∉ ctx.A c := fun c hc8 hsA =>
            ctx.no_d3_0_of_empty_w6 hsA (mem_filter.mp hc8).2 hwH6 hAH6_0 hds9.2.1 (by omega)
          have hsubH : univ.filter (fun c : Fin 7 => ctx.s ∈ ctx.A c) ⊆ ctx.Heavy.erase cH6 := fun c hc => by
            have hsA := (mem_filter.mp hc).2
            rcases ctx.hw_split c with h4 | h6
            · exfalso
              have hcL : c ∈ ctx.Light := mem_filter.mpr ⟨mem_univ c, h4⟩
              have hcU := hLout hcL
              by_cases h8 : 8 ≤ ctx.W c
              · exact hs_not_UL8 c (mem_filter.mpr ⟨mem_inter.mpr ⟨hcU, hcL⟩, h8⟩) hsA
              · exact (ctx.stuck_W7_char hcU (by have := ctx.all_W_ge7 hno c hcU; omega) (hno c hcU) ctx.s hsA).2.1 ctx.hsF
            · exact mem_erase.mpr ⟨fun h => by rw [h, hAH6_0] at hsA; exact notMem_empty _ hsA, mem_filter.mpr ⟨mem_univ c, h6⟩⟩
          have hc := card_le_card hsubH; rw [ctx.hAdeg ctx.s (ctx.hFsub ctx.hsF), card_erase_of_mem hcH6_H, hH3] at hc; omega
        · -- BOTH w = 6 Heavy colors are nonempty => ∑_H |A| >= 2, UL8 + ∑_H |A| <= 4!
          push Not at hexE
          have h2w6 := ctx.heavy3_two_w6_of_a1 hH3 haH1
          obtain ⟨cH1, hcH1, cH2, hcH2, hneH⟩ := one_lt_card.mp (by omega : 1 < (ctx.Heavy.filter fun c => ctx.w c = 6).card)
          have hA1_pos : 1 ≤ (ctx.A cH1).card := card_pos.mpr (hexE cH1 (mem_filter.mp hcH1).1 (mem_filter.mp hcH1).2)
          have hA2_pos : 1 ≤ (ctx.A cH2).card := card_pos.mpr (hexE cH2 (mem_filter.mp hcH2).1 (mem_filter.mp hcH2).2)
          have hsub12 : ({cH1, cH2} : Finset (Fin 7)) ⊆ ctx.Heavy := insert_subset (mem_filter.mp hcH1).1 (singleton_subset_iff.mpr (mem_filter.mp hcH2).1)
          have hHA_ge2 : 2 ≤ ∑ c ∈ ctx.Heavy, (ctx.A c).card := by
            have := sum_le_sum_of_subset (f := fun c => (ctx.A c).card) hsub12; rw [sum_pair hneH] at this; omega
          obtain ⟨f2, hf2F, hf2ne⟩ := exists_mem_ne (by omega : 1 < ctx.F.card) ctx.s
          have hF_pair : ctx.F = {ctx.s, f2} :=
            (eq_of_subset_of_card_le (insert_subset ctx.hsF (singleton_subset_iff.mpr hf2F)) (by rw [card_pair hf2ne.symm, hF2eq])).symm
          have hf2_nd_ge1 : 1 ≤ ctx.need f2 := by
            have hd4 := hF_d4_1 f2 hf2F; have h12 := ctx.deg12 f2; have hq := ctx.P_q_le3 (ctx.hFsub hf2F)
            have hnd := ctx.hneed_def f2; rw [if_pos (ctx.hFsub hf2F), if_pos hf2F] at hnd
            change ctx.need f2 = ctx.d2 f2 - 6 at hnd; omega
          have hsumA0_le10 : ∑ v ∈ ctx.A c0, ctx.need v ≤ 10 := by
            have hu : (ctx.A c0 |>.filter fun v => ctx.d4 v = 0) ∪ (ctx.A c0 |>.filter fun v => ctx.d4 v = 1) = ctx.A c0 := by
              ext v; simp only [mem_union, mem_filter]; constructor
              · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
              · intro hv; have := ctx.P_q_le3 (ctx.hAsub c0 hv); by_cases h0 : ctx.d4 v = 0; exact Or.inl ⟨hv, h0⟩; exact Or.inr ⟨hv, by omega⟩
            have hd : Disjoint (ctx.A c0 |>.filter fun v => ctx.d4 v = 0) (ctx.A c0 |>.filter fun v => ctx.d4 v = 1) :=
              disjoint_left.mpr fun v h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
            have hsp : ∑ v ∈ ctx.A c0, ctx.need v =
                ∑ v ∈ ctx.A c0 |>.filter (fun v => ctx.d4 v = 0), ctx.need v +
                ∑ v ∈ ctx.A c0 |>.filter (fun v => ctx.d4 v = 1), ctx.need v := by conv_lhs => rw [← hu]; exact sum_union hd
            have h0 : ∑ v ∈ ctx.A c0 |>.filter (fun v => ctx.d4 v = 0), ctx.need v ≤ 6 := by
              calc _ ≤ ∑ _v ∈ ctx.A c0 |>.filter (fun v => ctx.d4 v = 0), 3 := sum_le_sum fun v hv => by
                    have hle := ctx.hsmax v (ctx.hAsub c0 (mem_filter.mp hv).1); change ctx.d2 v ≤ ctx.d2 ctx.s at hle
                    have h12 := ctx.deg12 v; have hd0 := (mem_filter.mp hv).2
                    have hnd := ctx.hneed_def v; rw [if_pos (ctx.hAsub c0 (mem_filter.mp hv).1), if_neg (hst0 v (mem_filter.mp hv).1).2.1] at hnd
                    change ctx.need v = ctx.d2 v - 5 at hnd; omega
                _ = 6 := by rw [sum_const, smul_eq_mul, hA0_W0_2]
            have h1 : ∑ v ∈ ctx.A c0 |>.filter (fun v => ctx.d4 v = 1), ctx.need v ≤ 4 := by
              calc _ ≤ ∑ _v ∈ ctx.A c0 |>.filter (fun v => ctx.d4 v = 1), 4 := sum_le_sum fun v hv => by
                    have hle := ctx.hsmax v (ctx.hAsub c0 (mem_filter.mp hv).1); change ctx.d2 v ≤ ctx.d2 ctx.s at hle
                    have hnd := ctx.hneed_def v; rw [if_pos (ctx.hAsub c0 (mem_filter.mp hv).1), if_neg (hst0 v (mem_filter.mp hv).1).2.1] at hnd
                    change ctx.need v = ctx.d2 v - 5 at hnd; omega
                _ ≤ 4 := by rw [sum_const, smul_eq_mul]; omega
            omega
          have hsum_F_eq : ∑ f ∈ ctx.F, ctx.need f = ctx.need ctx.s + ctx.need f2 := by rw [hF_pair, sum_pair hf2ne.symm]
          have hspP : ∑ v ∈ ctx.P, ctx.need v = ∑ v ∈ ctx.A c0, ctx.need v + ∑ f ∈ ctx.F, ctx.need f := by
            rw [← sum_union hA0_disjF, hA0_eqPF, sdiff_union_of_subset ctx.hFsub]
          have hF_in_all : ctx.need ctx.s + ctx.need f2 ≤ 2 * UL8.card + ∑ c ∈ ctx.Heavy, (ctx.A c).card := by
            have h1 := hF_in_UL8_H ctx.s ctx.hsF
            have h2 := hF_in_UL8_H f2 hf2F
            have hH12 : (ctx.Heavy.filter fun c => ctx.s ∈ ctx.A c).card + (ctx.Heavy.filter fun c => f2 ∈ ctx.A c).card ≤
                ∑ c ∈ ctx.Heavy, (ctx.A c).card := by
              calc _ = ∑ c ∈ ctx.Heavy, ((if ctx.s ∈ ctx.A c then 1 else 0) + (if f2 ∈ ctx.A c then 1 else 0)) := by
                    rw [sum_add_distrib, sum_boole, sum_boole, Nat.cast_id, Nat.cast_id]
                _ ≤ ∑ c ∈ ctx.Heavy, (ctx.A c).card := sum_le_sum fun c _ => by
                    split_ifs with hs1 hf1 hf2'
                    · have hsub : ({ctx.s, f2} : Finset (Fin 13)) ⊆ ctx.A c := insert_subset hs1 (singleton_subset_iff.mpr hf1)
                      have := card_le_card hsub; rw [card_pair hf2ne.symm] at this; exact this
                    · exact card_pos.mpr ⟨ctx.s, hs1⟩
                    · exact card_pos.mpr ⟨f2, hf2'⟩
                    · omega
            omega
          have hsav_of_w6_1 : ∀ cH ∈ ctx.Heavy, ctx.w cH = 6 → (ctx.A cH).card = 1 → ∀ f ∈ ctx.F, f ∈ ctx.A cH → 1 ≤ ctx.saved U f :=
            fun cH _ hw6 h1 f hfF hfA => by
              have hcHU : cH ∉ U := fun hU => by
                have hW7 : ctx.W cH = 7 := by dsimp only [W]; omega
                exact (ctx.stuck_W7_char hU hW7 (hno cH hU) f hfA).2.1 hfF
              exact card_pos.mpr ⟨cH, mem_filter.mpr ⟨mem_univ cH, hcHU, hfA⟩⟩
          by_cases hUL8_2 : UL8.card = 2
          · have hHA_2 : ∑ c ∈ ctx.Heavy, (ctx.A c).card = 2 := by omega
            have hsw := ctx.sumW_eq_need
            have hf2_3 : ctx.need f2 = 3 := by
              have hle := ctx.hsmax f2 (ctx.hFsub hf2F); change ctx.d2 f2 ≤ ctx.d2 ctx.s at hle
              have hnd := ctx.hneed_def f2; rw [if_pos (ctx.hFsub hf2F), if_pos hf2F] at hnd
              change ctx.need f2 = ctx.d2 f2 - 6 at hnd; omega
            have hH_s_pos : 1 ≤ (ctx.Heavy.filter fun c => ctx.s ∈ ctx.A c).card := by have := hF_in_UL8_H ctx.s ctx.hsF; omega
            have hA1_1 : (ctx.A cH1).card = 1 := by
              have := sum_le_sum_of_subset (f := fun c => (ctx.A c).card) hsub12; rw [sum_pair hneH] at this; omega
            have hA2_1 : (ctx.A cH2).card = 1 := by
              have := sum_le_sum_of_subset (f := fun c => (ctx.A c).card) hsub12; rw [sum_pair hneH] at this; omega
            have hH3_0 : ∀ c ∈ ctx.Heavy, c ≠ cH1 → c ≠ cH2 → ctx.A c = ∅ := fun c hcH hne1 hne2 => by
              rw [← card_eq_zero]
              have hsub3 : ({c, cH1, cH2} : Finset (Fin 7)) ⊆ ctx.Heavy := insert_subset hcH hsub12
              have hle := sum_le_sum_of_subset (f := fun x => (ctx.A x).card) hsub3
              rw [sum_insert (by simp [hne1, hne2]), sum_pair hneH] at hle; omega
            obtain ⟨cHs, hcHs⟩ := card_pos.mp hH_s_pos
            have hcHs_H := (mem_filter.mp hcHs).1; have hs_AHs := (mem_filter.mp hcHs).2
            have hsav_s : 1 ≤ ctx.saved U ctx.s := by
              by_cases h1 : cHs = cH1
              · exact hsav_of_w6_1 cH1 (mem_filter.mp hcH1).1 (mem_filter.mp hcH1).2 hA1_1 ctx.s ctx.hsF (h1 ▸ hs_AHs)
              · by_cases h2 : cHs = cH2
                · exact hsav_of_w6_1 cH2 (mem_filter.mp hcH2).1 (mem_filter.mp hcH2).2 hA2_1 ctx.s ctx.hsF (h2 ▸ hs_AHs)
                · exfalso; rw [hH3_0 cHs hcHs_H h1 h2] at hs_AHs; exact notMem_empty _ hs_AHs
            have hF_sub_c1 : ctx.F ⊆ ctx.A c1 := by
              have hs_c1 : ctx.s ∈ ctx.A c1 := by
                by_contra hns
                have hle : ctx.need ctx.s + ctx.need f2 ≤ 5 := by
                  have hsub : univ.filter (fun c : Fin 7 => ctx.s ∈ ctx.A c) ⊆ (UL8.erase c1) ∪ (ctx.Heavy.filter fun c => ctx.s ∈ ctx.A c) := fun c hc => by
                    have hsA := (mem_filter.mp hc).2
                    rcases ctx.hw_split c with h4 | h6
                    · have hcL : c ∈ ctx.Light := mem_filter.mpr ⟨mem_univ c, h4⟩
                      have hcU := hLout hcL
                      have hW8 : 8 ≤ ctx.W c := by
                        by_contra hlt; exact (ctx.stuck_W7_char hcU (by have := ctx.all_W_ge7 hno c hcU; omega) (hno c hcU) ctx.s hsA).2.1 ctx.hsF
                      exact mem_union_left _ (mem_erase.mpr ⟨fun h => hns (h ▸ hsA), mem_filter.mpr ⟨mem_inter.mpr ⟨hcU, hcL⟩, hW8⟩⟩)
                    · exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ c, h6⟩, hsA⟩)
                  have hc1' := (card_le_card hsub).trans (card_union_le _ _)
                  rw [ctx.hAdeg ctx.s (ctx.hFsub ctx.hsF), card_erase_of_mem hc1_UL8] at hc1'
                  have h2 := hF_in_UL8_H f2 hf2F
                  have hH12 : (ctx.Heavy.filter fun c => ctx.s ∈ ctx.A c).card + (ctx.Heavy.filter fun c => f2 ∈ ctx.A c).card ≤
                      ∑ c ∈ ctx.Heavy, (ctx.A c).card := by
                    calc _ = ∑ c ∈ ctx.Heavy, ((if ctx.s ∈ ctx.A c then 1 else 0) + (if f2 ∈ ctx.A c then 1 else 0)) := by
                          rw [sum_add_distrib, sum_boole, sum_boole, Nat.cast_id, Nat.cast_id]
                      _ ≤ ∑ c ∈ ctx.Heavy, (ctx.A c).card := sum_le_sum fun c _ => by
                          split_ifs with h1 h2 h3
                          · have := card_le_card (insert_subset h1 (singleton_subset_iff.mpr h2)); rw [card_pair hf2ne.symm] at this; exact this
                          · exact card_pos.mpr ⟨ctx.s, h1⟩
                          · exact card_pos.mpr ⟨f2, h3⟩
                          · omega
                  omega
                omega
              have hf2_c1 : f2 ∈ ctx.A c1 := by
                by_contra hnf
                have hle : ctx.need ctx.s + ctx.need f2 ≤ 5 := by
                  have hsub : univ.filter (fun c : Fin 7 => f2 ∈ ctx.A c) ⊆ (UL8.erase c1) ∪ (ctx.Heavy.filter fun c => f2 ∈ ctx.A c) := fun c hc => by
                    have hfA := (mem_filter.mp hc).2
                    rcases ctx.hw_split c with h4 | h6
                    · have hcL : c ∈ ctx.Light := mem_filter.mpr ⟨mem_univ c, h4⟩
                      have hcU := hLout hcL
                      have hW8 : 8 ≤ ctx.W c := by
                        by_contra hlt; exact (ctx.stuck_W7_char hcU (by have := ctx.all_W_ge7 hno c hcU; omega) (hno c hcU) f2 hfA).2.1 hf2F
                      exact mem_union_left _ (mem_erase.mpr ⟨fun h => hnf (h ▸ hfA), mem_filter.mpr ⟨mem_inter.mpr ⟨hcU, hcL⟩, hW8⟩⟩)
                    · exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ c, h6⟩, hfA⟩)
                  have hc2' := (card_le_card hsub).trans (card_union_le _ _)
                  rw [ctx.hAdeg f2 (ctx.hFsub hf2F), card_erase_of_mem hc1_UL8] at hc2'
                  have h1 := hF_in_UL8_H ctx.s ctx.hsF
                  have hH12 : (ctx.Heavy.filter fun c => ctx.s ∈ ctx.A c).card + (ctx.Heavy.filter fun c => f2 ∈ ctx.A c).card ≤
                      ∑ c ∈ ctx.Heavy, (ctx.A c).card := by
                    calc _ = ∑ c ∈ ctx.Heavy, ((if ctx.s ∈ ctx.A c then 1 else 0) + (if f2 ∈ ctx.A c then 1 else 0)) := by
                          rw [sum_add_distrib, sum_boole, sum_boole, Nat.cast_id, Nat.cast_id]
                      _ ≤ ∑ c ∈ ctx.Heavy, (ctx.A c).card := sum_le_sum fun c _ => by
                          split_ifs with h1 h2 h3
                          · have := card_le_card (insert_subset h1 (singleton_subset_iff.mpr h2)); rw [card_pair hf2ne.symm] at this; exact this
                          · exact card_pos.mpr ⟨ctx.s, h1⟩
                          · exact card_pos.mpr ⟨f2, h3⟩
                          · omega
                  omega
                omega
              rw [hF_pair]; exact insert_subset hs_c1 (singleton_subset_iff.mpr hf2_c1)
            have := hno_F_saved c1 hc1_UL8 hF_sub_c1 ctx.s ctx.hsF; omega
          · -- |UL8| = 1 (UL8 = {c1}, ∑_H |A| = 2 or 3)!
            have hUL8_1 : UL8.card = 1 := by omega
            have hUL8_sing : UL8 = {c1} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hc1_UL8) (by rw [card_singleton, hUL8_1])).symm
            have hsw := ctx.sumW_eq_need
            by_cases hHA_3 : ∑ c ∈ ctx.Heavy, (ctx.A c).card = 3
            · -- sumW = 51, ∑_P need = 16 => need s + need f2 >= 6, contradicting <= 2*1 + 3 = 5!
              omega
            · -- ∑_H |A| = 2 => |A cH1| = |A cH2| = 1, 3rd Heavy empty; need s = 3 forces s ∈ A c1, s ∈ A cH1, s ∈ A cH2;
              have hHA_2 : ∑ c ∈ ctx.Heavy, (ctx.A c).card = 2 := by omega
              have hA1_1 : (ctx.A cH1).card = 1 := by
                have := sum_le_sum_of_subset (f := fun c => (ctx.A c).card) hsub12; rw [sum_pair hneH] at this; omega
              have hA2_1 : (ctx.A cH2).card = 1 := by
                have := sum_le_sum_of_subset (f := fun c => (ctx.A c).card) hsub12; rw [sum_pair hneH] at this; omega
              have hHs_eq2 : (ctx.Heavy.filter fun c => ctx.s ∈ ctx.A c).card = 2 := by
                have := hF_in_UL8_H ctx.s ctx.hsF; have := hH_f_le ctx.s; omega
              have hs_c1 : ctx.s ∈ ctx.A c1 := by
                by_contra hns
                have hsub : univ.filter (fun c : Fin 7 => ctx.s ∈ ctx.A c) ⊆ ctx.Heavy.filter fun c => ctx.s ∈ ctx.A c := fun c hc => by
                  have hsA := (mem_filter.mp hc).2
                  rcases ctx.hw_split c with h4 | h6
                  · exfalso
                    have hcL : c ∈ ctx.Light := mem_filter.mpr ⟨mem_univ c, h4⟩
                    have hcU := hLout hcL
                    by_cases h8 : 8 ≤ ctx.W c
                    · have hEq : c = c1 := mem_singleton.mp (hUL8_sing ▸ mem_filter.mpr ⟨mem_inter.mpr ⟨hcU, hcL⟩, h8⟩)
                      exact hns (hEq ▸ hsA)
                    · exact (ctx.stuck_W7_char hcU (by have := ctx.all_W_ge7 hno c hcU; omega) (hno c hcU) ctx.s hsA).2.1 ctx.hsF
                  · exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ c, h6⟩, hsA⟩
                have := card_le_card hsub; rw [ctx.hAdeg ctx.s (ctx.hFsub ctx.hsF)] at this; omega
              have hH_sub_s : ∀ c ∈ ctx.Heavy, ctx.A c ⊆ {ctx.s} := fun c hcH => by
                by_cases hsA : ctx.s ∈ ctx.A c
                · have h1 : (ctx.A c).card = 1 := by
                    by_contra hne1
                    have hge2 : 2 ≤ (ctx.A c).card := by have := card_pos.mpr ⟨ctx.s, hsA⟩; omega
                    obtain ⟨c', hc', hne'⟩ := exists_mem_ne (by omega : 1 < (ctx.Heavy.filter fun x => ctx.s ∈ ctx.A x).card) c
                    have hsub2 : ({c, c'} : Finset (Fin 7)) ⊆ ctx.Heavy := insert_subset hcH (singleton_subset_iff.mpr (mem_filter.mp hc').1)
                    have hle := sum_le_sum_of_subset (f := fun x => (ctx.A x).card) hsub2
                    rw [sum_pair hne'.symm] at hle; have := card_pos.mpr ⟨ctx.s, (mem_filter.mp hc').2⟩; omega
                  exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr hsA) (by rw [card_singleton]; omega)).symm.subset
                · have h0 : (ctx.A c).card = 0 := by
                    have hdisj : Disjoint (ctx.Heavy.filter fun x => ctx.s ∈ ctx.A x) {c} :=
                      disjoint_singleton_right.mpr (fun h => hsA (mem_filter.mp h).2)
                    have hsub : (ctx.Heavy.filter fun x => ctx.s ∈ ctx.A x) ∪ {c} ⊆ ctx.Heavy :=
                      union_subset (filter_subset _ _) (singleton_subset_iff.mpr hcH)
                    have hle := sum_le_sum_of_subset (f := fun x => (ctx.A x).card) hsub
                    rw [sum_union hdisj, sum_singleton] at hle
                    have h2 : 2 ≤ ∑ x ∈ ctx.Heavy.filter (fun x => ctx.s ∈ ctx.A x), (ctx.A x).card := by
                      calc 2 = ∑ _x ∈ ctx.Heavy.filter (fun x => ctx.s ∈ ctx.A x), 1 := by simp [hHs_eq2]
                        _ ≤ _ := sum_le_sum fun x hx => card_pos.mpr ⟨ctx.s, (mem_filter.mp hx).2⟩
                    omega
                  rw [card_eq_zero.mp h0]; exact empty_subset _
              have hs_in_H1 : ctx.s ∈ ctx.A cH1 := by
                obtain ⟨v, hv⟩ := card_pos.mp hA1_pos
                have := mem_singleton.mp (hH_sub_s cH1 (mem_filter.mp hcH1).1 hv); exact this ▸ hv
              have hsav_s := hsav_of_w6_1 cH1 (mem_filter.mp hcH1).1 (mem_filter.mp hcH1).2 hA1_1 ctx.s ctx.hsF hs_in_H1
              have hf2_c1 : f2 ∈ ctx.A c1 := by
                by_contra hnf
                have h0 : ctx.need f2 = 0 := by
                  rw [← ctx.hAdeg f2 (ctx.hFsub hf2F), card_eq_zero, eq_empty_iff_forall_notMem]
                  intro c hc; have hfA := (mem_filter.mp hc).2
                  rcases ctx.hw_split c with h4 | h6
                  · have hcL : c ∈ ctx.Light := mem_filter.mpr ⟨mem_univ c, h4⟩
                    have hcU := hLout hcL
                    by_cases h8 : 8 ≤ ctx.W c
                    · have hEq : c = c1 := mem_singleton.mp (hUL8_sing ▸ (mem_filter.mpr ⟨mem_inter.mpr ⟨hcU, hcL⟩, h8⟩ : c ∈ UL8))
                      exact hnf (hEq ▸ hfA)
                    · exact (ctx.stuck_W7_char hcU (by have := ctx.all_W_ge7 hno c hcU; omega) (hno c hcU) f2 hfA).2.1 hf2F
                  · exact hf2ne (mem_singleton.mp (hH_sub_s c (mem_filter.mpr ⟨mem_univ c, h6⟩) hfA))
                omega
              have hF_sub_c1 : ctx.F ⊆ ctx.A c1 := by rw [hF_pair]; exact insert_subset hs_c1 (singleton_subset_iff.mpr hf2_c1)
              have := hno_F_saved c1 hc1_UL8 hF_sub_c1 ctx.s ctx.hsF; omega
      · -- a_H = 2: 3 <= need s <= UL8 + ∑_H |A| <= 3 => need s = 3 (d2 s = 9, d3 s = 0), s ∈ A c1, A cH ⊆ {s},
        have haH2 : ∑ c ∈ ctx.Heavy, ctx.a c = 2 := by omega
        have hns_3 : ctx.need ctx.s = 3 := by omega
        have hds9 : ctx.d2 ctx.s = 9 ∧ ctx.d3 ctx.s = 0 := by
          have hnd := ctx.hneed_def ctx.s; rw [if_pos (ctx.hFsub ctx.hsF), if_pos ctx.hsF] at hnd
          change ctx.need ctx.s = ctx.d2 ctx.s - 6 at hnd; have := ctx.deg12 ctx.s; have := ctx.P_q_le3 (ctx.hFsub ctx.hsF); omega
        have hsum_eq3 : UL8.card + ∑ c ∈ ctx.Heavy, (ctx.A c).card = 3 := by omega
        have hs_in_UL8 : ∀ c ∈ UL8, ctx.s ∈ ctx.A c := fun c hc8 => by
          by_contra hns
          have hsub : univ.filter (fun x : Fin 7 => ctx.s ∈ ctx.A x) ⊆ (UL8.erase c) ∪ (ctx.Heavy.filter fun x => ctx.s ∈ ctx.A x) := fun x hx => by
            have hsA := (mem_filter.mp hx).2
            rcases ctx.hw_split x with h4 | h6
            · have hxL : x ∈ ctx.Light := mem_filter.mpr ⟨mem_univ x, h4⟩
              have hxU := hLout hxL
              have hW8 : 8 ≤ ctx.W x := by
                by_contra hlt; exact (ctx.stuck_W7_char hxU (by have := ctx.all_W_ge7 hno x hxU; omega) (hno x hxU) ctx.s hsA).2.1 ctx.hsF
              exact mem_union_left _ (mem_erase.mpr ⟨fun h => hns (h ▸ hsA), mem_filter.mpr ⟨mem_inter.mpr ⟨hxU, hxL⟩, hW8⟩⟩)
            · exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ x, h6⟩, hsA⟩)
          have hc' := (card_le_card hsub).trans (card_union_le _ _)
          rw [ctx.hAdeg ctx.s (ctx.hFsub ctx.hsF), card_erase_of_mem hc8] at hc'
          have := hH_f_le ctx.s; omega
        have h1w6 := ctx.heavy3_one_w6_of_a2 hH3 haH2
        obtain ⟨cH6, hcH6⟩ := card_pos.mp h1w6
        have hcH6_H := (mem_filter.mp hcH6).1; have hwH6 := (mem_filter.mp hcH6).2
        by_cases hAH6_0 : ctx.A cH6 = ∅
        · exact ctx.no_d3_0_of_empty_w6 (hs_in_UL8 c1 hc1_UL8) hW1_8 hwH6 hAH6_0 hds9.2 (by omega)
        · -- A cH6 ≠ empty => |A cH6| = 1 and s ∈ A cH6 (else (Heavy.filter (s ∈ A)).card < ∑_H |A|)!
          have hH_eq : (ctx.Heavy.filter fun c => ctx.s ∈ ctx.A c).card = ∑ c ∈ ctx.Heavy, (ctx.A c).card := by
            have := hF_in_UL8_H ctx.s ctx.hsF; have := hH_f_le ctx.s; omega
          have hs_AH6 : ctx.s ∈ ctx.A cH6 ∧ (ctx.A cH6).card = 1 := by
            have hpos : 1 ≤ (ctx.A cH6).card := card_pos.mpr (nonempty_iff_ne_empty.mpr hAH6_0)
            have hsum_diff : ∑ c ∈ ctx.Heavy, ((ctx.A c).card - (if ctx.s ∈ ctx.A c then 1 else 0)) = 0 := by
              have hle : ∀ c ∈ ctx.Heavy, (if ctx.s ∈ ctx.A c then 1 else 0) ≤ (ctx.A c).card := fun c _ => by
                split_ifs with hsA; exact card_pos.mpr ⟨ctx.s, hsA⟩; omega
              have h1 := sum_tsub_distrib ctx.Heavy hle
              rw [sum_boole, Nat.cast_id] at h1; omega
            have hc0_d := (sum_eq_zero_iff.mp hsum_diff) cH6 hcH6_H
            split_ifs at hc0_d with hsA
            · exact ⟨hsA, by omega⟩
            · omega
          have hcH6_nU : cH6 ∉ U := fun hU => by
            have hW7 : ctx.W cH6 = 7 := by dsimp only [W]; omega
            exact (ctx.stuck_W7_char hU hW7 (hno cH6 hU) ctx.s hs_AH6.1).2.1 ctx.hsF
          have hsav_s : 1 ≤ ctx.saved U ctx.s := card_pos.mpr ⟨cH6, mem_filter.mpr ⟨mem_univ cH6, hcH6_nU, hs_AH6.1⟩⟩
          have hex_w3 : ∃ cL ∈ ctx.Light, ctx.w cL = 3 := by
            by_contra hall; push Not at hall
            have haL4 : ∑ c ∈ ctx.Light, ctx.a c = 4 := by
              calc _ = ∑ _c ∈ ctx.Light, 1 := sum_congr rfl fun c hc => by
                    have := hall c hc; have := ctx.hw_ab c; have := ctx.hw_ge3 c; have := (mem_filter.mp hc).2; omega
                _ = 4 := by simp [hL4]
            have ha_sp : ∑ c ∈ ctx.Light, ctx.a c + ∑ c ∈ ctx.Heavy, ctx.a c = 5 := by rw [← sum_union hdLH, huLH]; exact ctx.hsum_a
            omega
          obtain ⟨cw3, hcw3L, hww3⟩ := hex_w3
          have hcw3U : cw3 ∈ U := hLout hcw3L
          have hcw3_UL8 : cw3 ∈ UL8 := by
            refine mem_filter.mpr ⟨mem_inter.mpr ⟨hcw3U, hcw3L⟩, ?_⟩
            by_contra hlt
            have hW7 : ctx.W cw3 = 7 := by have := ctx.all_W_ge7 hno cw3 hcw3U; omega
            have h4 : (ctx.A cw3).card = 4 := by dsimp only [W] at hW7; omega
            have hdisj : Disjoint (ctx.A cw3) ctx.F := disjoint_left.mpr fun v hv hf =>
              (ctx.stuck_W7_char hcw3U hW7 (hno cw3 hcw3U) v hv).2.1 hf
            have hc := card_le_card (union_subset (ctx.hAsub cw3) ctx.hFsub)
            rw [card_union_of_disjoint hdisj] at hc; omega
          have hW8_w3 := hUL8_eq8 cw3 hcw3_UL8
          have hAw3_P : ctx.A cw3 = ctx.P := eq_of_subset_of_card_le (ctx.hAsub cw3) (by dsimp only [W] at hW8_w3; omega)
          have := hno_F_saved cw3 hcw3_UL8 (hAw3_P.symm ▸ ctx.hFsub) ctx.s ctx.hsF; omega
    · -- Subcase 3b: P = 6, Light ⊆ U!
      have h50 := ctx.sumW_P6 hP6eq
      have hW0_1 : (ctx.P.filter fun v => ctx.d4 v = 0).card ≤ 1 := by have := ctx.two_W0P_add_P_le9; omega
      have hsum48_of_ds8 : ctx.d2 ctx.s ≤ 8 → ∑ c : Fin 7, ctx.W c ≤ 48 := fun hds8 => by
        have hsumP_13 : ∑ v ∈ ctx.P, ctx.need v ≤ 13 := by
          have hu : (ctx.P.filter fun v => ctx.d4 v = 1) ∪ (ctx.P.filter fun v => ctx.d4 v = 0) = ctx.P := by
            ext v; simp only [mem_union, mem_filter]; constructor
            · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
            · intro hv; have := ctx.P_q_le3 hv; by_cases h0 : ctx.d4 v = 0; exact Or.inr ⟨hv, h0⟩; exact Or.inl ⟨hv, by omega⟩
          have hd : Disjoint (ctx.P.filter fun v => ctx.d4 v = 1) (ctx.P.filter fun v => ctx.d4 v = 0) :=
            disjoint_left.mpr fun v h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
          have hsp : ∑ v ∈ ctx.P, ctx.need v =
              ∑ v ∈ ctx.P.filter (fun v => ctx.d4 v = 1), ctx.need v +
              ∑ v ∈ ctx.P.filter (fun v => ctx.d4 v = 0), ctx.need v := by conv_lhs => rw [← hu]; exact sum_union hd
          have h1 : ∑ v ∈ ctx.P.filter (fun v => ctx.d4 v = 1), ctx.need v ≤ 2 * (ctx.P.filter fun v => ctx.d4 v = 1).card := by
            calc _ ≤ ∑ _v ∈ ctx.P.filter (fun v => ctx.d4 v = 1), 2 := sum_le_sum fun v hv => by
                  have hvP := (mem_filter.mp hv).1; have hd41 := (mem_filter.mp hv).2
                  have hle := ctx.hsmax v hvP; change ctx.d2 v ≤ ctx.d2 ctx.s at hle
                  have h12 := ctx.deg12 v; have hnd := ctx.hneed_def v; rw [if_pos hvP] at hnd
                  change ctx.need v = if v ∈ ctx.F then ctx.d2 v - 6 else ctx.d2 v - 5 at hnd
                  split_ifs at hnd <;> omega
              _ = _ := by simp [mul_comm]
          have h0 : ∑ v ∈ ctx.P.filter (fun v => ctx.d4 v = 0), ctx.need v ≤ 3 * (ctx.P.filter fun v => ctx.d4 v = 0).card := by
            calc _ ≤ ∑ _v ∈ ctx.P.filter (fun v => ctx.d4 v = 0), 3 := sum_le_sum fun v hv => by
                  have hvP := (mem_filter.mp hv).1
                  have hle := ctx.hsmax v hvP; change ctx.d2 v ≤ ctx.d2 ctx.s at hle
                  have hnd := ctx.hneed_def v; rw [if_pos hvP] at hnd
                  change ctx.need v = if v ∈ ctx.F then ctx.d2 v - 6 else ctx.d2 v - 5 at hnd
                  split_ifs at hnd <;> omega
              _ = _ := by simp [mul_comm]
          have hcs := card_union_of_disjoint hd; rw [hu, hP6eq] at hcs; omega
        have hsw := ctx.sumW_eq_need; omega
      have hns_ub := (hF_in_UL8_H ctx.s ctx.hsF).trans (Nat.add_le_add_left (hH_f_le ctx.s) _)
      by_cases haH1 : ∑ c ∈ ctx.Heavy, ctx.a c = 1
      · -- a_H = 1: if ∑_H |A| = 0 => no_two_empty_w6_of_A3 on c1; else sumW >= 49 => need s >= 3 => sumW = 50, UL8 + ∑_H |A| = 3!
        by_cases hHA0 : ∑ c ∈ ctx.Heavy, (ctx.A c).card = 0
        · have hA1_4 : 4 ≤ (ctx.A c1).card := by dsimp only [W] at hW1_8; omega
          exact ctx.no_two_empty_w6_of_A3 hH3 haH1 hP4 hW1_8 (by omega) fun cH hcH _ => by
            rw [← card_eq_zero]; have := single_le_sum (f := fun c => (ctx.A c).card) (fun _ _ => Nat.zero_le _) hcH; omega
        · have hHA_pos : 1 ≤ ∑ c ∈ ctx.Heavy, (ctx.A c).card := by omega
          have hds9_ge : 9 ≤ ctx.d2 ctx.s := by by_contra hlt; have := hsum48_of_ds8 (by omega); omega
          have hns_ge3 : 3 ≤ ctx.need ctx.s := by
            have hnd := ctx.hneed_def ctx.s; rw [if_pos (ctx.hFsub ctx.hsF), if_pos ctx.hsF] at hnd
            change ctx.need ctx.s = ctx.d2 ctx.s - 6 at hnd; omega
          have hsum_eq3 : UL8.card + ∑ c ∈ ctx.Heavy, (ctx.A c).card = 3 := by omega
          have hns_3 : ctx.need ctx.s = 3 := by omega
          have hds9 : ctx.d2 ctx.s = 9 := by
            have hnd := ctx.hneed_def ctx.s; rw [if_pos (ctx.hFsub ctx.hsF), if_pos ctx.hsF] at hnd
            change ctx.need ctx.s = ctx.d2 ctx.s - 6 at hnd; omega
          have hsum50 : ∑ c : Fin 7, ctx.W c = 50 := by omega
          have hA0_W1_2 : 2 ≤ (ctx.A c0 |>.filter fun v => ctx.d4 v = 1).card := by
            have hsub : ctx.A c0 ⊆ (ctx.A c0 |>.filter fun v => ctx.d4 v = 1) ∪ (ctx.P.filter fun v => ctx.d4 v = 0) := fun v hv => by
              by_cases h0 : ctx.d4 v = 0
              · exact mem_union_right _ (mem_filter.mpr ⟨ctx.hAsub c0 hv, h0⟩)
              · exact mem_union_left _ (mem_filter.mpr ⟨hv, by have := ctx.P_q_le3 (ctx.hAsub c0 hv); omega⟩)
            have := (card_le_card hsub).trans (card_union_le _ _); omega
          have hF3 : 3 ≤ ctx.F.card := by have := (ctx.heavy_a_le1_F_lb (ctx.hAsub c0) hA0_disjF hA0_notSL).2 haH1 hA0_W1_2; omega
          have hF3eq : ctx.F.card = 3 := by
            have := card_le_card (union_subset (ctx.hAsub c0) ctx.hFsub)
            rw [card_union_of_disjoint hA0_disjF] at this; omega
          have hA0_3 : (ctx.A c0).card = 3 := by
            have := card_le_card (union_subset (ctx.hAsub c0) ctx.hFsub)
            rw [card_union_of_disjoint hA0_disjF] at this; omega
          have hA0_eqPF : ctx.A c0 = ctx.P \ ctx.F :=
            eq_of_subset_of_card_le (subset_sdiff.mpr ⟨ctx.hAsub c0, hA0_disjF⟩)
              (by rw [card_sdiff_of_subset ctx.hFsub, hP6eq, hF3eq, hA0_3])
          have hA0_W1_eq2 : (ctx.A c0 |>.filter fun v => ctx.d4 v = 1).card = 2 := by
            by_contra hne
            have := (ctx.heavy_a_le1_F_lb (ctx.hAsub c0) hA0_disjF hA0_notSL).2 haH1 (by omega); omega
          have hA0_W0_1 : (ctx.A c0 |>.filter fun v => ctx.d4 v = 0).card = 1 := by
            have hu : (ctx.A c0 |>.filter fun v => ctx.d4 v = 0) ∪ (ctx.A c0 |>.filter fun v => ctx.d4 v = 1) = ctx.A c0 := by
              ext v; simp only [mem_union, mem_filter]; constructor
              · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
              · intro hv; have := ctx.P_q_le3 (ctx.hAsub c0 hv); by_cases h0 : ctx.d4 v = 0; exact Or.inl ⟨hv, h0⟩; exact Or.inr ⟨hv, by omega⟩
            have hd : Disjoint (ctx.A c0 |>.filter fun v => ctx.d4 v = 0) (ctx.A c0 |>.filter fun v => ctx.d4 v = 1) :=
              disjoint_left.mpr fun v h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
            have hsp := card_union_of_disjoint hd; rw [hu, hA0_3] at hsp; omega
          have hF_d4_1 : ∀ f ∈ ctx.F, ctx.d4 f = 1 := fun f hfF => by
            by_contra hne
            have h0 : ctx.d4 f = 0 := by have := ctx.P_q_le3 (ctx.hFsub hfF); omega
            have hsub : insert f (ctx.A c0 |>.filter fun v => ctx.d4 v = 0) ⊆ ctx.P.filter fun v => ctx.d4 v = 0 :=
              insert_subset (mem_filter.mpr ⟨ctx.hFsub hfF, h0⟩)
                (fun v hv => mem_filter.mpr ⟨ctx.hAsub c0 (mem_filter.mp hv).1, (mem_filter.mp hv).2⟩)
            have hnf : f ∉ (ctx.A c0 |>.filter fun v => ctx.d4 v = 0) := fun h => disjoint_left.mp hA0_disjF (mem_filter.mp h).1 hfF
            have := card_le_card hsub; rw [card_insert_of_notMem hnf, hA0_W0_1] at this; omega
          have hs_d3_0 : ctx.d3 ctx.s = 0 := by have := hF_d4_1 ctx.s ctx.hsF; have := ctx.deg12 ctx.s; omega
          have hs_in_c1 : ctx.s ∈ ctx.A c1 := by
            by_contra hns
            have hsub : univ.filter (fun x : Fin 7 => ctx.s ∈ ctx.A x) ⊆ (UL8.erase c1) ∪ (ctx.Heavy.filter fun x => ctx.s ∈ ctx.A x) := fun x hx => by
              have hsA := (mem_filter.mp hx).2
              rcases ctx.hw_split x with h4 | h6
              · have hxL : x ∈ ctx.Light := mem_filter.mpr ⟨mem_univ x, h4⟩
                have hxU := hLout hxL
                have hW8 : 8 ≤ ctx.W x := by
                  by_contra hlt; exact (ctx.stuck_W7_char hxU (by have := ctx.all_W_ge7 hno x hxU; omega) (hno x hxU) ctx.s hsA).2.1 ctx.hsF
                exact mem_union_left _ (mem_erase.mpr ⟨fun h => hns (h ▸ hsA), mem_filter.mpr ⟨mem_inter.mpr ⟨hxU, hxL⟩, hW8⟩⟩)
              · exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ x, h6⟩, hsA⟩)
            have hc' := (card_le_card hsub).trans (card_union_le _ _)
            rw [ctx.hAdeg ctx.s (ctx.hFsub ctx.hsF), card_erase_of_mem hc1_UL8] at hc'
            have := hH_f_le ctx.s; omega
          have hH_sub_s : ∀ c ∈ ctx.Heavy, ctx.A c ⊆ {ctx.s} := fun c hcH => by
            have hH_eq : (ctx.Heavy.filter fun x => ctx.s ∈ ctx.A x).card = ∑ x ∈ ctx.Heavy, (ctx.A x).card := by
              have := hF_in_UL8_H ctx.s ctx.hsF; have := hH_f_le ctx.s; omega
            have hsum_diff : ∑ x ∈ ctx.Heavy, ((ctx.A x).card - (if ctx.s ∈ ctx.A x then 1 else 0)) = 0 := by
              have hle : ∀ x ∈ ctx.Heavy, (if ctx.s ∈ ctx.A x then 1 else 0) ≤ (ctx.A x).card := fun x _ => by
                split_ifs with hsA; exact card_pos.mpr ⟨ctx.s, hsA⟩; omega
              have h1 := sum_tsub_distrib ctx.Heavy hle
              rw [sum_boole, Nat.cast_id] at h1; omega
            have hc0_d := (sum_eq_zero_iff.mp hsum_diff) c hcH
            split_ifs at hc0_d with hsA
            · have h1 : (ctx.A c).card = 1 := by have := card_pos.mpr ⟨ctx.s, hsA⟩; omega
              exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr hsA) (by rw [card_singleton]; omega)).symm.subset
            · rw [card_eq_zero.mp (by omega : (ctx.A c).card = 0)]; exact empty_subset _
          by_cases hUL8_2 : UL8.card = 2
          · have hHA_1 : ∑ c ∈ ctx.Heavy, (ctx.A c).card = 1 := by omega
            have h2w6 := ctx.heavy3_two_w6_of_a1 hH3 haH1
            obtain ⟨cH1, hcH1, cH2, hcH2, hneH⟩ := one_lt_card.mp (by omega : 1 < (ctx.Heavy.filter fun c => ctx.w c = 6).card)
            have hexE : ctx.A cH1 = ∅ ∨ ctx.A cH2 = ∅ := by
              by_contra h; push Not at h
              have hsub12 : ({cH1, cH2} : Finset (Fin 7)) ⊆ ctx.Heavy := insert_subset (mem_filter.mp hcH1).1 (singleton_subset_iff.mpr (mem_filter.mp hcH2).1)
              have hle := sum_le_sum_of_subset (f := fun c => (ctx.A c).card) hsub12; rw [sum_pair hneH] at hle
              have := card_pos.mpr h.1; have := card_pos.mpr h.2; omega
            rcases hexE with hE1 | hE2
            · exact ctx.no_d3_0_of_empty_w6 hs_in_c1 hW1_8 (mem_filter.mp hcH1).2 hE1 hs_d3_0 (by omega)
            · exact ctx.no_d3_0_of_empty_w6 hs_in_c1 hW1_8 (mem_filter.mp hcH2).2 hE2 hs_d3_0 (by omega)
          · -- |UL8| = 1 => every f ∈ F.erase s has need f = 1 (d4 f = 1 => >= 1, and only c1 in UL8 & A cH ⊆ {s} => <= 1) => ∑_F need = 5 => ∑_{A c0} need = 10 (EVEN!),
            have hUL8_1 : UL8.card = 1 := by omega
            have hF_er_eq1 : ∀ f ∈ ctx.F.erase ctx.s, ctx.need f = 1 := fun f hf => by
              have hfne := (mem_erase.mp hf).1; have hfF := (mem_erase.mp hf).2
              have hge1 : 1 ≤ ctx.need f := by
                have := hF_d4_1 f hfF; have := ctx.deg12 f; have := ctx.P_q_le3 (ctx.hFsub hfF)
                have hnd := ctx.hneed_def f; rw [if_pos (ctx.hFsub hfF), if_pos hfF] at hnd
                change ctx.need f = ctx.d2 f - 6 at hnd; omega
              have hH0 : (ctx.Heavy.filter fun c => f ∈ ctx.A c).card = 0 := by
                rw [card_eq_zero, eq_empty_iff_forall_notMem]
                intro c hc; exact hfne (mem_singleton.mp (hH_sub_s c (mem_filter.mp hc).1 (mem_filter.mp hc).2))
              have hle := hF_in_UL8_H f hfF; omega
            have hsumF_5 : ∑ f ∈ ctx.F, ctx.need f = 5 := by
              have hsp := add_sum_erase ctx.F ctx.need ctx.hsF
              have her : ∑ f ∈ ctx.F.erase ctx.s, ctx.need f = 2 := by
                calc _ = ∑ _f ∈ ctx.F.erase ctx.s, 1 := sum_congr rfl hF_er_eq1
                  _ = 2 := by rw [sum_const, smul_eq_mul, card_erase_of_mem ctx.hsF, hF3eq]
              omega
            have hsumA0_10 : ∑ v ∈ ctx.A c0, ctx.need v = 10 := by
              have hsp : ∑ v ∈ ctx.P, ctx.need v = ∑ v ∈ ctx.A c0, ctx.need v + ∑ f ∈ ctx.F, ctx.need f := by
                rw [← sum_union hA0_disjF, hA0_eqPF, sdiff_union_of_subset ctx.hFsub]
              have hsw := ctx.sumW_eq_need; omega
            have hpar : (∑ v ∈ ctx.A c0, ctx.need v) % 2 = 1 := by
              obtain ⟨v0, hv0eq⟩ := card_eq_one.mp hA0_W0_1
              have hv0m : v0 ∈ (ctx.A c0 |>.filter fun v => ctx.d4 v = 0) := hv0eq ▸ mem_singleton_self v0
              have hv0A := (mem_filter.mp hv0m).1; have hv0d4 := (mem_filter.mp hv0m).2
              have hv0odd : ctx.need v0 % 2 = 1 := by
                have h12 := ctx.deg12 v0; have hnd := ctx.hneed_def v0
                rw [if_pos (ctx.hAsub c0 hv0A), if_neg (hst0 v0 hv0A).2.1] at hnd
                change ctx.need v0 = ctx.d2 v0 - 5 at hnd; have := ctx.P_d2_ge6 (ctx.hAsub c0 hv0A); omega
              have her_even : (∑ v ∈ (ctx.A c0).erase v0, ctx.need v) % 2 = 0 := by
                have hAllEven : ∀ v ∈ (ctx.A c0).erase v0, ctx.need v % 2 = 0 := fun v hv => by
                  have hne := (mem_erase.mp hv).1; have hvA := (mem_erase.mp hv).2
                  have hd41 : ctx.d4 v = 1 := by
                    by_contra hne1
                    have hd40 : ctx.d4 v = 0 := by have := ctx.P_q_le3 (ctx.hAsub c0 hvA); omega
                    exact hne (mem_singleton.mp (hv0eq ▸ mem_filter.mpr ⟨hvA, hd40⟩))
                  have h12 := ctx.deg12 v; have hnd := ctx.hneed_def v
                  rw [if_pos (ctx.hAsub c0 hvA), if_neg (hst0 v hvA).2.1] at hnd
                  change ctx.need v = ctx.d2 v - 5 at hnd; have := ctx.P_d2_ge6 (ctx.hAsub c0 hvA); omega
                have hdiv : ∀ v ∈ (ctx.A c0).erase v0, 2 ∣ ctx.need v := fun v hv => Nat.dvd_of_mod_eq_zero (hAllEven v hv)
                exact Nat.mod_eq_zero_of_dvd (dvd_sum hdiv)
              have hsp := add_sum_erase (ctx.A c0) ctx.need hv0A
              omega
            omega
      · -- a_H >= 2: sumW >= 46 + 2 + 1 = 49 > 48 => d2 s >= 9 => need s >= 3, contradicting need s <= UL8 + ∑_H |A| <= 50 - 46 - a_H <= 2!
        have hds9_ge : 9 ≤ ctx.d2 ctx.s := by by_contra hlt; have := hsum48_of_ds8 (by omega); omega
        have hns_ge3 : 3 ≤ ctx.need ctx.s := by
          have hnd := ctx.hneed_def ctx.s; rw [if_pos (ctx.hFsub ctx.hsF), if_pos ctx.hsF] at hnd
          change ctx.need ctx.s = ctx.d2 ctx.s - 6 at hnd; omega
        omega

lemma peel_step (ctx : CtxH2) (U : Finset (Fin 7)) (hUne : U.Nonempty) :
    ∃ c ∈ U, ctx.CanLast U c := by
  by_cases hUsub : U ⊆ ctx.Active
  swap
  · rw [Finset.not_subset] at hUsub
    obtain ⟨c, hcU, hcnotA⟩ := hUsub
    have hAe : ctx.A c = ∅ := by
      rw [Active, mem_filter] at hcnotA
      exact not_nonempty_iff_eq_empty.mp fun hne => hcnotA ⟨mem_univ c, hne⟩
    exact ⟨c, hcU, Or.inl fun b => by rw [hAe, filter_empty, card_empty]; omega⟩
  by_cases hP3 : ctx.P.card ≤ 3
  · exact ctx.peel_P_le3 hUsub hUne hP3
  have hP4 : 4 ≤ ctx.P.card := by omega
  by_contra hno
  push Not at hno
  by_cases hUL_empty : (U ∩ ctx.Light).Nonempty
  swap
  · -- U ⊆ Heavy! First show ∀ c ∈ U, 8 ≤ W c, then apply peel_U_sub_heavy!
    have hU_H : U ⊆ ctx.Heavy := fun c hcU => by
      rcases ctx.hw_split c with h4 | h6
      · exact absurd ⟨c, mem_inter.mpr ⟨hcU, mem_filter.mpr ⟨mem_univ c, h4⟩⟩⟩ hUL_empty
      · exact mem_filter.mpr ⟨mem_univ c, h6⟩
    have hall8 : ∀ c ∈ U, 8 ≤ ctx.W c := fun c hcU => by
      have h7 := ctx.all_W_ge7 hno c hcU
      by_contra hlt
      have hW7 : ctx.W c = 7 := by omega
      have hw6 : ctx.w c = 6 := by
        have h6 := (mem_filter.mp (hU_H hcU)).2
        have hpos : 1 ≤ (ctx.A c).card := card_pos.mpr (mem_filter.mp (hUsub hcU)).2
        dsimp only [W] at hW7; omega
      have hA1 : (ctx.A c).card = 1 := by dsimp only [W] at hW7; omega
      obtain ⟨v, hveq⟩ := card_eq_one.mp hA1
      have hvA : v ∈ ctx.A c := hveq ▸ mem_singleton_self v
      have hst := ctx.stuck_W7_char hcU hW7 (hno c hcU) v hvA
      have hv_notSL : ∀ cL ∈ ctx.Light, v ∉ ctx.S cL := fun cL hcL hvS => by
        have hne : cL ≠ c := fun h => by have := (mem_filter.mp hcL).2; subst h; omega
        have h1 : 1 ≤ (univ.filter fun x : Fin 7 => x ≠ c ∧ v ∈ ctx.S x ∧
            (ctx.w x ≤ 4 ∨ ∃ A : ↑ctx.L3, ctx.c3 A = x ∧ v ∈ A.1 ∧ ctx.w c + A.1.card < ctx.w x)).card :=
          card_pos.mpr ⟨cL, mem_filter.mpr ⟨mem_univ cL, hne, hvS, Or.inl (mem_filter.mp hcL).2⟩⟩
        have := ctx.Hbonus_ge_light_and_heavy v c; omega
      have hSsub : univ.filter (fun x : Fin 7 => v ∈ ctx.S x) ⊆ ctx.Heavy.erase c := fun x hx => by
        have hvS := (mem_filter.mp hx).2
        rcases ctx.hw_split x with h4 | h6
        · exact absurd hvS (hv_notSL x (mem_filter.mpr ⟨mem_univ x, h4⟩))
        · exact mem_erase.mpr ⟨fun h => (ctx.hAval c v hvA).1 (h ▸ hvS), mem_filter.mpr ⟨mem_univ x, h6⟩⟩
      have hAsub_U : univ.filter (fun x : Fin 7 => v ∈ ctx.A x) ⊆ ctx.Heavy := fun x hx => by
        by_contra hnH
        have hxU : x ∉ U := fun hU => hnH (hU_H hU)
        have : 1 ≤ ctx.saved U v := card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_univ x, hxU, (mem_filter.mp hx).2⟩⟩
        omega
      have hdisjSA : Disjoint (univ.filter fun x : Fin 7 => v ∈ ctx.S x) (univ.filter fun x : Fin 7 => v ∈ ctx.A x) :=
        disjoint_left.mpr fun x h1 h2 => (ctx.hAval x v (mem_filter.mp h2).2).1 (mem_filter.mp h1).2
      have hsum_le3 : (ctx.d4 v + ctx.d3 v) + ctx.need v ≤ 3 := by
        rw [← ctx.card_S_mem_eq_dL3 v, ← ctx.hAdeg v (ctx.hAsub c hvA), ← card_union_of_disjoint hdisjSA]
        exact (card_le_card (union_subset (hSsub.trans (erase_subset _ _)) hAsub_U)).trans ctx.heavy_le3
      have h12 := ctx.deg12 v; have hnd := ctx.hneed_def v
      rw [if_pos (ctx.hAsub c hvA), if_neg hst.2.1] at hnd
      change ctx.need v = ctx.d2 v - 5 at hnd; have := ctx.P_q_le3 (ctx.hAsub c hvA); omega
    exact ctx.peel_U_sub_heavy hUsub hUne hP4 hno hall8 hU_H
  · by_cases hex7 : ∃ c0 ∈ U ∩ ctx.Light, ctx.W c0 = 7
    · obtain ⟨c0, hc0UL, hW0_7⟩ := hex7
      by_cases hex8 : ∃ c1 ∈ U ∩ ctx.Light, 8 ≤ ctx.W c1
      · obtain ⟨c1, hc1UL, hW1_8⟩ := hex8
        exact ctx.no_WL7_and_WL8 hUsub hP4 hno (mem_inter.mp hc0UL).1 (mem_inter.mp hc0UL).2 hW0_7
          (mem_inter.mp hc1UL).1 (mem_inter.mp hc1UL).2 hW1_8
      · push Not at hex8
        have hall7 : ∀ c ∈ U ∩ ctx.Light, ctx.W c = 7 := fun c hc => by
          have := ctx.all_W_ge7 hno c (mem_inter.mp hc).1; have := hex8 c hc; omega
        exact ctx.peel_WL_eq7 hUsub hP4 hno hUL_empty hall7
    · push Not at hex7
      have hall8L : ∀ c ∈ U ∩ ctx.Light, 8 ≤ ctx.W c := fun c hc => by
        have := ctx.all_W_ge7 hno c (mem_inter.mp hc).1; have := hex7 c hc; omega
      by_cases hex8 : ∃ c0 ∈ U ∩ ctx.Light, ctx.W c0 = 8
      · obtain ⟨c0, hc0UL, hW0_8⟩ := hex8
        by_cases hK1 : ∃ cLow ∈ ctx.Light, cLow ∉ U ∧ ctx.W cLow ≤ 6
        · obtain ⟨cLow, hcLowL, hcLowU, hWLow6⟩ := hK1
          exact ctx.peel_WL_eq8_K1 hUsub hP4 hno (mem_inter.mp hc0UL).1 (mem_inter.mp hc0UL).2 hW0_8 hcLowL hcLowU hWLow6
        · push Not at hK1
          exact ctx.peel_WL_eq8_K0 hUsub hP4 hno hall8L (mem_inter.mp hc0UL).1 (mem_inter.mp hc0UL).2 hW0_8 hK1
      · push Not at hex8
        have hall9 : ∀ c ∈ U ∩ ctx.Light, 9 ≤ ctx.W c := fun c hc => by
          have := hall8L c hc; have := hex8 c hc; omega
        exact ctx.peel_WL_ge9 hP4 hno hUL_empty hall9

end CtxH2
end E19L1H1H2_H1

open E19L1H1H2_H1 in
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro L L3 hsize hlin hcov hMcore hL3eq _hLlo _hLhi hW12 hb4 hn4 hno3 hno6 h7
  have hL3lo : 7 ≤ (L.filter fun b => 3 ≤ b.card).card := by change 7 ≤ L3.card; omega
  have hL3hi : (L.filter fun b => 3 ≤ b.card).card ≤ 11 := by change L3.card ≤ 11; omega
  obtain ⟨c3, hc3_prop, hw_ab, hcnt_ab, ha_le2, hsum_a, hsum_b, _, hw_ge3, hinter_all, hw2min, hlight_sing⟩ :=
    exists_w2min_col7 L hb4 hn4 hL3lo hL3hi hno3 hno6 h7
  have hn3_eq : (L.filter fun b => b.card = 3).card = 5 := by
    have hu : (L.filter fun b => b.card = 4) ∪ (L.filter fun b => b.card = 3) = L3 := by
      ext b; simp only [L3, mem_union, mem_filter]; constructor
      · rintro (⟨h, h4⟩ | ⟨h, h3⟩) <;> exact ⟨h, by omega⟩
      · rintro ⟨h, h3⟩; have := hb4 b h; by_cases h4 : b.card = 4; exact Or.inl ⟨h, h4⟩; exact Or.inr ⟨h, by omega⟩
    have hd : Disjoint (L.filter fun b => b.card = 4) (L.filter fun b => b.card = 3) :=
      disjoint_left.mpr fun b h4 h3 => by have := (mem_filter.mp h4).2; have := (mem_filter.mp h3).2; omega
    have hcard : (L.filter fun b => b.card = 4).card + (L.filter fun b => b.card = 3).card = L3.card := by
      rw [← card_union_of_disjoint hd, hu]
    omega
  let S : Fin 7 → Finset (Fin 13) := fun c => (L3.attach.filter fun A => c3 A = c).biUnion fun A => A.1
  let a : Fin 7 → ℕ := fun c => (L3.attach.filter fun A => c3 A = c ∧ A.1.card = 4).card
  let b : Fin 7 → ℕ := fun c => (L3.attach.filter fun A => c3 A = c ∧ A.1.card = 3).card
  let w : Fin 7 → ℕ := fun c => (S c).card
  have hprof := profile_bounds_h2 hw_ab ha_le2 hsum_a (hsum_b.trans hn3_eq) (by omega) (by omega) hw_ge3
  obtain ⟨_hsum_w, hw_split, hH_le3, hL_ge4, _h12_le1, h11_le1_5, _, _⟩ := hprof
  have hH_le3' : (univ.filter fun c : Fin 7 => 6 ≤ w c).card ≤ 3 := hH_le3
  have hL_ge4' : 4 ≤ (univ.filter fun c : Fin 7 => w c ≤ 4).card := hL_ge4
  have h11_le1 : (univ.filter fun c : Fin 7 => 11 ≤ w c).card ≤ 1 := h11_le1_5 rfl
  let d4 : Fin 13 → ℕ := fun v => (L.filter fun b => b.card = 4 ∧ v ∈ b).card
  let d3 : Fin 13 → ℕ := fun v => (L.filter fun b => b.card = 3 ∧ v ∈ b).card
  let d2 : Fin 13 → ℕ := fun v => (L.filter fun e => e.card = 2 ∧ v ∈ e).card
  let P : Finset (Fin 13) := univ.filter fun v : Fin 13 => 2 * d4 v + d3 v ≤ 3
  by_cases hPne : P.Nonempty
  swap
  · exfalso
    exact close_of_star_precover_k7 L hsize hlin hcov hb4 hMcore c3 hc3_prop
      ∅ 0 ∅ (empty_subset _) (fun _ h => absurd h (notMem_empty _))
      (fun e he hsub => by have := hsize e (mem_filter.mp he).1; have := card_le_card hsub; rw [card_empty] at this; omega)
      (fun _ => ∅) (fun _ => empty_subset _) (fun _ _ h => absurd h (notMem_empty _))
      (fun _ _ h => absurd h (notMem_empty _)) (fun _ _ _ => disjoint_empty_left _)
      (fun _ h => absurd h (notMem_empty _))
      (fun v hv _ => absurd (⟨v, mem_filter.mpr ⟨mem_univ v, hv⟩⟩ : P.Nonempty) hPne)
  obtain ⟨s, center, I, F, hsF, hFsub, hF_in, hI2, hI_indep, hsmax, hF_ge2, hF_q2, _hF_blk3_le, hF_blk3, hF_blk⟩ :=
    exists_star_F_h2 L hsize hlin hcov hb4 hn4 hPne
  let need : Fin 13 → ℕ := fun v => if v ∈ P then (if v ∈ F then d2 v - 6 else d2 v - 5) else 0
  have hfeas := sched_feasible_h2 L hsize hlin hcov hW12 hb4 hn4 (by omega) (by omega)
    c3 hc3_prop hinter_all hlight_sing a b (fun _ => rfl) (fun _ => rfl) hw_ab hcnt_ab ha_le2 hsum_a hsum_b hw_ge3 s F hsF hsmax
  obtain ⟨A, hAsub, hAval, hAdeg, hmove, hswap2⟩ := exists_lex_schedule_k7 L S P F need hfeas
  have hsumW_b := sumW_bounds_h2 L hsize hlin hcov hb4 hn4 (by omega) (by omega) F hFsub hF_ge2 hF_blk
  have hsumW_eq : ∑ c : Fin 7, (w c + (A c).card) = 20 + 3 * (L.filter fun b => b.card = 3).card + ∑ v ∈ P, need v := by
    have hsw : ∑ c : Fin 7, w c = 20 + 3 * (L.filter fun b => b.card = 3).card := by
      calc ∑ c : Fin 7, w c = ∑ c : Fin 7, (4 * a c + 3 * b c) := sum_congr rfl fun c _ => hw_ab c
        _ = 4 * ∑ c : Fin 7, a c + 3 * ∑ c : Fin 7, b c := by rw [sum_add_distrib, ← mul_sum, ← mul_sum]
        _ = 20 + 3 * (L.filter fun b => b.card = 3).card := by rw [hsum_a, hsum_b]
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
    hw_ab := hw_ab, hcnt_ab := hcnt_ab, ha_le2 := ha_le2, hsum_a := hsum_a, hsum_b := hsum_b.trans hn3_eq,
    hw_ge3 := hw_ge3, hw_split := hw_split, hH_le3 := hH_le3', hL_ge4 := hL_ge4', h11_le1 := h11_le1,
    hinter_all := hinter_all, hw2min := hw2min, hlight_sing := hlight_sing,
    s := s, P := P, F := F, hP_def := rfl, hsF := hsF, hFsub := hFsub, hsmax := hsmax,
    hF_ge2 := hF_ge2, hF_q2 := hF_q2, hF_blk3 := hF_blk3, hF_blk := hF_blk, hP_le7 := hsumW_b.1,
    need := need, hneed_def := fun _ => rfl, A := A, hAsub := hAsub, hAval := hAval, hAdeg := hAdeg,
    hmove := hmove, hswap2 := hswap2,
    hsumW_P4 := fun h => hsumW_eq ▸ hsumW_b.2.2.1 h,
    hsumW_P5 := fun h => hsumW_eq ▸ hsumW_b.2.2.2.1 h,
    hsumW_P6 := fun h => hsumW_eq ▸ hsumW_b.2.2.2.2.1 hn3_eq h,
    hsumW_P7 := fun h => hsumW_eq ▸ hsumW_b.2.2.2.2.2 hn3_eq h
  }
  have hpeel : ∀ U : Finset (Fin 7), U.Nonempty → ∃ c ∈ U, ctx.CanLast U c := ctx.peel_step
  obtain ⟨ord, hord⟩ := exists_peel_order ctx.CanLast hpeel
  have hA_disjS : ∀ t : Fin 7, ∀ v ∈ A (ord t), v ∉ S (ord t) := fun t v hv => (hAval (ord t) v hv).1
  have hneed_cov : ∀ v : Fin 13, need v ≤ (univ.filter fun t : Fin 7 => v ∈ A (ord t)).card := fun v => by
    by_cases hvP : v ∈ P
    · have hbij : (univ.filter fun t : Fin 7 => v ∈ A (ord t)).card = (univ.filter fun c : Fin 7 => v ∈ A c).card :=
        card_bij (fun t _ => ord t)
          (fun t ht => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ht).2⟩)
          (fun t1 _ t2 _ h => ord.injective h)
          (fun c hc => ⟨ord.symm c, mem_filter.mpr ⟨mem_univ _, by simpa using (mem_filter.mp hc).2⟩, ord.apply_symm_apply c⟩)
      rw [hbij, hAdeg v hvP]
    · dsimp only [need]; rw [if_neg hvP]; omega
  have hstep_ok : ∀ t : Fin 7,
      let pastA' (v : Fin 13) : ℕ := need v - 1 - (univ.filter fun t' : Fin 7 => t.1 < t'.1 ∧ v ∈ A (ord t')).card
      let loss' (v : Fin 13) : ℕ := min (univ.filter fun t' : Fin 7 => t'.1 < t.1 ∧ v ∉ S (ord t')).card (pastA' v)
      let av (v : Fin 13) : ℕ := ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S (ord t))).card
      (∃ (r : ℕ) (f : Fin r → Fin 13),
        Function.Injective f ∧ A (ord t) = univ.image f ∧
        ∀ i : Fin r, (i.1 + 1) + loss' (f i) ≤ av (f i)) ∨
      ((S (ord t)).card = 11 ∧ ∀ v ∈ A (ord t), 1 + loss' v ≤ av v) ∨
      ((S (ord t)).card ≤ 4 ∧ (A (ord t)).card = 4 ∧
        (∀ v ∈ A (ord t), (L.filter fun b => 3 ≤ b.card ∧ v ∈ b).card ≤ 2) ∧
        (∀ v ∈ A (ord t), 2 + loss' v ≤ av v) ∧
        (3 ≤ ((A (ord t)).filter fun v => 3 + loss' v ≤ av v).card) ∧
        (3 ≤ ((A (ord t)).filter fun v => pastA' v = 0).card)) ∨
      ((S (ord t)).card = 3 ∧ (A (ord t)).card = 5 ∧
        (∀ v ∈ A (ord t), (L.filter fun b => 3 ≤ b.card ∧ v ∈ b).card ≤ 2) ∧
        (∀ v ∈ A (ord t), 4 + loss' v ≤ av v) ∧
        (∀ v ∈ A (ord t), pastA' v = 0)) := by
    intro t
    let Ut : Finset (Fin 7) := univ.filter fun c => (ord.symm c).1 ≤ t.1
    have hctU : ord t ∈ Ut := mem_filter.mpr ⟨mem_univ _, by simp⟩
    have hpast_eq : ∀ v ∈ A (ord t),
        need v - 1 - (univ.filter fun t' : Fin 7 => t.1 < t'.1 ∧ v ∈ A (ord t')).card = ctx.pastA Ut (ord t) v := fun v hv => by
      have hsav_eq : (univ.filter fun t' : Fin 7 => t.1 < t'.1 ∧ v ∈ A (ord t')).card = ctx.saved Ut v :=
        card_bij (fun t' _ => ord t')
          (fun t' ht' => mem_filter.mpr ⟨mem_univ _, fun hU => by
            have := (mem_filter.mp hU).2; simp only [Equiv.symm_apply_apply] at this
            have := (mem_filter.mp ht').2.1; omega, (mem_filter.mp ht').2.2⟩)
          (fun t1 _ t2 _ h => ord.injective h)
          (fun c hc => ⟨ord.symm c, mem_filter.mpr ⟨mem_univ _, by
            have hnotU := (mem_filter.mp hc).2.1; simp only [Ut, mem_filter, mem_univ, true_and, not_le] at hnotU; exact hnotU,
            by simpa using (mem_filter.mp hc).2.2⟩, ord.apply_symm_apply c⟩)
      have hps := ctx.pastA_add_saved hctU hv
      rw [hsav_eq]; change ctx.need v - 1 - ctx.saved Ut v = ctx.pastA Ut (ord t) v; omega
    have hprev_eq : ∀ v : Fin 13,
        (univ.filter fun t' : Fin 7 => t'.1 < t.1 ∧ v ∉ S (ord t')).card = ctx.prevFree Ut (ord t) v := fun v =>
      card_bij (fun t' _ => ord t')
        (fun t' ht' => mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, by simp; have := (mem_filter.mp ht').2.1; omega⟩,
          fun hEq => by have := ord.injective hEq; have := (mem_filter.mp ht').2.1; omega, (mem_filter.mp ht').2.2⟩)
        (fun t1 _ t2 _ h => ord.injective h)
        (fun c hc => ⟨ord.symm c, mem_filter.mpr ⟨mem_univ _, by
          have hle := (mem_filter.mp (mem_filter.mp hc).1).2
          have hne := (mem_filter.mp hc).2.1
          have hne' : ord.symm c ≠ t := fun h => hne (by rw [← h, ord.apply_symm_apply])
          have hne_val : (ord.symm c).1 ≠ t.1 := fun h => hne' (Fin.ext h)
          omega, by simpa using (mem_filter.mp hc).2.2⟩, ord.apply_symm_apply c⟩)
    have hloss_eq : ∀ v ∈ A (ord t),
        min (univ.filter fun t' : Fin 7 => t'.1 < t.1 ∧ v ∉ S (ord t')).card
          (need v - 1 - (univ.filter fun t' : Fin 7 => t.1 < t'.1 ∧ v ∈ A (ord t')).card) = ctx.loss Ut (ord t) v := fun v hv => by
      rw [hprev_eq v, hpast_eq v hv]; rfl
    rcases hord t with h1 | h2 | h3 | h4
    · left
      obtain ⟨r, f, hfinj, hfimg, hfsc⟩ := exists_staircase_enum (A (ord t)) (ctx.score Ut (ord t)) h1
      refine ⟨r, f, hfinj, hfimg, fun i => ?_⟩
      have hfi : f i ∈ A (ord t) := hfimg.symm ▸ mem_image_of_mem f (mem_univ i)
      have hsc := hfsc i; dsimp only [CtxH2.score] at hsc
      dsimp only; rw [hloss_eq (f i) hfi]; change (i.1 + 1) + ctx.loss Ut (ord t) (f i) ≤ ctx.avail (f i) (ord t); omega
    · right; left
      refine ⟨h2.1, fun v hv => ?_⟩
      dsimp only; rw [hloss_eq v hv]; exact h2.2 v hv
    · right; right; left
      refine ⟨h3.1, h3.2.1, h3.2.2.1, fun v hv => by dsimp only; rw [hloss_eq v hv]; exact h3.2.2.2.1 v hv, ?_, ?_⟩
      · have hEq : (A (ord t)).filter (fun v => 3 + min (univ.filter fun t' : Fin 7 => t'.1 < t.1 ∧ v ∉ S (ord t')).card
              (need v - 1 - (univ.filter fun t' : Fin 7 => t.1 < t'.1 ∧ v ∈ A (ord t')).card) ≤
              ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S (ord t))).card) =
            (A (ord t)).filter (fun v => 3 + ctx.loss Ut (ord t) v ≤ ctx.avail v (ord t)) := by
          ext v; simp only [mem_filter]; exact and_congr_right fun hv => by rw [hloss_eq v hv]; rfl
        rw [hEq]; exact h3.2.2.2.2.1
      · have hEq : (A (ord t)).filter (fun v => need v - 1 - (univ.filter fun t' : Fin 7 => t.1 < t'.1 ∧ v ∈ A (ord t')).card = 0) =
            (A (ord t)).filter (fun v => ctx.pastA Ut (ord t) v = 0) := by
          ext v; simp only [mem_filter]; exact and_congr_right fun hv => by rw [hpast_eq v hv]
        rw [hEq]; exact h3.2.2.2.2.2
    · right; right; right
      refine ⟨h4.1, h4.2.1, h4.2.2.1, fun v hv => by dsimp only; rw [hloss_eq v hv]; exact h4.2.2.2.1 v hv,
        fun v hv => by dsimp only; rw [hpast_eq v hv]; exact h4.2.2.2.2 v hv⟩
  obtain ⟨N0, hN0_sub, hN0_match, hN0_disjS, hN0_pdisj, hN0_cov⟩ :=
    build_precover_dynamic_future_tutte L hsize hlin hcov hb4 S ord ord.injective need (fun t => A (ord t)) hA_disjS hneed_cov hstep_ok
  exfalso
  exact close_of_star_precover_k7 L hsize hlin hcov hb4 hMcore c3 hc3_prop I center F hF_in hI2 hI_indep
    N0 hN0_sub hN0_match
    (fun A_blk e he => by
      have hsub : A_blk.1 ⊆ S (c3 A_blk) := fun v hv =>
        mem_biUnion.mpr ⟨A_blk, mem_filter.mpr ⟨mem_attach _ _, rfl⟩, hv⟩
      exact (hN0_disjS (c3 A_blk) e he).symm.mono_left hsub)
    hN0_pdisj
    (fun v hvF => by
      have hvP : v ∈ P := hFsub hvF
      have hcov_v := hN0_cov v; dsimp only [need] at hcov_v; rw [if_pos hvP, if_pos hvF] at hcov_v
      have hsd := card_sdiff_add_card_inter (L.filter fun e => e.card = 2 ∧ v ∈ e) (univ.biUnion N0)
      change d2 v - 6 ≤ _ at hcov_v; change _ + _ = d2 v at hsd; omega)
    (fun v hvq hvnF => by
      have hvP : v ∈ P := mem_filter.mpr ⟨mem_univ v, hvq⟩
      have hcov_v := hN0_cov v; dsimp only [need] at hcov_v; rw [if_pos hvP, if_neg hvnF] at hcov_v
      have hsd := card_sdiff_add_card_inter (L.filter fun e => e.card = 2 ∧ v ∈ e) (univ.biUnion N0)
      change d2 v - 5 ≤ _ at hcov_v; change _ + _ = d2 v at hsd; omega)

end
