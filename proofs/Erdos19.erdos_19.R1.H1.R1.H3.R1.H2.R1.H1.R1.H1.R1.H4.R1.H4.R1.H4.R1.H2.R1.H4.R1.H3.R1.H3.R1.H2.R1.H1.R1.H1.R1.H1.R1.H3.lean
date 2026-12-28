import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1

/-!
# Proof of `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H4.R1.H3.R1.H3.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3`

Closes `|L_3| = 9` (`n_3 = 4`) and `|P*| = 7` of `L1.R1.H1.R1.H1.R1`.
-/

section

open Finset E19H43Core E19L1H1Core E19L1H1H1
open scoped Classical

namespace E19L1H1H1_H3
structure CtxH1 where
  L : Finset (Finset (Fin 13))
  hsize : ∀ a ∈ L, 2 ≤ a.card
  hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1
  hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e
  hb4 : ∀ b ∈ L, b.card ≤ 4
  hn4 : (L.filter fun b => b.card = 4).card = 5
  c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7
  hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B
  S : Fin 7 → Finset (Fin 13)
  hS_def : ∀ c, S c = ((L.filter fun b => 3 ≤ b.card).attach.filter fun A => c3 A = c).biUnion fun A => A.1
  a : Fin 7 → ℕ
  b : Fin 7 → ℕ
  w : Fin 7 → ℕ
  hw_def : ∀ c, w c = (S c).card
  hw_ab : ∀ c, w c = 4 * a c + 3 * b c
  hcnt_ab : ∀ c, ((L.filter fun b => 3 ≤ b.card).attach.filter fun A => c3 A = c).card = a c + b c
  ha_le2 : ∀ c, a c ≤ 2
  hsum_a : ∑ c : Fin 7, a c = 5
  hsum_b : ∑ c : Fin 7, b c = (L.filter fun b => b.card = 3).card
  hn3_lo : 2 ≤ (L.filter fun b => b.card = 3).card
  hn3_hi : (L.filter fun b => b.card = 3).card ≤ 4
  hw_ge3 : ∀ c, 3 ≤ w c
  hw_le11 : ∀ c, w c ≤ 11
  hw_split : ∀ c, w c ≤ 4 ∨ 6 ≤ w c
  hH_le : (univ.filter fun c : Fin 7 => 6 ≤ w c).card ≤ (L.filter fun b => b.card = 3).card - 2
  hL_ge5 : 5 ≤ (univ.filter fun c : Fin 7 => w c ≤ 4).card
  h9_le1 : (univ.filter fun c : Fin 7 => 9 ≤ w c).card ≤ 1
  h9_H1 : ∀ c, 9 ≤ w c → (univ.filter fun c' : Fin 7 => 6 ≤ w c').card = 1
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
  hF_blk : ∀ b ∈ L.filter fun b => b.card = 4, 2 ≤ (b ∩ P).card → F.card = P.card ∨ (b ∩ P).card + 1 ≤ F.card
  hP_le8 : P.card ≤ 8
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
  hsumW_P7 : 7 ≤ P.card → ∑ c : Fin 7, (w c + (A c).card) ≤ 50
  hsumW_P8 : P.card = 8 → ∑ c : Fin 7, (w c + (A c).card) ≤ 49

namespace CtxH1

abbrev L3 (ctx : CtxH1) : Finset (Finset (Fin 13)) := ctx.L.filter fun b => 3 ≤ b.card
def d4 (ctx : CtxH1) (v : Fin 13) : ℕ := (ctx.L.filter fun b => b.card = 4 ∧ v ∈ b).card
def d3 (ctx : CtxH1) (v : Fin 13) : ℕ := (ctx.L.filter fun b => b.card = 3 ∧ v ∈ b).card
def d2 (ctx : CtxH1) (v : Fin 13) : ℕ := (ctx.L.filter fun e => e.card = 2 ∧ v ∈ e).card
def n3 (ctx : CtxH1) : ℕ := (ctx.L.filter fun b => b.card = 3).card
def W (ctx : CtxH1) (c : Fin 7) : ℕ := ctx.w c + (ctx.A c).card
def Wnf (ctx : CtxH1) (c : Fin 7) : ℕ := ctx.w c + (ctx.A c \ ctx.F).card
def avail (ctx : CtxH1) (v : Fin 13) (c : Fin 7) : ℕ :=
  ((ctx.L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (ctx.S c)).card
def Active (ctx : CtxH1) : Finset (Fin 7) := univ.filter fun c => (ctx.A c).Nonempty
def Light (ctx : CtxH1) : Finset (Fin 7) := univ.filter fun c => ctx.w c ≤ 4
def Heavy (ctx : CtxH1) : Finset (Fin 7) := univ.filter fun c => 6 ≤ ctx.w c

lemma light_ge5 (ctx : CtxH1) : 5 ≤ ctx.Light.card := ctx.hL_ge5
lemma heavy_le (ctx : CtxH1) : ctx.Heavy.card ≤ ctx.n3 - 2 := ctx.hH_le
lemma sumW_P4 (ctx : CtxH1) (h : ctx.P.card = 4) : ∑ c : Fin 7, ctx.W c ≤ 52 := ctx.hsumW_P4 h
lemma sumW_P5 (ctx : CtxH1) (h : 5 ≤ ctx.P.card) : ∑ c : Fin 7, ctx.W c ≤ 51 := ctx.hsumW_P5 h
lemma sumW_P7 (ctx : CtxH1) (h : 7 ≤ ctx.P.card) : ∑ c : Fin 7, ctx.W c ≤ 50 := ctx.hsumW_P7 h
lemma sumW_P8 (ctx : CtxH1) (h : ctx.P.card = 8) : ∑ c : Fin 7, ctx.W c ≤ 49 := ctx.hsumW_P8 h
lemma move1 (ctx : CtxH1) {c₁ c₂ : Fin 7} {v : Fin 13} (hv1 : v ∈ ctx.A c₁)
    (hvS2 : v ∉ ctx.S c₂) (hvA2 : v ∉ ctx.A c₂) (hav2 : 1 ≤ ctx.avail v c₂) :
    ctx.W c₁ ≤ ctx.W c₂ + 1 := (ctx.hmove c₁ c₂ v hv1 hvS2 hvA2 hav2).1
lemma moveH (ctx : CtxH1) {c₁ c₂ : Fin 7} {v : Fin 13} (hv1 : v ∈ ctx.A c₁)
    (hvS2 : v ∉ ctx.S c₂) (hvA2 : v ∉ ctx.A c₂) (hav2 : 1 ≤ ctx.avail v c₂)
    (h1 : 6 ≤ ctx.w c₁) (h2 : ctx.w c₂ ≤ 4) :
    ctx.W c₁ ≤ ctx.W c₂ := (ctx.hmove c₁ c₂ v hv1 hvS2 hvA2 hav2).2.1 h1 h2
lemma moveNF (ctx : CtxH1) {c₁ c₂ : Fin 7} {v : Fin 13} (hv1 : v ∈ ctx.A c₁)
    (hvS2 : v ∉ ctx.S c₂) (hvA2 : v ∉ ctx.A c₂) (hav2 : 1 ≤ ctx.avail v c₂)
    (h1 : ctx.w c₁ ≤ 4) (h2 : ctx.w c₂ ≤ 4) (hEq : ctx.W c₁ = ctx.W c₂ + 1) (hvnF : v ∉ ctx.F) :
    ctx.Wnf c₁ ≤ ctx.Wnf c₂ + 1 := (ctx.hmove c₁ c₂ v hv1 hvS2 hvA2 hav2).2.2 h1 h2 hEq hvnF
lemma swap2NF (ctx : CtxH1) {c₁ c₂ : Fin 7} (h1 : ctx.w c₁ ≤ 4) (h2 : ctx.w c₂ ≤ 4)
    {v : Fin 13} (hv1 : v ∈ ctx.A c₁) (hvnF : v ∉ ctx.F) (hvS2 : v ∉ ctx.S c₂) (hvA2 : v ∉ ctx.A c₂)
    (hav2 : 1 ≤ ctx.avail v c₂)
    {f : Fin 13} (hf2 : f ∈ ctx.A c₂) (hfF : f ∈ ctx.F) (hfS1 : f ∉ ctx.S c₁) (hfA1 : f ∉ ctx.A c₁)
    (haf1 : 1 ≤ ctx.avail f c₁) :
    ctx.Wnf c₁ ≤ ctx.Wnf c₂ + 1 :=
  ctx.hswap2 c₁ c₂ h1 h2 v hv1 hvnF hvS2 hvA2 hav2 f hf2 hfF hfS1 hfA1 haf1

def pastA (ctx : CtxH1) (U : Finset (Fin 7)) (c : Fin 7) (v : Fin 13) : ℕ :=
  (U.filter fun c' => c' ≠ c ∧ v ∈ ctx.A c').card

def prevFree (ctx : CtxH1) (U : Finset (Fin 7)) (c : Fin 7) (v : Fin 13) : ℕ :=
  (U.filter fun c' => c' ≠ c ∧ v ∉ ctx.S c').card

def loss (ctx : CtxH1) (U : Finset (Fin 7)) (c : Fin 7) (v : Fin 13) : ℕ :=
  min (ctx.prevFree U c v) (ctx.pastA U c v)

def score (ctx : CtxH1) (U : Finset (Fin 7)) (c : Fin 7) (v : Fin 13) : ℕ :=
  ctx.avail v c - ctx.loss U c v

def saved (ctx : CtxH1) (U : Finset (Fin 7)) (v : Fin 13) : ℕ :=
  (univ.filter fun c' => c' ∉ U ∧ v ∈ ctx.A c').card

def Hbonus (ctx : CtxH1) (v : Fin 13) (c : Fin 7) : ℕ :=
  (ctx.L.filter fun b => 3 ≤ b.card ∧ v ∈ b ∧ (b ∩ ctx.S c).Nonempty).card

def CanLast (ctx : CtxH1) (U : Finset (Fin 7)) (c : Fin 7) : Prop :=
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

lemma deg12 (ctx : CtxH1) (v : Fin 13) :
    ctx.d2 v + 3 * ctx.d4 v + 2 * ctx.d3 v = 12 :=
  deg_eq_12_gen ctx.L ctx.hsize ctx.hlin ctx.hcov ctx.hb4 v

lemma P_q_le3 (ctx : CtxH1) {v : Fin 13} (hv : v ∈ ctx.P) :
    2 * ctx.d4 v + ctx.d3 v ≤ 3 := by
  rw [ctx.hP_def] at hv; exact (mem_filter.mp hv).2

lemma P_d2_ge6 (ctx : CtxH1) {v : Fin 13} (hv : v ∈ ctx.P) : 6 ≤ ctx.d2 v := by
  have := ctx.P_q_le3 hv; have := ctx.deg12 v; omega

lemma dL3_eq (ctx : CtxH1) (v : Fin 13) :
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

lemma avail_ge_H (ctx : CtxH1) {v : Fin 13} {c : Fin 7} (hvS : v ∉ ctx.S c) :
    ctx.d2 v + ctx.Hbonus v c ≤ ctx.avail v c + ctx.w c := by
  rw [ctx.hw_def c]
  exact avail_ge_with_multibonus ctx.L ctx.hlin v (ctx.S c) hvS

lemma avail_light_ge2 (ctx : CtxH1) {v : Fin 13} (hvP : v ∈ ctx.P) {c : Fin 7}
    (hw4 : ctx.w c ≤ 4) (hvS : v ∉ ctx.S c) : 2 ≤ ctx.avail v c := by
  have h1 := ctx.avail_ge_H hvS; have h2 := ctx.P_d2_ge6 hvP; omega

lemma pastA_add_saved (ctx : CtxH1) {U : Finset (Fin 7)} {c : Fin 7} (hcU : c ∈ U)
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

lemma pastA_le_prevFree (ctx : CtxH1) (U : Finset (Fin 7)) (c : Fin 7) (v : Fin 13) :
    ctx.pastA U c v ≤ ctx.prevFree U c v :=
  card_le_card fun c' hc' =>
    mem_filter.mpr ⟨(mem_filter.mp hc').1, (mem_filter.mp hc').2.1, (ctx.hAval c' v (mem_filter.mp hc').2.2).1⟩

lemma loss_eq_pastA (ctx : CtxH1) (U : Finset (Fin 7)) (c : Fin 7) (v : Fin 13) :
    ctx.loss U c v = ctx.pastA U c v :=
  min_eq_right (ctx.pastA_le_prevFree U c v)

lemma master_score (ctx : CtxH1) {U : Finset (Fin 7)} {c : Fin 7} (hcU : c ∈ U)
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

lemma Hbonus_ge_light_and_heavy (ctx : CtxH1) (v : Fin 13) (c : Fin 7) :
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

lemma double_bonus_of_light_out (ctx : CtxH1) {U : Finset (Fin 7)} {c : Fin 7} (hcU : c ∈ U)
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

lemma W_ge_7_of_stuck (ctx : CtxH1) {U : Finset (Fin 7)} {c : Fin 7} (hcU : c ∈ U)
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

lemma stuck_W7_char (ctx : CtxH1) {U : Finset (Fin 7)} {c : Fin 7} (hcU : c ∈ U)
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

lemma light_add_heavy (ctx : CtxH1) : ctx.Light.card + ctx.Heavy.card = 7 := by
  have hu : ctx.Light ∪ ctx.Heavy = univ := by
    ext c; simp only [Light, Heavy, mem_union, mem_filter, mem_univ, true_and, iff_true]
    exact ctx.hw_split c
  have hd : Disjoint ctx.Light ctx.Heavy := disjoint_left.mpr fun c h1 h2 => by
    have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  rw [← card_union_of_disjoint hd, hu, card_univ, Fintype.card_fin]

lemma all_W_ge7 (ctx : CtxH1) {U : Finset (Fin 7)}
    (hno : ∀ c ∈ U, ¬ ctx.CanLast U c) : ∀ c ∈ U, 7 ≤ ctx.W c := fun c hcU =>
  ctx.W_ge_7_of_stuck hcU (hno c hcU)

lemma peel_all_w11 (ctx : CtxH1) {U : Finset (Fin 7)} (hUne : U.Nonempty)
    (hall11 : ∀ c ∈ U, ctx.w c = 11) : ∃ c ∈ U, ctx.CanLast U c := by
  obtain ⟨c, hcU⟩ := hUne
  refine ⟨c, hcU, Or.inr (Or.inl ⟨hall11 c hcU, fun v hvA => ?_⟩)⟩
  have hU1 : U = {c} := by
    ext c'; simp only [mem_singleton]; constructor
    · intro hc'U
      by_contra hne
      have h2le : 2 ≤ (univ.filter fun x : Fin 7 => 9 ≤ ctx.w x).card := by
        have hsub : ({c, c'} : Finset (Fin 7)) ⊆ univ.filter fun x => 9 ≤ ctx.w x :=
          insert_subset (mem_filter.mpr ⟨mem_univ c, by have := hall11 c hcU; omega⟩)
            (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ c', by have := hall11 c' hc'U; omega⟩))
        have := card_le_card hsub; rw [card_pair (Ne.symm hne)] at this; exact this
      have := ctx.h9_le1; omega
    · rintro rfl; exact hcU
  have hp0 : ctx.pastA U c v = 0 := by
    rw [pastA, hU1, card_eq_zero, eq_empty_iff_forall_notMem]
    intro x hx; have := mem_singleton.mp (mem_filter.mp hx).1; exact (mem_filter.mp hx).2.1 this
  rw [ctx.loss_eq_pastA, hp0, add_zero]
  exact (ctx.hAval c v hvA).2

lemma card_S_mem_eq_dL3 (ctx : CtxH1) (v : Fin 13) :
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

lemma sumW_le52_of_P4 (ctx : CtxH1) (hP4 : 4 ≤ ctx.P.card) :
    ∑ c : Fin 7, ctx.W c ≤ 52 := by
  by_cases h4 : ctx.P.card = 4
  · exact ctx.sumW_P4 h4
  · have := ctx.sumW_P5 (by omega); omega

lemma score_ge_of_Ucard (ctx : CtxH1) {U : Finset (Fin 7)} {c : Fin 7} (hcU : c ∈ U)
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

lemma stuck_W7_no_d12 (ctx : CtxH1) {U : Finset (Fin 7)} (hP4 : 4 ≤ ctx.P.card)
    (hno : ∀ c ∈ U, ¬ ctx.CanLast U c) {c : Fin 7} (hcU : c ∈ U) (hW7 : ctx.W c = 7)
    {v : Fin 13} (hvA : v ∈ ctx.A c) : ctx.d2 v ≠ 12 := by
  intro hd12
  have hst := ctx.stuck_W7_char hcU hW7 (hno c hcU) v hvA
  have hvP : v ∈ ctx.P := ctx.hAsub c hvA
  have hnd7 : ctx.need v = 7 := by
    have h := ctx.hneed_def v; rw [if_pos hvP, if_neg hst.2.1] at h; change ctx.need v = ctx.d2 v - 5 at h; omega
  have hU7 : U.card = 7 := by
    have hps := ctx.pastA_add_saved hcU hvA
    have hp_le : ctx.pastA U c v ≤ (U.erase c).card :=
      card_le_card fun c' hc' => mem_erase.mpr ⟨(mem_filter.mp hc').2.1, (mem_filter.mp hc').1⟩
    rw [card_erase_of_mem hcU] at hp_le
    have hUle7 : U.card ≤ 7 := (card_le_card (subset_univ U)).trans (by rw [card_univ, Fintype.card_fin])
    omega
  have hUuniv : U = univ := eq_of_subset_of_card_le (subset_univ U) (by rw [card_univ, Fintype.card_fin, hU7])
  have hds12 : ctx.d2 ctx.s = 12 := by
    have h1 := ctx.hsmax v hvP; have h2 := ctx.deg12 ctx.s; change ctx.d2 v ≤ ctx.d2 ctx.s at h1; omega
  have hnds6 : ctx.need ctx.s = 6 := by
    have h := ctx.hneed_def ctx.s; rw [if_pos (ctx.hFsub ctx.hsF), if_pos ctx.hsF] at h
    change ctx.need ctx.s = ctx.d2 ctx.s - 6 at h; omega
  have hsNotA : ctx.s ∉ ctx.A c := fun h => (ctx.stuck_W7_char hcU hW7 (hno c hcU) ctx.s h).2.1 ctx.hsF
  have hsAllOther : ∀ c' : Fin 7, c' ≠ c → ctx.s ∈ ctx.A c' := fun c' hne => by
    have hsub : (univ.filter fun x : Fin 7 => ctx.s ∈ ctx.A x) ⊆ univ.erase c := fun x hx =>
      mem_erase.mpr ⟨fun h => hsNotA (h ▸ (mem_filter.mp hx).2), mem_univ x⟩
    have heq : (univ.filter fun x : Fin 7 => ctx.s ∈ ctx.A x) = univ.erase c :=
      eq_of_subset_of_card_le hsub (by rw [ctx.hAdeg ctx.s (ctx.hFsub ctx.hsF), hnds6, card_erase_of_mem (mem_univ c), card_univ, Fintype.card_fin])
    have : c' ∈ univ.filter fun x : Fin 7 => ctx.s ∈ ctx.A x := heq.symm ▸ mem_erase.mpr ⟨hne, mem_univ c'⟩
    exact (mem_filter.mp this).2
  have hex7 : ∃ c' : Fin 7, c' ≠ c ∧ ctx.W c' ≤ 7 := by
    by_contra hall; push Not at hall
    have hsum : 55 ≤ ∑ x : Fin 7, ctx.W x := by
      have hsp := (add_sum_erase univ ctx.W (mem_univ c)).symm
      have hrest : 48 ≤ ∑ x ∈ univ.erase c, ctx.W x := by
        calc 48 = ∑ _x ∈ univ.erase c, 8 := by simp [card_erase_of_mem (mem_univ c)]
          _ ≤ ∑ x ∈ univ.erase c, ctx.W x := sum_le_sum fun x hx => hall x (mem_erase.mp hx).1
      omega
    have := ctx.sumW_le52_of_P4 hP4; omega
  obtain ⟨c', hne, hW'le7⟩ := hex7
  have hc'U : c' ∈ U := hUuniv.symm ▸ mem_univ c'
  have hW'ge7 : 7 ≤ ctx.W c' := ctx.W_ge_7_of_stuck hc'U (hno c' hc'U)
  exact (ctx.stuck_W7_char hc'U (by omega) (hno c' hc'U) ctx.s (hsAllOther c' hne)).2.1 ctx.hsF

lemma sumW_eq_need (ctx : CtxH1) :
    ∑ c : Fin 7, ctx.W c = 20 + 3 * ctx.n3 + ∑ v ∈ ctx.P, ctx.need v := by
  have h1 : ∑ c : Fin 7, ctx.W c = ∑ c : Fin 7, ctx.w c + ∑ c : Fin 7, (ctx.A c).card := sum_add_distrib
  have h2 : ∑ c : Fin 7, ctx.w c = 20 + 3 * ctx.n3 := by
    calc ∑ c : Fin 7, ctx.w c = ∑ c : Fin 7, (4 * ctx.a c + 3 * ctx.b c) := sum_congr rfl fun c _ => ctx.hw_ab c
      _ = 4 * ∑ c : Fin 7, ctx.a c + 3 * ∑ c : Fin 7, ctx.b c := by rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      _ = 20 + 3 * ctx.n3 := by rw [ctx.hsum_a, ctx.hsum_b]; rfl
  have h3 : ∑ c : Fin 7, (ctx.A c).card = ∑ v ∈ ctx.P, ctx.need v := by
    calc ∑ c : Fin 7, (ctx.A c).card
        = ∑ c : Fin 7, ∑ v ∈ ctx.P, (if v ∈ ctx.A c then 1 else 0) :=
          sum_congr rfl fun c _ => by
            rw [sum_boole, Nat.cast_id]; congr 1; ext v; simp only [mem_filter]
            exact ⟨fun hv => ⟨ctx.hAsub c hv, hv⟩, fun h => h.2⟩
      _ = ∑ v ∈ ctx.P, ∑ c : Fin 7, (if v ∈ ctx.A c then 1 else 0) := sum_comm
      _ = ∑ v ∈ ctx.P, ctx.need v := sum_congr rfl fun v hv => by
            rw [sum_boole, Nat.cast_id]; exact ctx.hAdeg v hv
  omega

lemma sumW_P4_52_d43 (ctx : CtxH1) (hP4 : ctx.P.card = 4) (h52 : ∑ c : Fin 7, ctx.W c = 52) :
    3 * (∑ v ∈ ctx.P, ctx.d4 v) + 2 * (∑ v ∈ ctx.P, ctx.d3 v) ≤ 6 := by
  have hsum := ctx.sumW_eq_need
  have hF2 : 2 ≤ ctx.F.card := ctx.hF_ge2 (by omega)
  have hneed_sum : (∑ v ∈ ctx.P, ctx.need v) + ctx.F.card + 5 * ctx.P.card = ∑ v ∈ ctx.P, ctx.d2 v := by
    have h1 : ∀ v ∈ ctx.P, ctx.need v + (if v ∈ ctx.F then 1 else 0) + 5 = ctx.d2 v := fun v hv => by
      have hnd := ctx.hneed_def v; rw [if_pos hv] at hnd
      change ctx.need v = if v ∈ ctx.F then ctx.d2 v - 6 else ctx.d2 v - 5 at hnd
      have hd6 := ctx.P_d2_ge6 hv; split_ifs at hnd ⊢ <;> omega
    have h2 := sum_congr rfl h1
    rw [sum_add_distrib, sum_add_distrib] at h2
    have hFsum : ∑ v ∈ ctx.P, (if v ∈ ctx.F then 1 else 0) = ctx.F.card := by
      rw [sum_boole, Nat.cast_id]; congr 1; ext v; simp only [mem_filter]
      exact ⟨fun h => h.2, fun hvF => ⟨ctx.hFsub hvF, hvF⟩⟩
    rw [hFsum] at h2; simp only [sum_const, smul_eq_mul] at h2
    change (∑ v ∈ ctx.P, ctx.need v) + ctx.F.card + ctx.P.card * 5 = ∑ v ∈ ctx.P, ctx.d2 v at h2; omega
  have h12sum : (∑ v ∈ ctx.P, ctx.d2 v) + 3 * (∑ v ∈ ctx.P, ctx.d4 v) + 2 * (∑ v ∈ ctx.P, ctx.d3 v) = 12 * ctx.P.card := by
    have h1 : ∑ v ∈ ctx.P, (ctx.d2 v + 3 * ctx.d4 v + 2 * ctx.d3 v) = ∑ _v ∈ ctx.P, 12 := sum_congr rfl fun v _ => ctx.deg12 v
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum] at h1
    simp only [sum_const, smul_eq_mul] at h1; omega
  have hn3_4 : ctx.n3 ≤ 4 := ctx.hn3_hi
  omega

lemma notMem_S_light_of_H0 (ctx : CtxH1) {v : Fin 13} {c cL : Fin 7}
    (hH0 : ctx.Hbonus v c = 0) (hne : cL ≠ c) (hwL : ctx.w cL ≤ 4) : v ∉ ctx.S cL := by
  intro hvS
  have h1 : 1 ≤ (univ.filter fun c' : Fin 7 => c' ≠ c ∧ v ∈ ctx.S c' ∧
      (ctx.w c' ≤ 4 ∨ ∃ A : ↑ctx.L3, ctx.c3 A = c' ∧ v ∈ A.1 ∧ ctx.w c + A.1.card < ctx.w c')).card :=
    card_pos.mpr ⟨cL, mem_filter.mpr ⟨mem_univ cL, hne, hvS, Or.inl hwL⟩⟩
  have h2 := ctx.Hbonus_ge_light_and_heavy v c; omega

set_option maxHeartbeats 800000 in
lemma heavy_W7_to_light_W7 (ctx : CtxH1) {U : Finset (Fin 7)} (hUsub : U ⊆ ctx.Active)
    (hP4 : 4 ≤ ctx.P.card) (hno : ∀ c ∈ U, ¬ ctx.CanLast U c)
    {cH : Fin 7} (hcHU : cH ∈ U) (hwH : 6 ≤ ctx.w cH) (hW7 : ctx.W cH = 7) :
    ∃ cL ∈ U, ctx.w cL ≤ 4 ∧ ctx.W cL = 7 := by
  by_contra hnoL; push Not at hnoL
  have hw6 : ctx.w cH = 6 := by
    obtain ⟨v, hv⟩ := (mem_filter.mp (hUsub hcHU)).2
    have : 1 ≤ (ctx.A cH).card := card_pos.mpr ⟨v, hv⟩
    dsimp only [W] at hW7; omega
  obtain ⟨v, hvA⟩ := (mem_filter.mp (hUsub hcHU)).2
  have hst := ctx.stuck_W7_char hcHU hW7 (hno cH hcHU) v hvA
  have hne12 := ctx.stuck_W7_no_d12 hP4 hno hcHU hW7 hvA
  have hvNotSL : ∀ cL ∈ ctx.Light, v ∉ ctx.S cL := fun cL hcL =>
    ctx.notMem_S_light_of_H0 hst.1 (fun h => by subst h; have := (mem_filter.mp hcL).2; omega) (mem_filter.mp hcL).2
  have hSsub : (univ.filter fun c : Fin 7 => v ∈ ctx.S c) ⊆ ctx.Heavy.erase cH := fun c hc => by
    have hvS := (mem_filter.mp hc).2
    have hne : c ≠ cH := fun h => (ctx.hAval cH v hvA).1 (h ▸ hvS)
    have hcH' : 6 ≤ ctx.w c := by
      rcases ctx.hw_split c with h4 | h6
      · exact absurd hvS (hvNotSL c (mem_filter.mpr ⟨mem_univ c, h4⟩))
      · exact h6
    exact mem_erase.mpr ⟨hne, mem_filter.mpr ⟨mem_univ c, hcH'⟩⟩
  have hHle2 : ctx.Heavy.card ≤ 2 := by have := ctx.heavy_le; have : ctx.n3 ≤ 4 := ctx.hn3_hi; omega
  have hcH_H : cH ∈ ctx.Heavy := mem_filter.mpr ⟨mem_univ cH, hwH⟩
  have hScard_le1 : ctx.d4 v + ctx.d3 v ≤ 1 := by
    rw [← ctx.card_S_mem_eq_dL3 v]
    have hc := card_le_card hSsub
    rw [card_erase_of_mem hcH_H] at hc; omega
  have h12 := ctx.deg12 v
  have hdL1 : ctx.d4 v + ctx.d3 v = 1 := by omega
  have hH2 : ctx.Heavy.card = 2 := by
    rw [← ctx.card_S_mem_eq_dL3 v] at hdL1
    have hc := card_le_card hSsub
    rw [card_erase_of_mem hcH_H] at hc; omega
  have hL5 : ctx.Light.card = 5 := by have := ctx.light_add_heavy; omega
  have her1 : (ctx.Heavy.erase cH).card = 1 := by rw [card_erase_of_mem hcH_H, hH2]
  obtain ⟨cH2, hcH2_eq⟩ := card_eq_one.mp her1
  have hcH2_mem : cH2 ∈ ctx.Heavy.erase cH := hcH2_eq ▸ mem_singleton_self cH2
  have hcH2_ne : cH2 ≠ cH := (mem_erase.mp hcH2_mem).1
  have hcH2_w6 : 6 ≤ ctx.w cH2 := (mem_filter.mp (mem_of_mem_erase hcH2_mem)).2
  have hvSH2 : v ∈ ctx.S cH2 := by
    have hpos : 0 < (univ.filter fun c : Fin 7 => v ∈ ctx.S c).card := by rw [ctx.card_S_mem_eq_dL3 v]; omega
    obtain ⟨c, hc⟩ := card_pos.mp hpos
    have hc_eq : c = cH2 := mem_singleton.mp (hcH2_eq ▸ hSsub hc)
    exact hc_eq ▸ (mem_filter.mp hc).2
  have hvNotAH2 : v ∉ ctx.A cH2 := fun h => (ctx.hAval cH2 v h).1 hvSH2
  have hWL_ge7 : ∀ cL ∈ ctx.Light, 7 ≤ ctx.W cL := fun cL hcL => by
    by_cases hvAL : v ∈ ctx.A cL
    · have hcLU : cL ∈ U := by
        by_contra hnU
        have hpos : 1 ≤ ctx.saved U v := card_pos.mpr ⟨cL, mem_filter.mpr ⟨mem_univ cL, hnU, hvAL⟩⟩
        omega
      exact ctx.W_ge_7_of_stuck hcLU (hno cL hcLU)
    · have hav := ctx.avail_light_ge2 (ctx.hAsub cH hvA) (mem_filter.mp hcL).2 (hvNotSL cL hcL)
      have hm := ctx.moveH hvA (hvNotSL cL hcL) hvAL (by omega) hwH (mem_filter.mp hcL).2
      omega
  let AvL := ctx.Light.filter fun cL => v ∈ ctx.A cL
  have hAvL_inU : ∀ cL ∈ AvL, cL ∈ U ∧ 8 ≤ ctx.W cL := fun cL hcL => by
    have hcLU : cL ∈ U := by
      by_contra hnU
      have hpos : 1 ≤ ctx.saved U v := card_pos.mpr ⟨cL, mem_filter.mpr ⟨mem_univ cL, hnU, (mem_filter.mp hcL).2⟩⟩
      omega
    have h7 := ctx.W_ge_7_of_stuck hcLU (hno cL hcLU)
    have hne7 := hnoL cL hcLU (mem_filter.mp (mem_filter.mp hcL).1).2
    exact ⟨hcLU, by omega⟩
  have hAvL_card : AvL.card = ctx.need v - 1 := by
    have htot := ctx.hAdeg v (ctx.hAsub cH hvA)
    have hEq : (univ.filter fun c : Fin 7 => v ∈ ctx.A c) = insert cH AvL := by
      ext c; simp only [AvL, Light, mem_filter, mem_univ, true_and, mem_insert]; constructor
      · intro hvAc
        by_cases h1 : c = cH
        · exact Or.inl h1
        · right; refine ⟨?_, hvAc⟩
          rcases ctx.hw_split c with h4 | h6
          · exact h4
          · exfalso
            have hc_eq : c = cH2 := mem_singleton.mp (hcH2_eq ▸ mem_erase.mpr ⟨h1, mem_filter.mpr ⟨mem_univ c, h6⟩⟩)
            exact hvNotAH2 (hc_eq ▸ hvAc)
      · rintro (rfl | ⟨_, hvAc⟩); exact hvA; exact hvAc
    have hcH_not : cH ∉ AvL := fun h => by have := (mem_filter.mp (mem_filter.mp h).1).2; omega
    rw [hEq, card_insert_of_notMem hcH_not] at htot; omega
  have hnd_v : ctx.need v = ctx.d2 v - 5 := by
    have h := ctx.hneed_def v; rw [if_pos (ctx.hAsub cH hvA), if_neg hst.2.1] at h
    change ctx.need v = ctx.d2 v - 5 at h; exact h
  have hWH2_lb : (if ctx.d4 v = 1 then 7 else 6) ≤ ctx.W cH2 := by
    split_ifs with hd4
    · have hex4 : ∃ b ∈ ctx.L, b.card = 4 ∧ v ∈ b := by
        obtain ⟨b, hb⟩ := card_pos.mp (by omega : 0 < ctx.d4 v)
        exact ⟨b, (mem_filter.mp hb).1, (mem_filter.mp hb).2.1, (mem_filter.mp hb).2.2⟩
      obtain ⟨b, hbL, hb4, hvb⟩ := hex4
      have hbL3 : b ∈ ctx.L3 := mem_filter.mpr ⟨hbL, by omega⟩
      have hcb_mem : ctx.c3 ⟨b, hbL3⟩ ∈ univ.filter fun c : Fin 7 => v ∈ ctx.S c := by
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        rw [ctx.hS_def]; exact mem_biUnion.mpr ⟨⟨b, hbL3⟩, mem_filter.mpr ⟨mem_attach _ _, rfl⟩, hvb⟩
      have hcb_eq : ctx.c3 ⟨b, hbL3⟩ = cH2 := mem_singleton.mp (hcH2_eq ▸ hSsub hcb_mem)
      have hwh2_ge7 : 7 ≤ ctx.w cH2 := by
        have hb_sub : b ⊆ ctx.S cH2 := fun x hx => by
          rw [ctx.hS_def]; exact mem_biUnion.mpr ⟨⟨b, hbL3⟩, mem_filter.mpr ⟨mem_attach _ _, hcb_eq⟩, hx⟩
        have hcnt2 : 2 ≤ ((ctx.L3.attach.filter fun A => ctx.c3 A = cH2)).card := by
          rw [ctx.hcnt_ab]; have := ctx.hw_ab cH2; omega
        obtain ⟨B, hBF, hBne⟩ := exists_mem_ne (by omega : 1 < ((ctx.L3.attach.filter fun A => ctx.c3 A = cH2)).card) ⟨b, hbL3⟩
        have hdisj : Disjoint b B.1 := by
          by_contra hnd; rw [Finset.not_disjoint_iff] at hnd
          obtain ⟨x, hxb, hxB⟩ := hnd
          exact ctx.hc3 ⟨b, hbL3⟩ B (Ne.symm hBne) ⟨x, mem_inter.mpr ⟨hxb, hxB⟩⟩ (hcb_eq.trans (mem_filter.mp hBF).2.symm)
        have hBsub : B.1 ⊆ ctx.S cH2 := fun x hx => by
          rw [ctx.hS_def]; exact mem_biUnion.mpr ⟨B, hBF, hx⟩
        have hc := card_le_card (union_subset hb_sub hBsub)
        rw [card_union_of_disjoint hdisj, ← ctx.hw_def cH2, hb4] at hc
        have hB3 : 3 ≤ B.1.card := (mem_filter.mp B.2).2
        omega
      dsimp only [W]; omega
    · dsimp only [W]; omega
  have hsum_ge52 : 52 ≤ ∑ c : Fin 7, ctx.W c := by
    have hL_sum : 35 + AvL.card ≤ ∑ c ∈ ctx.Light, ctx.W c := by
      have hsp : ∑ c ∈ ctx.Light, ctx.W c = ∑ c ∈ AvL, ctx.W c + ∑ c ∈ ctx.Light \ AvL, ctx.W c :=
        (sum_sdiff (filter_subset _ _)).symm.trans (add_comm _ _)
      have h1 : 8 * AvL.card ≤ ∑ c ∈ AvL, ctx.W c := by
        calc 8 * AvL.card = ∑ _c ∈ AvL, 8 := by simp [mul_comm]
          _ ≤ ∑ c ∈ AvL, ctx.W c := sum_le_sum fun c hc => (hAvL_inU c hc).2
      have h2 : 7 * (ctx.Light \ AvL).card ≤ ∑ c ∈ ctx.Light \ AvL, ctx.W c := by
        calc 7 * (ctx.Light \ AvL).card = ∑ _c ∈ ctx.Light \ AvL, 7 := by simp [mul_comm]
          _ ≤ ∑ c ∈ ctx.Light \ AvL, ctx.W c := sum_le_sum fun c hc => hWL_ge7 c (mem_sdiff.mp hc).1
      have hcs : (ctx.Light \ AvL).card = 5 - AvL.card := by rw [card_sdiff_of_subset (filter_subset _ _), hL5]
      have hAvle5 : AvL.card ≤ 5 := (card_le_card (filter_subset _ _)).trans (by omega)
      omega
    have hu : ctx.Light ∪ ctx.Heavy = univ := by
      ext c; simp only [Light, Heavy, mem_union, mem_filter, mem_univ, true_and, iff_true]; exact ctx.hw_split c
    have hd : Disjoint ctx.Light ctx.Heavy := disjoint_left.mpr fun c h1 h2 => by
      have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    have hH_eq : ctx.Heavy = {cH, cH2} := by
      ext c; simp only [mem_insert, mem_singleton]; constructor
      · intro hc; by_cases h1 : c = cH; exact Or.inl h1
        exact Or.inr (mem_singleton.mp (hcH2_eq ▸ mem_erase.mpr ⟨h1, hc⟩))
      · rintro (h | h); · rw [h]; exact hcH_H
        · rw [h]; exact mem_of_mem_erase hcH2_mem
    have hsum_all : ∑ c : Fin 7, ctx.W c = ∑ c ∈ ctx.Light, ctx.W c + ctx.W cH + ctx.W cH2 := by
      conv_lhs => rw [← hu]
      rw [sum_union hd, hH_eq, sum_pair hcH2_ne.symm]; omega
    split_ifs at hWH2_lb <;> omega
  have hsum52 := ctx.sumW_le52_of_P4 hP4
  have hsum_eq52 : ∑ c : Fin 7, ctx.W c = 52 := by omega
  have hP4eq : ctx.P.card = 4 := by
    by_contra hne; have := ctx.sumW_P5 (by omega); omega
  obtain ⟨cL, hcL_Av⟩ := card_pos.mp (by omega : 0 < AvL.card)
  obtain ⟨hcLU, hWL8⟩ := hAvL_inU cL hcL_Av
  have hwL4 : ctx.w cL ≤ 4 := (mem_filter.mp (mem_filter.mp hcL_Av).1).2
  have hAL_le4 : (ctx.A cL).card ≤ 4 := (card_le_card (ctx.hAsub cL)).trans (by omega)
  have hWL_eq8 : ctx.W cL = 8 := by dsimp only [W] at hWL8 ⊢; omega
  have hwL_eq4 : ctx.w cL = 4 := by dsimp only [W] at hWL_eq8; omega
  have hAL_eqP : ctx.A cL = ctx.P := eq_of_subset_of_card_le (ctx.hAsub cL) (by dsimp only [W] at hWL_eq8; omega)
  have hU_le5 : U.card ≤ 5 := by
    have hex_outL : (ctx.Light \ AvL).Nonempty := by
      have hcs : (ctx.Light \ AvL).card = 5 - AvL.card := by rw [card_sdiff_of_subset (filter_subset _ _), hL5]
      exact card_pos.mp (by omega)
    obtain ⟨cL2, hcL2⟩ := hex_outL
    have hcL2_L : cL2 ∈ ctx.Light := (mem_sdiff.mp hcL2).1
    have hcL2_notAv : cL2 ∉ AvL := (mem_sdiff.mp hcL2).2
    have hL_sum_eq : ∑ c ∈ ctx.Light, ctx.W c = 35 + AvL.card := by
      have hu : ctx.Light ∪ ctx.Heavy = univ := by
        ext c; simp only [Light, Heavy, mem_union, mem_filter, mem_univ, true_and, iff_true]; exact ctx.hw_split c
      have hd : Disjoint ctx.Light ctx.Heavy := disjoint_left.mpr fun c h1 h2 => by
        have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
      have hH_eq : ctx.Heavy = {cH, cH2} := by
        ext c; simp only [mem_insert, mem_singleton]; constructor
        · intro hc; by_cases h1 : c = cH; exact Or.inl h1
          exact Or.inr (mem_singleton.mp (hcH2_eq ▸ mem_erase.mpr ⟨h1, hc⟩))
        · rintro (h | h); · rw [h]; exact hcH_H
          · rw [h]; exact mem_of_mem_erase hcH2_mem
      have hsum_all : ∑ c : Fin 7, ctx.W c = ∑ c ∈ ctx.Light, ctx.W c + ctx.W cH + ctx.W cH2 := by
        conv_lhs => rw [← hu]
        rw [sum_union hd, hH_eq, sum_pair hcH2_ne.symm]; omega
      have hL_lb : 35 + AvL.card ≤ ∑ c ∈ ctx.Light, ctx.W c := by
        have hsp : ∑ c ∈ ctx.Light, ctx.W c = ∑ c ∈ AvL, ctx.W c + ∑ c ∈ ctx.Light \ AvL, ctx.W c :=
          (sum_sdiff (filter_subset _ _)).symm.trans (add_comm _ _)
        have h1 : 8 * AvL.card ≤ ∑ c ∈ AvL, ctx.W c := by
          calc 8 * AvL.card = ∑ _c ∈ AvL, 8 := by simp [mul_comm]
            _ ≤ ∑ c ∈ AvL, ctx.W c := sum_le_sum fun c hc => (hAvL_inU c hc).2
        have h2 : 7 * (ctx.Light \ AvL).card ≤ ∑ c ∈ ctx.Light \ AvL, ctx.W c := by
          calc 7 * (ctx.Light \ AvL).card = ∑ _c ∈ ctx.Light \ AvL, 7 := by simp [mul_comm]
            _ ≤ ∑ c ∈ ctx.Light \ AvL, ctx.W c := sum_le_sum fun c hc => hWL_ge7 c (mem_sdiff.mp hc).1
        have hcs : (ctx.Light \ AvL).card = 5 - AvL.card := by rw [card_sdiff_of_subset (filter_subset _ _), hL5]
        have hAvle5 : AvL.card ≤ 5 := (card_le_card (filter_subset _ _)).trans (by omega)
        omega
      split_ifs at hWH2_lb <;> omega
    have hWL2_7 : ctx.W cL2 = 7 := by
      by_contra hne7
      have h8 : 8 ≤ ctx.W cL2 := by have := hWL_ge7 cL2 hcL2_L; omega
      have hsp : ∑ c ∈ ctx.Light, ctx.W c = ∑ c ∈ AvL, ctx.W c + ctx.W cL2 + ∑ c ∈ (ctx.Light \ AvL).erase cL2, ctx.W c := by
        have h1 : ∑ c ∈ ctx.Light, ctx.W c = ∑ c ∈ AvL, ctx.W c + ∑ c ∈ ctx.Light \ AvL, ctx.W c :=
          (sum_sdiff (filter_subset _ _)).symm.trans (add_comm _ _)
        rw [h1, ← add_sum_erase _ _ hcL2]; omega
      have h1 : 8 * AvL.card ≤ ∑ c ∈ AvL, ctx.W c := by
        calc 8 * AvL.card = ∑ _c ∈ AvL, 8 := by simp [mul_comm]
          _ ≤ ∑ c ∈ AvL, ctx.W c := sum_le_sum fun c hc => (hAvL_inU c hc).2
      have h2 : 7 * ((ctx.Light \ AvL).erase cL2).card ≤ ∑ c ∈ (ctx.Light \ AvL).erase cL2, ctx.W c := by
        calc 7 * ((ctx.Light \ AvL).erase cL2).card = ∑ _c ∈ (ctx.Light \ AvL).erase cL2, 7 := by simp [mul_comm]
          _ ≤ ∑ c ∈ (ctx.Light \ AvL).erase cL2, ctx.W c := sum_le_sum fun c hc => hWL_ge7 c (mem_sdiff.mp (mem_of_mem_erase hc)).1
      have hcs : (ctx.Light \ AvL).card = 5 - AvL.card := by rw [card_sdiff_of_subset (filter_subset _ _), hL5]
      have her := card_erase_of_mem hcL2
      omega
    have hcL2_notU : cL2 ∉ U := fun h => hnoL cL2 h (mem_filter.mp hcL2_L).2 hWL2_7
    have hcH2_notU : cH2 ∉ U := by
      intro hU
      have hW7_2 : 7 ≤ ctx.W cH2 := ctx.W_ge_7_of_stuck hU (hno cH2 hU)
      have hWH2_eq : ctx.W cH2 = if ctx.d4 v = 1 then 7 else 6 := by
        have hu : ctx.Light ∪ ctx.Heavy = univ := by
          ext c; simp only [Light, Heavy, mem_union, mem_filter, mem_univ, true_and, iff_true]; exact ctx.hw_split c
        have hd : Disjoint ctx.Light ctx.Heavy := disjoint_left.mpr fun c h1 h2 => by
          have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
        have hH_eq : ctx.Heavy = {cH, cH2} := by
          ext c; simp only [mem_insert, mem_singleton]; constructor
          · intro hc; by_cases h1 : c = cH; exact Or.inl h1
            exact Or.inr (mem_singleton.mp (hcH2_eq ▸ mem_erase.mpr ⟨h1, hc⟩))
          · rintro (h | h); · rw [h]; exact hcH_H
            · rw [h]; exact mem_of_mem_erase hcH2_mem
        have hsum_all : ∑ c : Fin 7, ctx.W c = ∑ c ∈ ctx.Light, ctx.W c + ctx.W cH + ctx.W cH2 := by
          conv_lhs => rw [← hu]
          rw [sum_union hd, hH_eq, sum_pair hcH2_ne.symm]; omega
        split_ifs at hWH2_lb ⊢ <;> omega
      split_ifs at hWH2_eq with hd4
      · -- W cH2 = 7, w cH2 >= 7 => (A cH2).card = 0, contradicting cH2 ∈ Active!
        obtain ⟨u, hu⟩ := (mem_filter.mp (hUsub hU)).2
        have hpos : 1 ≤ (ctx.A cH2).card := card_pos.mpr ⟨u, hu⟩
        have : 7 ≤ ctx.w cH2 := by
          by_contra hlt; have hw2_6 : ctx.w cH2 = 6 := by omega
          have hex4 : ∃ b ∈ ctx.L, b.card = 4 ∧ v ∈ b := by
            obtain ⟨b, hb⟩ := card_pos.mp (by omega : 0 < ctx.d4 v)
            exact ⟨b, (mem_filter.mp hb).1, (mem_filter.mp hb).2.1, (mem_filter.mp hb).2.2⟩
          obtain ⟨b, hbL, hb4, hvb⟩ := hex4
          have hbL3 : b ∈ ctx.L3 := mem_filter.mpr ⟨hbL, by omega⟩
          have hcb_eq : ctx.c3 ⟨b, hbL3⟩ = cH2 := mem_singleton.mp (hcH2_eq ▸ hSsub (mem_filter.mpr ⟨mem_univ _, by
            rw [ctx.hS_def]; exact mem_biUnion.mpr ⟨⟨b, hbL3⟩, mem_filter.mpr ⟨mem_attach _ _, rfl⟩, hvb⟩⟩))
          have hcnt2 : 2 ≤ (ctx.L3.attach.filter fun A => ctx.c3 A = cH2).card := by
            rw [ctx.hcnt_ab]; have := ctx.hw_ab cH2; omega
          obtain ⟨B, hBF, hBne⟩ := exists_mem_ne (by omega : 1 < (ctx.L3.attach.filter fun A => ctx.c3 A = cH2).card) ⟨b, hbL3⟩
          have hdisj : Disjoint b B.1 := by
            by_contra hnd; rw [Finset.not_disjoint_iff] at hnd
            obtain ⟨x, hxb, hxB⟩ := hnd
            exact ctx.hc3 ⟨b, hbL3⟩ B (Ne.symm hBne) ⟨x, mem_inter.mpr ⟨hxb, hxB⟩⟩ (hcb_eq.trans (mem_filter.mp hBF).2.symm)
          have hb_sub : b ⊆ ctx.S cH2 := fun x hx => by
            rw [ctx.hS_def]; exact mem_biUnion.mpr ⟨⟨b, hbL3⟩, mem_filter.mpr ⟨mem_attach _ _, hcb_eq⟩, hx⟩
          have hB_sub : B.1 ⊆ ctx.S cH2 := fun x hx => by rw [ctx.hS_def]; exact mem_biUnion.mpr ⟨B, hBF, hx⟩
          have hc := card_le_card (union_subset hb_sub hB_sub)
          rw [card_union_of_disjoint hdisj, ← ctx.hw_def cH2, hb4] at hc
          have hB3 : 3 ≤ B.1.card := (mem_filter.mp B.2).2; omega
        dsimp only [W] at hWH2_eq; omega
      · have hW6 : ctx.W cH2 = 6 := hWH2_eq; omega
    have hne_2 : cL2 ≠ cH2 := fun h => by subst h; have := (mem_filter.mp hcL2_L).2; omega
    have hsubU : U ⊆ univ \ {cL2, cH2} := fun c hc => mem_sdiff.mpr ⟨mem_univ c, fun h => by
      rcases mem_insert.mp h with rfl | h'; exact hcL2_notU hc; exact hcH2_notU ((mem_singleton.mp h') ▸ hc)⟩
    have hc := card_le_card hsubU
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_pair hne_2] at hc; exact hc
  have hd43 := ctx.sumW_P4_52_d43 hP4eq hsum_eq52
  have hex_u12 : ∃ u ∈ ctx.P, ctx.d2 u = 12 := by
    by_contra hall; push Not at hall
    have hge2 : ∀ x ∈ ctx.P, 2 ≤ 3 * ctx.d4 x + 2 * ctx.d3 x := fun x hx => by
      have := ctx.deg12 x; have := hall x hx; omega
    have hsum8 : 8 ≤ ∑ x ∈ ctx.P, (3 * ctx.d4 x + 2 * ctx.d3 x) := by
      calc 8 = ∑ _x ∈ ctx.P, 2 := by simp [hP4eq]
        _ ≤ ∑ x ∈ ctx.P, (3 * ctx.d4 x + 2 * ctx.d3 x) := sum_le_sum hge2
    rw [sum_add_distrib, ← mul_sum, ← mul_sum] at hsum8; omega
  obtain ⟨u, huP, hu12⟩ := hex_u12
  have hF2 : 2 ≤ ctx.F.card := ctx.hF_ge2 (by omega)
  obtain ⟨f, hfF, hfu⟩ := exists_mem_ne (by omega : 1 < ctx.F.card) u
  have huA : u ∈ ctx.A cL := hAL_eqP.symm ▸ huP
  have hfA : f ∈ ctx.A cL := hAL_eqP.symm ▸ ctx.hFsub hfF
  have hsc_all : ∀ x ∈ ctx.A cL, 2 ≤ ctx.score U cL x := fun x hx => by
    have := ctx.master_score hcLU hx; omega
  have hsc_f : 3 ≤ ctx.score U cL f := by
    have := ctx.master_score hcLU hfA; rw [if_pos hfF] at this; omega
  have hsc_u : 4 ≤ ctx.score U cL u := by
    have := ctx.score_ge_of_Ucard hcLU huA; omega
  refine hno cL hcLU (Or.inl fun b => ?_)
  by_cases hb4 : 4 ≤ b
  · exact (card_le_card (filter_subset _ _)).trans (by omega)
  · by_cases hb3 : b = 3
    · have hsub : (ctx.A cL).filter (fun x => ctx.score U cL x ≤ b) ⊆ (ctx.A cL).erase u := fun x hx =>
        mem_erase.mpr ⟨fun h => by subst h; have := (mem_filter.mp hx).2; omega, (mem_filter.mp hx).1⟩
      have hc := card_le_card hsub; rw [card_erase_of_mem huA] at hc; omega
    · by_cases hb2 : b = 2
      · have hsub : (ctx.A cL).filter (fun x => ctx.score U cL x ≤ b) ⊆ ((ctx.A cL).erase u).erase f := fun x hx =>
          mem_erase.mpr ⟨fun h => by subst h; have := (mem_filter.mp hx).2; omega,
            mem_erase.mpr ⟨fun h => by subst h; have := (mem_filter.mp hx).2; omega, (mem_filter.mp hx).1⟩⟩
        have hc := card_le_card hsub
        rw [card_erase_of_mem (mem_erase.mpr ⟨hfu, hfA⟩), card_erase_of_mem huA] at hc; omega
      · have h0 : ((ctx.A cL).filter fun x => ctx.score U cL x ≤ b).card = 0 := by
          rw [card_eq_zero, eq_empty_iff_forall_notMem]
          intro x hx; have := hsc_all x (mem_filter.mp hx).1; have := (mem_filter.mp hx).2; omega
        omega

lemma W0W1_le9 (ctx : CtxH1) :
    3 * (ctx.P.filter fun v => ctx.d4 v = 0).card + (ctx.P.filter fun v => ctx.d4 v = 1).card ≤ 9 := by
  let L4 := ctx.L.filter fun b => b.card = 4
  let W0 := univ.filter fun v : Fin 13 => ctx.d4 v = 0
  let W1 := univ.filter fun v : Fin 13 => ctx.d4 v = 1
  let Q := univ.filter fun v : Fin 13 => 2 ≤ ctx.d4 v
  have hsub0 : (ctx.P.filter fun v => ctx.d4 v = 0) ⊆ W0 := fun v hv => mem_filter.mpr ⟨mem_univ v, (mem_filter.mp hv).2⟩
  have hsub1 : (ctx.P.filter fun v => ctx.d4 v = 1) ⊆ W1 := fun v hv => mem_filter.mpr ⟨mem_univ v, (mem_filter.mp hv).2⟩
  have hsum20 : ∑ v : Fin 13, ctx.d4 v = 20 := by
    calc ∑ v : Fin 13, ctx.d4 v
        = ∑ v : Fin 13, ∑ b ∈ L4, (if v ∈ b then 1 else 0) :=
          sum_congr rfl fun v _ => by
            change (ctx.L.filter fun b => b.card = 4 ∧ v ∈ b).card = _
            rw [sum_boole, Nat.cast_id]; congr 1; ext b; simp [L4, and_assoc]
      _ = ∑ b ∈ L4, ∑ v : Fin 13, (if v ∈ b then 1 else 0) := sum_comm
      _ = ∑ b ∈ L4, b.card := sum_congr rfl fun b _ => by
            rw [sum_boole, Nat.cast_id]; congr 1; ext v; simp
      _ = ∑ _b ∈ L4, 4 := sum_congr rfl fun b hb => (mem_filter.mp hb).2
      _ = 20 := by simp [L4, ctx.hn4]
  have hpair10 : ∑ v : Fin 13, Nat.choose (ctx.d4 v) 2 ≤ 10 := by
    let Bv : Fin 13 → Finset (Finset (Fin 13)) := fun v => L4.filter fun b => v ∈ b
    have hBv_card : ∀ v, (Bv v).card = ctx.d4 v := fun v => by
      change (Bv v).card = (ctx.L.filter fun b => b.card = 4 ∧ v ∈ b).card
      congr 1; ext b; simp [Bv, L4, and_assoc]
    have hpw : ((univ : Finset (Fin 13)) : Set (Fin 13)).PairwiseDisjoint fun v => (Bv v).powersetCard 2 :=
      fun u _ v _ huv => disjoint_left.mpr fun p hpu hpv => by
        obtain ⟨hpus, hpuc⟩ := mem_powersetCard.mp hpu
        obtain ⟨hpvs, _⟩ := mem_powersetCard.mp hpv
        obtain ⟨b1, b2, hne, rfl⟩ := card_eq_two.mp hpuc
        have hb1u := mem_filter.mp (hpus (mem_insert_self b1 {b2}))
        have hb2u := mem_filter.mp (hpus (mem_insert_of_mem (mem_singleton_self b2)))
        have hb1v := mem_filter.mp (hpvs (mem_insert_self b1 {b2}))
        have hb2v := mem_filter.mp (hpvs (mem_insert_of_mem (mem_singleton_self b2)))
        have h2 : 2 ≤ (b1 ∩ b2).card := by
          have hsub : ({u, v} : Finset (Fin 13)) ⊆ b1 ∩ b2 :=
            insert_subset (mem_inter.mpr ⟨hb1u.2, hb2u.2⟩)
              (singleton_subset_iff.mpr (mem_inter.mpr ⟨hb1v.2, hb2v.2⟩))
          have := card_le_card hsub; rw [card_pair huv] at this; exact this
        have hl := ctx.hlin b1 (mem_filter.mp hb1u.1).1 b2 (mem_filter.mp hb2u.1).1 hne; omega
    have hsubP2 : (univ : Finset (Fin 13)).biUnion (fun v => (Bv v).powersetCard 2) ⊆ L4.powersetCard 2 :=
      biUnion_subset.mpr fun v _ p hp =>
        mem_powersetCard.mpr ⟨(mem_powersetCard.mp hp).1.trans (filter_subset _ _), (mem_powersetCard.mp hp).2⟩
    have hc := card_le_card hsubP2
    rw [card_biUnion hpw, card_powersetCard, show L4.card = 5 from ctx.hn4] at hc
    have hsum_eq : ∑ v : Fin 13, ((Bv v).powersetCard 2).card = ∑ v : Fin 13, Nat.choose (ctx.d4 v) 2 :=
      sum_congr rfl fun v _ => by rw [card_powersetCard, hBv_card v]
    rw [hsum_eq] at hc; exact hc
  have hd01 : Disjoint W0 W1 := disjoint_left.mpr fun v h0 h1 => by
    have := (mem_filter.mp h0).2; have := (mem_filter.mp h1).2; omega
  have hd01Q : Disjoint (W0 ∪ W1) Q := disjoint_left.mpr fun v h01 hQ => by
    have := (mem_filter.mp hQ).2
    rcases mem_union.mp h01 with h0 | h1
    · have := (mem_filter.mp h0).2; omega
    · have := (mem_filter.mp h1).2; omega
  have hu : (W0 ∪ W1) ∪ Q = univ := by
    ext v; simp only [W0, W1, Q, mem_union, mem_filter, mem_univ, true_and, iff_true]; omega
  have hcard13 : W0.card + W1.card + Q.card = 13 := by
    have h1 := card_union_of_disjoint hd01Q
    rw [hu, card_univ, Fintype.card_fin, card_union_of_disjoint hd01] at h1; omega
  have hsumQ : W1.card + ∑ v ∈ Q, ctx.d4 v = 20 := by
    have h1 : ∑ v : Fin 13, ctx.d4 v = ∑ v ∈ W0, ctx.d4 v + ∑ v ∈ W1, ctx.d4 v + ∑ v ∈ Q, ctx.d4 v := by
      conv_lhs => rw [← hu]
      rw [sum_union hd01Q, sum_union hd01]
    have hW0z : ∑ v ∈ W0, ctx.d4 v = 0 := sum_eq_zero fun v hv => (mem_filter.mp hv).2
    have hW1c : ∑ v ∈ W1, ctx.d4 v = W1.card := by
      calc ∑ v ∈ W1, ctx.d4 v = ∑ _v ∈ W1, 1 := sum_congr rfl fun v hv => (mem_filter.mp hv).2
        _ = W1.card := by simp
    omega
  have hch2 : ∀ x : ℕ, 2 * x ≤ 3 + Nat.choose x 2 := fun x => by
    match x with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | n + 3 =>
      have : Nat.choose (n + 3) 2 = (n + 3) * (n + 2) / 2 := Nat.choose_two_right (n + 3)
      rw [this]; have : 4 * (n + 3) ≤ (n + 3) * (n + 2) + 6 := by nlinarith
      omega
  have hQ_ineq : 2 * ∑ v ∈ Q, ctx.d4 v ≤ 3 * Q.card + ∑ v ∈ Q, Nat.choose (ctx.d4 v) 2 := by
    calc 2 * ∑ v ∈ Q, ctx.d4 v = ∑ v ∈ Q, 2 * ctx.d4 v := mul_sum _ _ _
      _ ≤ ∑ v ∈ Q, (3 + Nat.choose (ctx.d4 v) 2) := sum_le_sum fun v _ => hch2 _
      _ = 3 * Q.card + ∑ v ∈ Q, Nat.choose (ctx.d4 v) 2 := by rw [sum_add_distrib]; simp [mul_comm]
  have hQpair : ∑ v ∈ Q, Nat.choose (ctx.d4 v) 2 ≤ 10 :=
    (sum_le_sum_of_subset (subset_univ Q)).trans hpair10
  have hc0 := card_le_card hsub0
  have hc1 := card_le_card hsub1
  omega

lemma W_le_13 (ctx : CtxH1) (c : Fin 7) : ctx.W c ≤ 13 := by
  have hd : Disjoint (ctx.S c) (ctx.A c) := disjoint_right.mpr fun v hvA => (ctx.hAval c v hvA).1
  have hc := (card_le_card (subset_univ (ctx.S c ∪ ctx.A c))).trans (by rw [card_univ, Fintype.card_fin])
  rw [card_union_of_disjoint hd, ← ctx.hw_def c] at hc; exact hc

lemma Hbonus_le_dL3 (ctx : CtxH1) (v : Fin 13) (c : Fin 7) :
    ctx.Hbonus v c ≤ ctx.d4 v + ctx.d3 v := by
  rw [← ctx.dL3_eq v]
  exact card_le_card fun b hb => by
    obtain ⟨hbL, hb3, hvb, _⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨hbL, hb3, hvb⟩

lemma Hbonus_ge_dL3_sub_heavy (ctx : CtxH1) {v : Fin 13} {c : Fin 7} (hvS : v ∉ ctx.S c) :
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

set_option maxHeartbeats 800000 in
lemma peel_U_sub_heavy (ctx : CtxH1) {U : Finset (Fin 7)} (hUsub : U ⊆ ctx.Active)
    (hUne : U.Nonempty) (hP4 : 4 ≤ ctx.P.card) (hno : ∀ c ∈ U, ¬ ctx.CanLast U c)
    (hall8 : ∀ c ∈ U, 8 ≤ ctx.W c) (hU_H : U ⊆ ctx.Heavy) : False := by
  by_cases hall11 : ∀ c ∈ U, ctx.w c = 11
  · obtain ⟨c, hcU, hcl⟩ := ctx.peel_all_w11 hUne hall11; exact hno c hcU hcl
  push Not at hall11
  let U10 := U.filter fun c => ctx.w c ≤ 10
  have hU10ne : U10.Nonempty := by
    obtain ⟨c, hcU, hne11⟩ := hall11
    exact ⟨c, mem_filter.mpr ⟨hcU, by have := ctx.hw_le11 c; omega⟩⟩
  obtain ⟨c0, hc0_10, hc0_min⟩ := Finset.exists_min_image U10 ctx.W hU10ne
  have hc0U : c0 ∈ U := (mem_filter.mp hc0_10).1
  have hw0_le10 : ctx.w c0 ≤ 10 := (mem_filter.mp hc0_10).2
  have hw0_ge6 : 6 ≤ ctx.w c0 := (mem_filter.mp (hU_H hc0U)).2
  have hW0_ge8 : 8 ≤ ctx.W c0 := hall8 c0 hc0U
  have hW0_le13 : ctx.W c0 ≤ 13 := ctx.W_le_13 c0
  have hH_le2 : ctx.Heavy.card ≤ 2 := by have := ctx.heavy_le; have : ctx.n3 ≤ 4 := ctx.hn3_hi; omega
  have hH_ge1 : 1 ≤ ctx.Heavy.card := card_pos.mpr ⟨c0, hU_H hc0U⟩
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
  by_cases hRem : (ctx.Light \ Low).Nonempty
  · obtain ⟨cBig, hcBig⟩ := hRem
    have hcBig_L : cBig ∈ ctx.Light := (mem_sdiff.mp hcBig).1
    have hWBig_ge : ctx.W c0 ≤ ctx.W cBig := by
      by_contra hlt
      exact (mem_sdiff.mp hcBig).2 (mem_filter.mpr ⟨hcBig_L, by omega⟩)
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
        calc Low.card * (ctx.W c0 - 4) = ∑ _c ∈ Low, (ctx.W c0 - 4) := by simp
          _ ≤ ∑ c ∈ Low, ctx.W c := sum_le_sum hLow_lb
      have h2 : (ctx.Light \ Low).card * ctx.W c0 ≤ ∑ c ∈ ctx.Light \ Low, ctx.W c := by
        calc (ctx.Light \ Low).card * ctx.W c0 = ∑ _c ∈ ctx.Light \ Low, ctx.W c0 := by simp
          _ ≤ ∑ c ∈ ctx.Light \ Low, ctx.W c := sum_le_sum fun c hc => by
              by_contra hlt; exact (mem_sdiff.mp hc).2 (mem_filter.mpr ⟨(mem_sdiff.mp hc).1, by omega⟩)
      have hcs : Low.card + (ctx.Light \ Low).card = ctx.Light.card := by
        have hsubL : Low ⊆ ctx.Light := filter_subset _ _
        rw [card_sdiff_of_subset hsubL]
        have hle := card_le_card hsubL; omega
      have hLlin : Low.card * (ctx.W c0 - 4) + 4 * Low.card = Low.card * ctx.W c0 := by
        have : Low.card * (ctx.W c0 - 4) + Low.card * 4 = Low.card * (ctx.W c0 - 4 + 4) := (mul_add _ _ _).symm
        rw [Nat.sub_add_cancel (by omega)] at this; linarith
      nlinarith
    have huLH : ctx.Light ∪ ctx.Heavy = univ := by
      ext c; simp only [Light, Heavy, mem_union, mem_filter, mem_univ, true_and, iff_true]; exact ctx.hw_split c
    have hdLH : Disjoint ctx.Light ctx.Heavy := disjoint_left.mpr fun c h1 h2 => by
      have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    have hsum_all : ∑ c : Fin 7, ctx.W c = ∑ c ∈ ctx.Light, ctx.W c + ∑ c ∈ ctx.Heavy, ctx.W c := by
      conv_lhs => rw [← huLH]
      rw [sum_union hdLH]
    have hsum52 := ctx.sumW_le52_of_P4 hP4
    by_cases hH1 : ctx.Heavy.card = 1
    · have hL6 : ctx.Light.card = 6 := by have := ctx.light_add_heavy; omega
      rw [hL6] at hL_sum
      have hHeq : ctx.Heavy = {c0} :=
        (eq_of_subset_of_card_le (singleton_subset_iff.mpr (hU_H hc0U)) (by rw [card_singleton]; omega)).symm
      have hUeq : U = {c0} :=
        (eq_of_subset_of_card_le (singleton_subset_iff.mpr hc0U) (by
          rw [card_singleton]; exact (card_le_card hU_H).trans (by omega))).symm
      have hW0_8 : ctx.W c0 = 8 := by rw [hHeq, sum_singleton] at hsum_all; omega
      refine hno c0 hc0U (Or.inl fun b => ?_)
      by_cases hbr : (ctx.A c0).card ≤ b
      · exact (card_le_card (filter_subset _ _)).trans hbr
      · have h0 : ((ctx.A c0).filter fun v => ctx.score U c0 v ≤ b).card = 0 := by
          rw [card_eq_zero, eq_empty_iff_forall_notMem]
          intro v hv
          have hvA := (mem_filter.mp hv).1
          have hsc := ctx.score_ge_of_Ucard hc0U hvA
          have hHer : (ctx.Heavy.erase c0).card = 0 := by rw [hHeq, erase_singleton, card_empty]
          have hHb := ctx.Hbonus_ge_dL3_sub_heavy (ctx.hAval c0 v hvA).1
          have h12 := ctx.deg12 v; have hq := ctx.P_q_le3 (ctx.hAsub c0 hvA)
          have hU1 : U.card = 1 := by rw [hUeq, card_singleton]
          have hle := (mem_filter.mp hv).2; dsimp only [W] at hW0_8; omega
        omega
    · have hH2 : ctx.Heavy.card = 2 := by omega
      have hL5 : ctx.Light.card = 5 := by have := ctx.light_add_heavy; omega
      rw [hL5] at hL_sum
      have hc0H : c0 ∈ ctx.Heavy := hU_H hc0U
      have her1 : (ctx.Heavy.erase c0).card = 1 := by rw [card_erase_of_mem hc0H, hH2]
      obtain ⟨cH2, hcH2_eq⟩ := card_eq_one.mp her1
      have hcH2_mem : cH2 ∈ ctx.Heavy.erase c0 := hcH2_eq ▸ mem_singleton_self cH2
      have hcH2_ne : cH2 ≠ c0 := (mem_erase.mp hcH2_mem).1
      have hcH2_w6 : 6 ≤ ctx.w cH2 := (mem_filter.mp (mem_of_mem_erase hcH2_mem)).2
      have hHeq : ctx.Heavy = {c0, cH2} := by
        ext c; simp only [mem_insert, mem_singleton]; constructor
        · intro hc; by_cases h1 : c = c0; exact Or.inl h1
          exact Or.inr (mem_singleton.mp (hcH2_eq ▸ mem_erase.mpr ⟨h1, hc⟩))
        · rintro (h | h); · rw [h]; exact hc0H
          · rw [h]; exact mem_of_mem_erase hcH2_mem
      have hWH_sum : ∑ c ∈ ctx.Heavy, ctx.W c = ctx.W c0 + ctx.W cH2 := by rw [hHeq, sum_pair hcH2_ne.symm]
      have hWH2_ge6 : 6 ≤ ctx.W cH2 := by dsimp only [W]; omega
      have hW0_le9 : ctx.W c0 ≤ 9 := by omega
      by_cases hW0_9 : ctx.W c0 = 9
      · have hABig5 : 5 ≤ (ctx.A cBig).card := by
          have := (mem_filter.mp hcBig_L).2; dsimp only [W] at hWBig_ge hW0_9; omega
        have hP5 : 5 ≤ ctx.P.card := hABig5.trans (card_le_card (ctx.hAsub cBig))
        have h51 := ctx.sumW_P5 hP5; omega
      · have hW0_8 : ctx.W c0 = 8 := by omega
        have hLow_le1 : Low.card ≤ 1 := by omega
        have hLow_eq1 : Low.card = 1 := by omega
        by_cases hcH2U : cH2 ∈ U
        · have hWH2_8 : 8 ≤ ctx.W cH2 := hall8 cH2 hcH2U
          have hP4eq : ctx.P.card = 4 := by
            by_contra hne; have := ctx.sumW_P5 (by omega); omega
          have hRem4 : (ctx.Light \ Low).card = 4 := by
            rw [card_sdiff_of_subset (filter_subset _ _), hL5, hLow_eq1]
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
        · have hUeq : U = {c0} := by
            ext c; simp only [mem_singleton]; constructor
            · intro hcU
              have hcH := hU_H hcU
              rw [hHeq, mem_insert, mem_singleton] at hcH
              rcases hcH with rfl | rfl; rfl; exact absurd hcU hcH2U
            · rintro rfl; exact hc0U
          refine hno c0 hc0U (Or.inl fun b => ?_)
          by_cases hbr : (ctx.A c0).card ≤ b
          · exact (card_le_card (filter_subset _ _)).trans hbr
          · have h0 : ((ctx.A c0).filter fun v => ctx.score U c0 v ≤ b).card = 0 := by
              rw [card_eq_zero, eq_empty_iff_forall_notMem]
              intro v hv
              have hvA := (mem_filter.mp hv).1
              have hsc := ctx.score_ge_of_Ucard hc0U hvA
              have hHb := ctx.Hbonus_ge_dL3_sub_heavy (ctx.hAval c0 v hvA).1
              have h12 := ctx.deg12 v; have hq := ctx.P_q_le3 (ctx.hAsub c0 hvA)
              have hU1 : U.card = 1 := by rw [hUeq, card_singleton]
              have hle := (mem_filter.mp hv).2; dsimp only [W] at hW0_8; omega
            omega
  · rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at hRem
    have hLow_eq : Low = ctx.Light := Subset.antisymm (filter_subset _ _) hRem
    have hLow_card : Low.card = ctx.Light.card := congrArg Finset.card hLow_eq
    by_cases hH1 : ctx.Heavy.card = 1
    · have hL6 : ctx.Light.card = 6 := by have := ctx.light_add_heavy; omega
      have hW0_13 : ctx.W c0 = 13 := by omega
      have hdSA : Disjoint (ctx.S c0) (ctx.A c0) := disjoint_right.mpr fun v hvA => (ctx.hAval c0 v hvA).1
      have hSA_univ : ctx.S c0 ∪ ctx.A c0 = univ :=
        eq_of_subset_of_card_le (subset_univ _) (by
          rw [card_union_of_disjoint hdSA, ← ctx.hw_def c0, card_univ, Fintype.card_fin]; exact hW0_13.ge)
      have hall_tight : ∀ v ∈ ctx.A c0, v ∉ ctx.F ∧ ctx.Hbonus v c0 + ctx.saved U v = 6 := by
        have hge : ∀ v ∈ ctx.A c0, (ctx.A c0).card - 1 ≤ ctx.score U c0 v := fun v hvA => by
          have hms := ctx.master_score hc0U hvA; have hd := hdb v hvA
          dsimp only [W] at hW0_13; omega
        have hall_eq : ∀ v ∈ ctx.A c0, ctx.score U c0 v = (ctx.A c0).card - 1 := by
          by_contra hex; push Not at hex
          obtain ⟨v0, hv0A, hv0ne⟩ := hex
          have hv0ge : (ctx.A c0).card ≤ ctx.score U c0 v0 := by have := hge v0 hv0A; omega
          refine hno c0 hc0U (Or.inl fun b => ?_)
          by_cases hbr : (ctx.A c0).card ≤ b
          · exact (card_le_card (filter_subset _ _)).trans hbr
          · by_cases hbe : b = (ctx.A c0).card - 1
            · have hsub : (ctx.A c0).filter (fun v => ctx.score U c0 v ≤ b) ⊆ (ctx.A c0).erase v0 := fun v hv => by
                refine mem_erase.mpr ⟨fun h => ?_, (mem_filter.mp hv).1⟩
                subst h; have := (mem_filter.mp hv).2; omega
              have hc := card_le_card hsub; rw [card_erase_of_mem hv0A] at hc; omega
            · have h0 : ((ctx.A c0).filter fun v => ctx.score U c0 v ≤ b).card = 0 := by
                rw [card_eq_zero, eq_empty_iff_forall_notMem]
                intro v hv; have := hge v (mem_filter.mp hv).1; have := (mem_filter.mp hv).2; omega
              omega
        intro v hvA
        have hms := ctx.master_score hc0U hvA
        have hd := hdb v hvA
        have heq := hall_eq v hvA
        have hApos : 1 ≤ (ctx.A c0).card := card_pos.mpr ⟨v, hvA⟩
        dsimp only [W] at hW0_13
        have hnF : v ∉ ctx.F := fun hvF => by rw [if_pos hvF] at hms; omega
        rw [if_neg hnF] at hms; exact ⟨hnF, by omega⟩
      obtain ⟨v0, hv0A⟩ := (mem_filter.mp (hUsub hc0U)).2
      obtain ⟨hv0nF, hv0_6⟩ := hall_tight v0 hv0A
      have hHb_le := ctx.Hbonus_le_dL3 v0 c0
      have hps := ctx.pastA_add_saved hc0U hv0A
      have hnd := ctx.hneed_def v0; rw [if_pos (ctx.hAsub c0 hv0A), if_neg hv0nF] at hnd
      change ctx.need v0 = ctx.d2 v0 - 5 at hnd
      have h12 := ctx.deg12 v0
      have hd2_12 : ctx.d2 v0 = 12 := by omega
      have hds_12 : ctx.d2 ctx.s = 12 := by
        have h1 := ctx.hsmax v0 (ctx.hAsub c0 hv0A); have h2 := ctx.deg12 ctx.s
        change ctx.d2 v0 ≤ ctx.d2 ctx.s at h1; omega
      have hsNotS : ctx.s ∉ ctx.S c0 := fun hS => by
        have hpos : 1 ≤ (univ.filter fun c : Fin 7 => ctx.s ∈ ctx.S c).card :=
          card_pos.mpr ⟨c0, mem_filter.mpr ⟨mem_univ c0, hS⟩⟩
        rw [ctx.card_S_mem_eq_dL3 ctx.s] at hpos; have := ctx.deg12 ctx.s; omega
      have hsA : ctx.s ∈ ctx.A c0 := by
        have hmem : ctx.s ∈ ctx.S c0 ∪ ctx.A c0 := hSA_univ.symm ▸ mem_univ ctx.s
        rcases mem_union.mp hmem with hS | hA
        · exact absurd hS hsNotS
        · exact hA
      exact (hall_tight ctx.s hsA).1 ctx.hsF
    · have hH2 : ctx.Heavy.card = 2 := by omega
      have hL5 : ctx.Light.card = 5 := by have := ctx.light_add_heavy; omega
      have hW0_12 : 12 ≤ ctx.W c0 := by omega
      have hw0_le8 : ctx.w c0 ≤ 8 := by
        by_contra hgt; have h1 : ctx.Heavy.card = 1 := ctx.h9_H1 c0 (by omega); omega
      have hA0_ge4 : 4 ≤ (ctx.A c0).card := by dsimp only [W] at hW0_12; omega
      have hsubW0 : ctx.A c0 ⊆ ctx.P.filter fun v => ctx.d4 v = 0 := fun v hvA => by
        refine mem_filter.mpr ⟨ctx.hAsub c0 hvA, ?_⟩
        have hd5 : 5 ≤ ctx.Hbonus v c0 + ctx.saved U v := by have := hdb v hvA; omega
        have hHb_le := ctx.Hbonus_le_dL3 v c0
        have hps := ctx.pastA_add_saved hc0U hvA
        have hnd := ctx.hneed_def v; rw [if_pos (ctx.hAsub c0 hvA)] at hnd
        change ctx.need v = if v ∈ ctx.F then ctx.d2 v - 6 else ctx.d2 v - 5 at hnd
        have h12 := ctx.deg12 v
        split_ifs at hnd <;> omega
      have hc4 := hA0_ge4.trans (card_le_card hsubW0)
      have hW09 := ctx.W0W1_le9; omega

lemma sumW_le_46_of_d2s_le8 (ctx : CtxH1) (hP4 : 4 ≤ ctx.P.card) (hds8 : ctx.d2 ctx.s ≤ 8) :
    ∑ c : Fin 7, ctx.W c ≤ 46 := by
  have hsum := ctx.sumW_eq_need
  have hF2 : 2 ≤ ctx.F.card := ctx.hF_ge2 hP4
  let P0 := ctx.P.filter fun v => ctx.d4 v = 0
  let P1 := ctx.P.filter fun v => ctx.d4 v = 1
  have hu : P0 ∪ P1 = ctx.P := by
    ext v; simp only [P0, P1, mem_union, mem_filter]; constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hv; have hq := ctx.P_q_le3 hv; by_cases h0 : ctx.d4 v = 0; exact Or.inl ⟨hv, h0⟩; exact Or.inr ⟨hv, by omega⟩
  have hd : Disjoint P0 P1 := disjoint_left.mpr fun v h0 h1 => by
    have := (mem_filter.mp h0).2; have := (mem_filter.mp h1).2; omega
  have hPcard : P0.card + P1.card = ctx.P.card := by rw [← card_union_of_disjoint hd, hu]
  have hnd_ub : ∀ v ∈ ctx.P, ctx.need v + (if v ∈ ctx.F then 1 else 0) ≤ if ctx.d4 v = 0 then 3 else 2 := fun v hv => by
    have hnd := ctx.hneed_def v; rw [if_pos hv] at hnd
    change ctx.need v = if v ∈ ctx.F then ctx.d2 v - 6 else ctx.d2 v - 5 at hnd
    have hmax := ctx.hsmax v hv; change ctx.d2 v ≤ ctx.d2 ctx.s at hmax
    have h12 := ctx.deg12 v; have hq := ctx.P_q_le3 hv; have hd6 := ctx.P_d2_ge6 hv
    have hd4_cases : ctx.d4 v = 0 ∨ ctx.d4 v = 1 := by omega
    rcases hd4_cases with h0 | h1
    · rw [if_pos h0]; split_ifs at hnd ⊢ <;> omega
    · rw [if_neg (by omega : ctx.d4 v ≠ 0)]; split_ifs at hnd ⊢ <;> omega
  have hsum_ub : (∑ v ∈ ctx.P, ctx.need v) + ctx.F.card ≤ 3 * P0.card + 2 * P1.card := by
    have h1 := sum_le_sum hnd_ub
    rw [sum_add_distrib] at h1
    have hFsum : ∑ v ∈ ctx.P, (if v ∈ ctx.F then 1 else 0) = ctx.F.card := by
      rw [sum_boole, Nat.cast_id]; congr 1; ext v; simp only [mem_filter]
      exact ⟨fun h => h.2, fun hvF => ⟨ctx.hFsub hvF, hvF⟩⟩
    have hRsum : ∑ v ∈ ctx.P, (if ctx.d4 v = 0 then 3 else 2) = 3 * P0.card + 2 * P1.card := by
      conv_lhs => rw [← hu]
      rw [sum_union hd]
      have s0 : ∑ v ∈ P0, (if ctx.d4 v = 0 then 3 else 2) = 3 * P0.card := by
        calc ∑ v ∈ P0, (if ctx.d4 v = 0 then 3 else 2) = ∑ _v ∈ P0, 3 := sum_congr rfl fun v hv => if_pos (mem_filter.mp hv).2
          _ = 3 * P0.card := by simp [mul_comm]
      have s1 : ∑ v ∈ P1, (if ctx.d4 v = 0 then 3 else 2) = 2 * P1.card := by
        calc ∑ v ∈ P1, (if ctx.d4 v = 0 then 3 else 2) = ∑ _v ∈ P1, 2 := sum_congr rfl fun v hv => if_neg (by have := (mem_filter.mp hv).2; omega)
          _ = 2 * P1.card := by simp [mul_comm]
      omega
    rw [hFsum, hRsum] at h1; exact h1
  have hW0W1 : 3 * P0.card + P1.card ≤ 9 := ctx.W0W1_le9
  have hPle8 := ctx.hP_le8
  have hn3_4 : ctx.n3 ≤ 4 := ctx.hn3_hi
  omega

set_option maxHeartbeats 1200000 in
lemma peel_WL_ge9 (ctx : CtxH1) {U : Finset (Fin 7)} (hP4 : 4 ≤ ctx.P.card)
    (hHpos : 1 ≤ ctx.Heavy.card) (hno : ∀ c ∈ U, ¬ ctx.CanLast U c)
    (hall8 : ∀ c ∈ U, 8 ≤ ctx.W c) (hULne : (U ∩ ctx.Light).Nonempty)
    (hall9 : ∀ c ∈ U ∩ ctx.Light, 9 ≤ ctx.W c) : False := by
  obtain ⟨c0, hc0_UL, hc0_min⟩ := Finset.exists_min_image (U ∩ ctx.Light) ctx.W hULne
  have hc0U : c0 ∈ U := (mem_inter.mp hc0_UL).1
  have hc0L : c0 ∈ ctx.Light := (mem_inter.mp hc0_UL).2
  have hw0_le4 : ctx.w c0 ≤ 4 := (mem_filter.mp hc0L).2
  have hW0_ge9 : 9 ≤ ctx.W c0 := hall9 c0 hc0_UL
  have hA0_lb : ctx.W c0 - 4 ≤ (ctx.A c0).card := by dsimp only [W]; omega
  have hP5 : 5 ≤ ctx.P.card := (by omega : 5 ≤ (ctx.A c0).card).trans (card_le_card (ctx.hAsub c0))
  have hsum51 := ctx.sumW_P5 hP5
  have hH_le2 : ctx.Heavy.card ≤ 2 := by have := ctx.heavy_le; have : ctx.n3 ≤ 4 := ctx.hn3_hi; omega
  let UL := U ∩ ctx.Light
  let UH := U ∩ ctx.Heavy
  let Low := ctx.Light.filter fun c => c ∉ U ∧ ctx.W c + 2 ≤ ctx.W c0
  let Mid := (ctx.Light \ U) \ Low
  have hLow_sub : Low ⊆ ctx.Light := filter_subset _ _
  have hdb : ∀ v ∈ ctx.A c0, Low.card ≤ ctx.Hbonus v c0 + ctx.saved U v := fun v hvA => by
    have hsub : Low ⊆ univ.filter fun c' : Fin 7 => c' ∉ U ∧ ctx.w c' ≤ 4 ∧
        (ctx.W c' + 2 ≤ ctx.W c0 ∨ (6 ≤ ctx.w c0 ∧ ctx.W c' + 1 ≤ ctx.W c0)) := fun c hc =>
      mem_filter.mpr ⟨mem_univ c, (mem_filter.mp hc).2.1, (mem_filter.mp (mem_filter.mp hc).1).2, Or.inl (mem_filter.mp hc).2.2⟩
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
  have hLow_W : ∀ c ∈ Low, ctx.W c0 - 4 ≤ ctx.W c := fun c hc => by
    have hsub : ctx.A c0 ⊆ ctx.S c ∪ ctx.A c := fun v hvA => by
      by_cases hvS : v ∈ ctx.S c
      · exact mem_union_left _ hvS
      · by_cases hvA' : v ∈ ctx.A c
        · exact mem_union_right _ hvA'
        · exfalso
          have hav := ctx.avail_light_ge2 (ctx.hAsub c0 hvA) (mem_filter.mp (mem_filter.mp hc).1).2 hvS
          have hm := ctx.move1 hvA hvS hvA' (by omega); have := (mem_filter.mp hc).2.2; omega
    have h1 := (card_le_card hsub).trans (card_union_le (ctx.S c) (ctx.A c))
    rw [← ctx.hw_def c] at h1; dsimp only [W] at hW0_ge9 ⊢; omega
  have hd1 : Disjoint UL Low := disjoint_left.mpr fun c h1 h2 => (mem_filter.mp h2).2.1 (mem_inter.mp h1).1
  have hd2 : Disjoint (UL ∪ Low) Mid := disjoint_left.mpr fun c h1 h2 => by
    rcases mem_union.mp h1 with hU | hL
    · exact (mem_sdiff.mp (mem_sdiff.mp h2).1).2 (mem_inter.mp hU).1
    · exact (mem_sdiff.mp h2).2 hL
  have huL : (UL ∪ Low) ∪ Mid = ctx.Light := by
    ext c; simp only [UL, Low, Mid, mem_union, mem_inter, mem_sdiff, mem_filter]
    constructor
    · rintro ((⟨_, hL⟩ | ⟨hL, _⟩) | ⟨⟨hL, _⟩, _⟩) <;> exact hL
    · intro hL; by_cases hU : c ∈ U
      · exact Or.inl (Or.inl ⟨hU, hL⟩)
      · by_cases hW : ctx.W c + 2 ≤ ctx.W c0
        · exact Or.inl (Or.inr ⟨hL, hU, hW⟩)
        · exact Or.inr ⟨⟨hL, hU⟩, fun h => hW h.2.2⟩
  have hcardL : UL.card + Low.card + Mid.card = ctx.Light.card := by
    have h1 := card_union_of_disjoint hd2
    rw [huL, card_union_of_disjoint hd1] at h1; omega
  have hsumL_split : ∑ c ∈ ctx.Light, ctx.W c = ∑ c ∈ UL, ctx.W c + ∑ c ∈ Low, ctx.W c + ∑ c ∈ Mid, ctx.W c := by
    conv_lhs => rw [← huL]
    rw [sum_union hd2, sum_union hd1]
  have hsumUL : UL.card * ctx.W c0 ≤ ∑ c ∈ UL, ctx.W c := by
    calc UL.card * ctx.W c0 = ∑ _c ∈ UL, ctx.W c0 := by simp
      _ ≤ ∑ c ∈ UL, ctx.W c := sum_le_sum fun c hc => hc0_min c hc
  have hsumLow : Low.card * (ctx.W c0 - 4) ≤ ∑ c ∈ Low, ctx.W c := by
    calc Low.card * (ctx.W c0 - 4) = ∑ _c ∈ Low, (ctx.W c0 - 4) := by simp
      _ ≤ ∑ c ∈ Low, ctx.W c := sum_le_sum hLow_W
  have hsumMid : Mid.card * (ctx.W c0 - 1) ≤ ∑ c ∈ Mid, ctx.W c := by
    calc Mid.card * (ctx.W c0 - 1) = ∑ _c ∈ Mid, (ctx.W c0 - 1) := by simp
      _ ≤ ∑ c ∈ Mid, ctx.W c := sum_le_sum fun c hc => by
          by_contra hlt
          exact (mem_sdiff.mp hc).2 (mem_filter.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp hc).1).1, (mem_sdiff.mp (mem_sdiff.mp hc).1).2, by omega⟩)
  have hsumH_lb : 6 * ctx.Heavy.card + 2 * UH.card ≤ ∑ c ∈ ctx.Heavy, ctx.W c := by
    have hsub : UH ⊆ ctx.Heavy := inter_subset_right
    have hsp : ∑ c ∈ ctx.Heavy, ctx.W c = ∑ c ∈ UH, ctx.W c + ∑ c ∈ ctx.Heavy \ UH, ctx.W c :=
      (sum_sdiff hsub).symm.trans (add_comm _ _)
    have h1 : 8 * UH.card ≤ ∑ c ∈ UH, ctx.W c := by
      calc 8 * UH.card = ∑ _c ∈ UH, 8 := by simp [mul_comm]
        _ ≤ ∑ c ∈ UH, ctx.W c := sum_le_sum fun c hc => hall8 c (mem_inter.mp hc).1
    have h2 : 6 * (ctx.Heavy \ UH).card ≤ ∑ c ∈ ctx.Heavy \ UH, ctx.W c := by
      calc 6 * (ctx.Heavy \ UH).card = ∑ _c ∈ ctx.Heavy \ UH, 6 := by simp [mul_comm]
        _ ≤ ∑ c ∈ ctx.Heavy \ UH, ctx.W c := sum_le_sum fun c hc => by
            have := (mem_filter.mp (mem_sdiff.mp hc).1).2; dsimp only [W]; omega
    have hcs : (ctx.Heavy \ UH).card + UH.card = ctx.Heavy.card := by
      rw [card_sdiff_of_subset hsub]; have := card_le_card hsub; omega
    omega
  have huLH : ctx.Light ∪ ctx.Heavy = univ := by
    ext c; simp only [Light, Heavy, mem_union, mem_filter, mem_univ, true_and, iff_true]; exact ctx.hw_split c
  have hdLH : Disjoint ctx.Light ctx.Heavy := disjoint_left.mpr fun c h1 h2 => by
    have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hsum_all : ∑ c : Fin 7, ctx.W c = ∑ c ∈ ctx.Light, ctx.W c + ∑ c ∈ ctx.Heavy, ctx.W c := by
    conv_lhs => rw [← huLH]
    rw [sum_union hdLH]
  have hLlin : Low.card * (ctx.W c0 - 4) + 4 * Low.card = Low.card * ctx.W c0 := by
    have : Low.card * (ctx.W c0 - 4) + Low.card * 4 = Low.card * (ctx.W c0 - 4 + 4) := (mul_add _ _ _).symm
    rw [Nat.sub_add_cancel (by omega)] at this; linarith
  have hMlin : Mid.card * (ctx.W c0 - 1) + Mid.card = Mid.card * ctx.W c0 := by
    have : Mid.card * (ctx.W c0 - 1) + Mid.card * 1 = Mid.card * (ctx.W c0 - 1 + 1) := (mul_add _ _ _).symm
    rw [Nat.sub_add_cancel (by omega)] at this; linarith
  have hmain_ineq : 6 * ctx.Heavy.card + 2 * UH.card + ctx.Light.card * ctx.W c0 ≤
      ∑ c : Fin 7, ctx.W c + 4 * Low.card + Mid.card := by nlinarith
  have hULpos : 1 ≤ UL.card := card_pos.mpr hULne
  have hLH7 := ctx.light_add_heavy
  have hW0_le10 : ctx.W c0 ≤ 10 := by
    by_contra hgt
    have hP7 : 7 ≤ ctx.P.card := (by omega : 7 ≤ (ctx.A c0).card).trans (card_le_card (ctx.hAsub c0))
    have hsum50 := ctx.sumW_P7 hP7
    by_cases hH1 : ctx.Heavy.card = 1
    · have hL6 : ctx.Light.card = 6 := by omega
      rw [hL6] at hmain_ineq; omega
    · have hH2 : ctx.Heavy.card = 2 := by omega
      have hL5 : ctx.Light.card = 5 := by omega
      rw [hL5] at hmain_ineq; omega
  by_cases hLow_tight : Low.card + 7 = ctx.W c0
  · -- Every v ∈ A c0 has v ∉ F and Hbonus + saved = Low.card!
    have hall_tight : ∀ v ∈ ctx.A c0, v ∉ ctx.F ∧ ctx.Hbonus v c0 + ctx.saved U v = Low.card := by
      have hge : ∀ v ∈ ctx.A c0, (ctx.A c0).card - 1 ≤ ctx.score U c0 v := fun v hvA => by
        have hms := ctx.master_score hc0U hvA; have hd := hdb v hvA; dsimp only [W] at hLow_tight; omega
      have hall_eq : ∀ v ∈ ctx.A c0, ctx.score U c0 v = (ctx.A c0).card - 1 := by
        by_contra hex; push Not at hex
        obtain ⟨v0, hv0A, hv0ne⟩ := hex
        have hv0ge : (ctx.A c0).card ≤ ctx.score U c0 v0 := by have := hge v0 hv0A; omega
        refine hno c0 hc0U (Or.inl fun b => ?_)
        by_cases hbr : (ctx.A c0).card ≤ b
        · exact (card_le_card (filter_subset _ _)).trans hbr
        · by_cases hbe : b = (ctx.A c0).card - 1
          · have hsub : (ctx.A c0).filter (fun v => ctx.score U c0 v ≤ b) ⊆ (ctx.A c0).erase v0 := fun v hv => by
              refine mem_erase.mpr ⟨fun h => ?_, (mem_filter.mp hv).1⟩
              subst h; have := (mem_filter.mp hv).2; omega
            have hc := card_le_card hsub; rw [card_erase_of_mem hv0A] at hc; omega
          · have h0 : ((ctx.A c0).filter fun v => ctx.score U c0 v ≤ b).card = 0 := by
              rw [card_eq_zero, eq_empty_iff_forall_notMem]
              intro v hv; have := hge v (mem_filter.mp hv).1; have := (mem_filter.mp hv).2; omega
            omega
      intro v hvA
      have hms := ctx.master_score hc0U hvA; have hd := hdb v hvA; have heq := hall_eq v hvA
      dsimp only [W] at hLow_tight
      have hnF : v ∉ ctx.F := fun hvF => by rw [if_pos hvF] at hms; omega
      rw [if_neg hnF] at hms; exact ⟨hnF, by omega⟩
    have hdisjAF : Disjoint (ctx.A c0) ctx.F := disjoint_left.mpr fun v hvA hvF => (hall_tight v hvA).1 hvF
    have hF2 : 2 ≤ ctx.F.card := ctx.hF_ge2 hP4
    have hP_ge : ctx.W c0 - 2 ≤ ctx.P.card := by
      have hc := card_le_card (union_subset (ctx.hAsub c0) ctx.hFsub)
      rw [card_union_of_disjoint hdisjAF] at hc; omega
    have hMid0 : Mid.card = 0 := by
      by_contra hpos
      obtain ⟨cM, hcM⟩ := card_pos.mp (by omega : 0 < Mid.card)
      have hcM_L : cM ∈ ctx.Light := (mem_sdiff.mp (mem_sdiff.mp hcM).1).1
      have hcM_notU : cM ∉ U := (mem_sdiff.mp (mem_sdiff.mp hcM).1).2
      have hcM_notLow : cM ∉ Low := (mem_sdiff.mp hcM).2
      have hWM_ge : ctx.W c0 - 1 ≤ ctx.W cM := by
        by_contra hlt; exact hcM_notLow (mem_filter.mpr ⟨hcM_L, hcM_notU, by omega⟩)
      have hAM_ge4 : 4 ≤ (ctx.A cM).card := by
        have hwM := (mem_filter.mp hcM_L).2
        have hW8 : 8 ≤ ctx.W cM := by omega
        dsimp only [W] at hW8; omega
      have hdisjAM : Disjoint (ctx.A c0) (ctx.A cM) := disjoint_left.mpr fun v hvA0 hvAM => by
        let HitS := univ.filter fun c' : Fin 7 => c' ≠ c0 ∧ v ∈ ctx.S c' ∧
          (ctx.w c' ≤ 4 ∨ ∃ A : ↑ctx.L3, ctx.c3 A = c' ∧ v ∈ A.1 ∧ ctx.w c0 + A.1.card < ctx.w c')
        let HitA := univ.filter fun c' : Fin 7 => c' ∉ U ∧ v ∈ ctx.A c'
        have hsub : insert cM Low ⊆ HitS ∪ HitA := by
          intro c' hc'
          rcases mem_insert.mp hc' with hEq | hc'Low
          · rw [hEq]; exact mem_union_right _ (mem_filter.mpr ⟨mem_univ cM, hcM_notU, hvAM⟩)
          · have hw4 := (mem_filter.mp (mem_filter.mp hc'Low).1).2
            have hc'U := (mem_filter.mp hc'Low).2.1
            by_cases hvS : v ∈ ctx.S c'
            · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ c', fun h => hc'U (h ▸ hc0U), hvS, Or.inl hw4⟩)
            · by_cases hvA' : v ∈ ctx.A c'
              · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ c', hc'U, hvA'⟩)
              · exfalso
                have hav := ctx.avail_light_ge2 (ctx.hAsub c0 hvA0) hw4 hvS
                have hm := ctx.move1 hvA0 hvS hvA' (by omega); have := (mem_filter.mp hc'Low).2.2; omega
        have hc1 := (card_le_card hsub).trans (card_union_le HitS HitA)
        rw [card_insert_of_notMem hcM_notLow] at hc1
        have hHb : HitS.card ≤ ctx.Hbonus v c0 := ctx.Hbonus_ge_light_and_heavy v c0
        have ht := (hall_tight v hvA0).2; change Low.card + 1 ≤ HitS.card + ctx.saved U v at hc1; omega
      have hP9 : 9 ≤ ctx.P.card := by
        have hc := card_le_card (union_subset (ctx.hAsub c0) (ctx.hAsub cM))
        rw [card_union_of_disjoint hdisjAM] at hc; omega
      have := ctx.hP_le8; omega
    by_cases hW0_10 : ctx.W c0 = 10
    · have hP8 : ctx.P.card = 8 := by have := ctx.hP_le8; omega
      have hsum49 := ctx.sumW_P8 hP8
      by_cases hH1 : ctx.Heavy.card = 1
      · have hL6 : ctx.Light.card = 6 := by omega
        rw [hL6] at hmain_ineq; omega
      · have hH2 : ctx.Heavy.card = 2 := by omega
        have hL5 : ctx.Light.card = 5 := by omega
        rw [hL5] at hmain_ineq; omega
    · have hW0_9 : ctx.W c0 = 9 := by omega
      have hsum50 := ctx.sumW_P7 (by omega)
      have hH2 : ctx.Heavy.card = 2 := by
        by_contra hne; have hH1 : ctx.Heavy.card = 1 := by omega
        have hL6 : ctx.Light.card = 6 := by omega
        rw [hL6] at hmain_ineq; omega
      have hL5 : ctx.Light.card = 5 := by omega
      rw [hL5] at hmain_ineq
      have hUH0 : UH.card = 0 := by omega
      have hUL3 : UL.card = 3 := by omega
      have hUL_s : ∀ c ∈ UL, 9 + (if ctx.s ∈ ctx.A c then 1 else 0) ≤ ctx.W c := fun c hc => by
        have h9 := hall9 c hc
        split_ifs with hsA
        · by_contra hlt; have hW9 : ctx.W c = 9 := by omega
          have hcU : c ∈ U := (mem_inter.mp hc).1
          have hdb_c : ∀ v ∈ ctx.A c, 2 ≤ ctx.Hbonus v c + ctx.saved U v := fun v hvA => by
            have hsub : Low ⊆ univ.filter fun c' : Fin 7 => c' ∉ U ∧ ctx.w c' ≤ 4 ∧
                (ctx.W c' + 2 ≤ ctx.W c ∨ (6 ≤ ctx.w c ∧ ctx.W c' + 1 ≤ ctx.W c)) := fun c' hc' =>
              mem_filter.mpr ⟨mem_univ c', (mem_filter.mp hc').2.1, (mem_filter.mp (mem_filter.mp hc').1).2,
                Or.inl (by have := (mem_filter.mp hc').2.2; omega)⟩
            have hc2 := card_le_card hsub; exact (by omega : 2 ≤ Low.card).trans (hc2.trans (ctx.double_bonus_of_light_out hcU hvA))
          have hge : ∀ v ∈ ctx.A c, (ctx.A c).card - 1 ≤ ctx.score U c v := fun v hvA => by
            have hms := ctx.master_score hcU hvA; have hd := hdb_c v hvA; dsimp only [W] at hW9; omega
          have hs_ge : (ctx.A c).card ≤ ctx.score U c ctx.s := by
            have hms := ctx.master_score hcU hsA; rw [if_pos ctx.hsF] at hms; have hd := hdb_c ctx.s hsA
            dsimp only [W] at hW9; omega
          refine hno c hcU (Or.inl fun b => ?_)
          by_cases hbr : (ctx.A c).card ≤ b
          · exact (card_le_card (filter_subset _ _)).trans hbr
          · by_cases hbe : b = (ctx.A c).card - 1
            · have hsub : (ctx.A c).filter (fun v => ctx.score U c v ≤ b) ⊆ (ctx.A c).erase ctx.s := fun v hv => by
                refine mem_erase.mpr ⟨fun h => ?_, (mem_filter.mp hv).1⟩
                subst h; have := (mem_filter.mp hv).2; omega
              have hc1 := card_le_card hsub; rw [card_erase_of_mem hsA] at hc1; omega
            · have h0 : ((ctx.A c).filter fun v => ctx.score U c v ≤ b).card = 0 := by
                rw [card_eq_zero, eq_empty_iff_forall_notMem]
                intro v hv; have := hge v (mem_filter.mp hv).1; have := (mem_filter.mp hv).2; omega
              omega
        · exact h9
      have hLow_s : ∀ c ∈ Low, 5 + (if ctx.s ∈ ctx.A c then 1 else 0) ≤ ctx.W c := fun c hc => by
        split_ifs with hsA
        · have hsub : insert ctx.s (ctx.A c0) ⊆ ctx.S c ∪ ctx.A c := by
            intro v hv
            rcases mem_insert.mp hv with rfl | hvA0
            · exact mem_union_right _ hsA
            · by_cases hvS : v ∈ ctx.S c
              · exact mem_union_left _ hvS
              · by_cases hvA' : v ∈ ctx.A c
                · exact mem_union_right _ hvA'
                · exfalso
                  have hav := ctx.avail_light_ge2 (ctx.hAsub c0 hvA0) (mem_filter.mp (mem_filter.mp hc).1).2 hvS
                  have hm := ctx.move1 hvA0 hvS hvA' (by omega); have := (mem_filter.mp hc).2.2; omega
          have hsNot : ctx.s ∉ ctx.A c0 := fun h => (hall_tight ctx.s h).1 ctx.hsF
          have h1 := (card_le_card hsub).trans (card_union_le (ctx.S c) (ctx.A c))
          rw [card_insert_of_notMem hsNot, ← ctx.hw_def c] at h1; dsimp only [W]; omega
        · have := hLow_W c hc; omega
      have hH_s : ∀ c ∈ ctx.Heavy, 6 + (if ctx.s ∈ ctx.A c then 1 else 0) ≤ ctx.W c := fun c hc => by
        have hw6 := (mem_filter.mp hc).2
        split_ifs with hsA
        · have h1 : 1 ≤ (ctx.A c).card := card_pos.mpr ⟨ctx.s, hsA⟩; dsimp only [W]; omega
        · dsimp only [W]; omega
      have hsum_s : 49 + ctx.need ctx.s ≤ ∑ c : Fin 7, ctx.W c := by
        have hMid_e : Mid = ∅ := card_eq_zero.mp hMid0
        have hs1 := sum_le_sum hUL_s; rw [sum_add_distrib] at hs1; simp only [sum_const, smul_eq_mul] at hs1
        have hs2 := sum_le_sum hLow_s; rw [sum_add_distrib] at hs2; simp only [sum_const, smul_eq_mul] at hs2
        have hs3 := sum_le_sum hH_s; rw [sum_add_distrib] at hs3; simp only [sum_const, smul_eq_mul] at hs3
        have htot_s : ∑ c : Fin 7, (if ctx.s ∈ ctx.A c then 1 else 0) = ctx.need ctx.s := by
          rw [sum_boole, Nat.cast_id]; exact ctx.hAdeg ctx.s (ctx.hFsub ctx.hsF)
        have hsp_s : ∑ c : Fin 7, (if ctx.s ∈ ctx.A c then 1 else 0) =
            ∑ c ∈ UL, (if ctx.s ∈ ctx.A c then 1 else 0) +
            ∑ c ∈ Low, (if ctx.s ∈ ctx.A c then 1 else 0) +
            ∑ c ∈ ctx.Heavy, (if ctx.s ∈ ctx.A c then 1 else 0) := by
          conv_lhs => rw [← huLH]
          rw [sum_union hdLH]; conv_lhs => rw [← huL]
          rw [sum_union hd2, sum_union hd1, hMid_e, sum_empty, add_zero]
        rw [hMid_e, sum_empty, add_zero] at hsumL_split
        omega
      have hnds_le1 : ctx.need ctx.s ≤ 1 := by omega
      have hds_le7 : ctx.d2 ctx.s ≤ 7 := by
        have h := ctx.hneed_def ctx.s; rw [if_pos (ctx.hFsub ctx.hsF), if_pos ctx.hsF] at h
        change ctx.need ctx.s = ctx.d2 ctx.s - 6 at h; omega
      have h46 := ctx.sumW_le_46_of_d2s_le8 hP4 (by omega); omega
  · -- Subcase B: Low.card + 8 <= W c0!
    have hLow_le : Low.card + 8 ≤ ctx.W c0 := by omega
    have hH2 : ctx.Heavy.card = 2 := by
      by_contra hne; have hH1 : ctx.Heavy.card = 1 := by omega
      have hL6 : ctx.Light.card = 6 := by omega
      rw [hL6] at hmain_ineq; omega
    have hL5 : ctx.Light.card = 5 := by omega
    rw [hL5] at hmain_ineq
    have hW0_9 : ctx.W c0 = 9 := by omega
    have hLow1 : Low.card = 1 := by omega
    have hUH0 : UH.card = 0 := by omega
    have hUL_le2 : UL.card ≤ 2 := by omega
    obtain ⟨c1, hc1_eq⟩ := card_eq_one.mp hLow1
    have hc1_Low : c1 ∈ Low := hc1_eq ▸ mem_singleton_self c1
    have hc1_L : c1 ∈ ctx.Light := (mem_filter.mp hc1_Low).1
    have hWc1_ge5 : 5 ≤ ctx.W c1 := by have := hLow_W c1 hc1_Low; omega
    have hWc1_le6 : ctx.W c1 ≤ 6 := by
      have h1 : 9 * UL.card ≤ ∑ c ∈ UL, ctx.W c := by nlinarith
      have h2 : 8 * Mid.card ≤ ∑ c ∈ Mid, ctx.W c := by nlinarith
      rw [hc1_eq, sum_singleton] at hsumL_split; omega
    let T := ctx.S c1 ∪ ctx.A c1
    have hTcard : T.card = ctx.W c1 := by
      have hd : Disjoint (ctx.S c1) (ctx.A c1) := disjoint_right.mpr fun v hvA => (ctx.hAval c1 v hvA).1
      rw [card_union_of_disjoint hd, ← ctx.hw_def c1]; rfl
    have hLight_subT : ∀ c ∈ ctx.Light, ctx.A c ⊆ T := fun c hcL => by
      by_cases hc1 : c = c1
      · subst hc1; exact subset_union_right
      · have hWc8 : 8 ≤ ctx.W c := by
          by_cases hU : c ∈ U
          · exact hall9 c (mem_inter.mpr ⟨hU, hcL⟩) |> fun h => by omega
          · by_contra hlt
            have : c ∈ Low := mem_filter.mpr ⟨hcL, hU, by omega⟩
            rw [hc1_eq, mem_singleton] at this; exact hc1 this
        intro v hvA
        by_cases hvS : v ∈ ctx.S c1
        · exact mem_union_left _ hvS
        · by_cases hvA1 : v ∈ ctx.A c1
          · exact mem_union_right _ hvA1
          · exfalso
            have hav := ctx.avail_light_ge2 (ctx.hAsub c hvA) (mem_filter.mp hc1_L).2 hvS
            have hm := ctx.move1 hvA hvS hvA1 (by omega); omega
    have hUeq : U = UL := by
      ext c; simp only [UL, mem_inter]; constructor
      · intro hcU; refine ⟨hcU, ?_⟩
        rcases ctx.hw_split c with h4 | h6
        · exact mem_filter.mpr ⟨mem_univ c, h4⟩
        · exfalso; have : 0 < UH.card := card_pos.mpr ⟨c, mem_inter.mpr ⟨hcU, mem_filter.mpr ⟨mem_univ c, h6⟩⟩⟩; omega
      · exact fun h => h.1
    have hsumL_ge : 32 + UL.card + ctx.W c1 ≤ ∑ c ∈ ctx.Light, ctx.W c := by
      have h1 : 9 * UL.card ≤ ∑ c ∈ UL, ctx.W c := by nlinarith
      have h2 : 8 * Mid.card ≤ ∑ c ∈ Mid, ctx.W c := by nlinarith
      rw [hc1_eq, sum_singleton] at hsumL_split; omega
    have hsum_wL : ∑ c ∈ ctx.Light, ctx.w c ≤ 20 := by
      calc ∑ c ∈ ctx.Light, ctx.w c ≤ ∑ _c ∈ ctx.Light, 4 := sum_le_sum fun c hc => (mem_filter.mp hc).2
        _ = 20 := by simp [hL5]
    have hsumA_L : 12 + UL.card + ctx.W c1 ≤ ∑ c ∈ ctx.Light, (ctx.A c).card := by
      have h1 : ∑ c ∈ ctx.Light, ctx.W c = ∑ c ∈ ctx.Light, ctx.w c + ∑ c ∈ ctx.Light, (ctx.A c).card := sum_add_distrib
      omega
    have hTP_need : ∑ c ∈ ctx.Light, (ctx.A c).card ≤ ∑ v ∈ T ∩ ctx.P, ctx.need v := by
      calc ∑ c ∈ ctx.Light, (ctx.A c).card
          = ∑ c ∈ ctx.Light, ∑ v ∈ T ∩ ctx.P, (if v ∈ ctx.A c then 1 else 0) :=
            sum_congr rfl fun c hc => by
              rw [sum_boole, Nat.cast_id]; congr 1; ext v; simp only [mem_filter, mem_inter]
              exact ⟨fun hv => ⟨⟨hLight_subT c hc hv, ctx.hAsub c hv⟩, hv⟩, fun h => h.2⟩
        _ = ∑ v ∈ T ∩ ctx.P, ∑ c ∈ ctx.Light, (if v ∈ ctx.A c then 1 else 0) := sum_comm
        _ ≤ ∑ v ∈ T ∩ ctx.P, ctx.need v := sum_le_sum fun v hv => by
              rw [sum_boole, Nat.cast_id, ← ctx.hAdeg v (mem_inter.mp hv).2]
              exact card_le_card fun c hc => mem_filter.mpr ⟨mem_univ c, (mem_filter.mp hc).2⟩
    have hA0_subTP : ctx.A c0 ⊆ T ∩ ctx.P := subset_inter (hLight_subT c0 hc0L) (ctx.hAsub c0)
    by_cases hUL1 : UL.card = 1
    · have hU1 : U.card = 1 := by rw [hUeq]; exact hUL1
      have hge_m2 : ∀ v ∈ ctx.A c0, (ctx.A c0).card - 2 ≤ ctx.score U c0 v := fun v hvA => by
        have hsc := ctx.score_ge_of_Ucard hc0U hvA
        have hHb := ctx.Hbonus_ge_dL3_sub_heavy (ctx.hAval c0 v hvA).1
        have hHer : (ctx.Heavy.erase c0).card ≤ 2 := (card_le_card (erase_subset c0 ctx.Heavy)).trans (by omega)
        have h12 := ctx.deg12 v; have hq := ctx.P_q_le3 (ctx.hAsub c0 hvA)
        dsimp only [W] at hW0_9; omega
      have hA0_need15 : 15 ≤ ∑ v ∈ ctx.A c0, ctx.need v := by
        by_cases hW6 : ctx.W c1 = 6
        · -- sumW >= 44 + 1 + 6 = 51 => A cH = ∅ for both Heavy colors!
          have hsumH12 : ∑ c ∈ ctx.Heavy, ctx.W c = 12 := by omega
          have hAH_empty : ∀ c ∈ ctx.Heavy, ctx.A c = ∅ := fun c hc => by
            by_contra hne; obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.mpr hne
            have hW7 : 7 ≤ ctx.W c := by have := (mem_filter.mp hc).2; have : 1 ≤ (ctx.A c).card := card_pos.mpr ⟨x, hx⟩; dsimp only [W]; omega
            have hsp := (add_sum_erase ctx.Heavy ctx.W hc).symm
            have hrest : 6 * (ctx.Heavy.erase c).card ≤ ∑ c' ∈ ctx.Heavy.erase c, ctx.W c' := by
              calc 6 * (ctx.Heavy.erase c).card = ∑ _c' ∈ ctx.Heavy.erase c, 6 := by simp [mul_comm]
                _ ≤ ∑ c' ∈ ctx.Heavy.erase c, ctx.W c' := sum_le_sum fun c' hc' => by
                    have := (mem_filter.mp (mem_of_mem_erase hc')).2; dsimp only [W]; omega
            rw [card_erase_of_mem hc, hH2] at hrest; omega
          have hnd_out : ∀ v ∈ (T ∩ ctx.P) \ ctx.A c0, ctx.need v ≤ 4 := fun v hv => by
            have hvP := (mem_inter.mp (mem_sdiff.mp hv).1).2
            have hvNotA0 := (mem_sdiff.mp hv).2
            rw [← ctx.hAdeg v hvP]
            have hsub : (univ.filter fun c : Fin 7 => v ∈ ctx.A c) ⊆ ctx.Light.erase c0 := fun c hc => by
              have hvAc := (mem_filter.mp hc).2
              refine mem_erase.mpr ⟨fun h => hvNotA0 (h ▸ hvAc), ?_⟩
              rcases ctx.hw_split c with h4 | h6
              · exact mem_filter.mpr ⟨mem_univ c, h4⟩
              · exfalso; rw [hAH_empty c (mem_filter.mpr ⟨mem_univ c, h6⟩)] at hvAc; exact notMem_empty v hvAc
            have hc1 := card_le_card hsub; rw [card_erase_of_mem hc0L, hL5] at hc1; exact hc1
          have hsp : ∑ v ∈ T ∩ ctx.P, ctx.need v = ∑ v ∈ (T ∩ ctx.P) \ ctx.A c0, ctx.need v + ∑ v ∈ ctx.A c0, ctx.need v :=
            (sum_sdiff hA0_subTP).symm
          have hdiff_le1 : ((T ∩ ctx.P) \ ctx.A c0).card ≤ 1 := by
            rw [card_sdiff_of_subset hA0_subTP]
            have : (T ∩ ctx.P).card ≤ T.card := card_le_card inter_subset_left
            omega
          have hdiff_sum : ∑ v ∈ (T ∩ ctx.P) \ ctx.A c0, ctx.need v ≤ 4 := by
            calc ∑ v ∈ (T ∩ ctx.P) \ ctx.A c0, ctx.need v
                ≤ ∑ _v ∈ (T ∩ ctx.P) \ ctx.A c0, 4 := sum_le_sum hnd_out
              _ = 4 * ((T ∩ ctx.P) \ ctx.A c0).card := by simp [mul_comm]
              _ ≤ 4 := by omega
          omega
        · have hW5 : ctx.W c1 = 5 := by omega
          have hEq : ctx.A c0 = T ∩ ctx.P := eq_of_subset_of_card_le hA0_subTP (by
            have : (T ∩ ctx.P).card ≤ T.card := card_le_card inter_subset_left; omega)
          rw [hEq]; omega
      refine hno c0 hc0U (Or.inl fun b => ?_)
      by_cases hbr : (ctx.A c0).card ≤ b
      · exact (card_le_card (filter_subset _ _)).trans hbr
      · by_cases hb1 : b = (ctx.A c0).card - 1
        · by_contra hgt
          have hall_le8 : ∀ v ∈ ctx.A c0, ctx.d2 v ≤ 8 := fun v hvA => by
            have hvF : v ∈ (ctx.A c0).filter fun x => ctx.score U c0 x ≤ b := by
              have hEq : (ctx.A c0).filter (fun x => ctx.score U c0 x ≤ b) = ctx.A c0 :=
                eq_of_subset_of_card_le (filter_subset _ _) (by omega)
              rw [hEq]; exact hvA
            have hle := (mem_filter.mp hvF).2
            have hsc := ctx.score_ge_of_Ucard hc0U hvA
            dsimp only [W] at hW0_9; omega
          let A0 := (ctx.A c0).filter fun v => ctx.d4 v = 0
          let A1 := (ctx.A c0).filter fun v => ctx.d4 v = 1
          have huA : A0 ∪ A1 = ctx.A c0 := by
            ext v; simp only [A0, A1, mem_union, mem_filter]; constructor
            · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
            · intro hv; have := ctx.P_q_le3 (ctx.hAsub c0 hv)
              by_cases h0 : ctx.d4 v = 0; exact Or.inl ⟨hv, h0⟩; exact Or.inr ⟨hv, by omega⟩
          have hdA : Disjoint A0 A1 := disjoint_left.mpr fun v h0 h1 => by
            have := (mem_filter.mp h0).2; have := (mem_filter.mp h1).2; omega
          have hA0_le3 : A0.card ≤ 3 := by
            have hsub : A0 ⊆ ctx.P.filter fun v => ctx.d4 v = 0 := fun v hv =>
              mem_filter.mpr ⟨ctx.hAsub c0 (mem_filter.mp hv).1, (mem_filter.mp hv).2⟩
            have := card_le_card hsub; have := ctx.W0W1_le9; omega
          have hA_card : A0.card + A1.card = (ctx.A c0).card := by rw [← card_union_of_disjoint hdA, huA]
          have hsum_le : ∑ v ∈ ctx.A c0, ctx.need v ≤ 3 * A0.card + 2 * A1.card := by
            conv_lhs => rw [← huA]
            rw [sum_union hdA]
            have s0 : ∑ v ∈ A0, ctx.need v ≤ 3 * A0.card := by
              calc ∑ v ∈ A0, ctx.need v ≤ ∑ _v ∈ A0, 3 := sum_le_sum fun v hv => by
                    have hnd := ctx.hneed_def v; rw [if_pos (ctx.hAsub c0 (mem_filter.mp hv).1)] at hnd
                    change ctx.need v = if v ∈ ctx.F then ctx.d2 v - 6 else ctx.d2 v - 5 at hnd
                    have := hall_le8 v (mem_filter.mp hv).1; split_ifs at hnd <;> omega
                _ = 3 * A0.card := by simp [mul_comm]
            have s1 : ∑ v ∈ A1, ctx.need v ≤ 2 * A1.card := by
              calc ∑ v ∈ A1, ctx.need v ≤ ∑ _v ∈ A1, 2 := sum_le_sum fun v hv => by
                    have hnd := ctx.hneed_def v; rw [if_pos (ctx.hAsub c0 (mem_filter.mp hv).1)] at hnd
                    change ctx.need v = if v ∈ ctx.F then ctx.d2 v - 6 else ctx.d2 v - 5 at hnd
                    have := hall_le8 v (mem_filter.mp hv).1; have h12 := ctx.deg12 v; have hd1 := (mem_filter.mp hv).2
                    split_ifs at hnd <;> omega
                _ = 2 * A1.card := by simp [mul_comm]
            omega
          have hA0_le6 : (ctx.A c0).card ≤ 6 := by have := ctx.hw_ge3 c0; dsimp only [W] at hW0_9; omega
          by_cases hA5 : (ctx.A c0).card = 5
          · omega
          · have hA6 : (ctx.A c0).card = 6 := by omega
            have hEq : ctx.A c0 = T ∩ ctx.P := eq_of_subset_of_card_le hA0_subTP (by
              have : (T ∩ ctx.P).card ≤ T.card := card_le_card inter_subset_left; omega)
            rw [hEq] at hsum_le; omega
        · by_cases hb2 : b = (ctx.A c0).card - 2
          · by_contra hgt
            let Bad := (ctx.A c0).filter fun v => ctx.score U c0 v ≤ b
            have hBad_ge : (ctx.A c0).card - 1 ≤ Bad.card := by change ¬ (Bad.card ≤ b) at hgt; omega
            have hBad_nd : ∀ v ∈ Bad, ctx.need v ≤ 2 := fun v hv => by
              have hvA := (mem_filter.mp hv).1; have hle := (mem_filter.mp hv).2
              have hsc := ctx.score_ge_of_Ucard hc0U hvA
              have hnd := ctx.hneed_def v; rw [if_pos (ctx.hAsub c0 hvA)] at hnd
              change ctx.need v = if v ∈ ctx.F then ctx.d2 v - 6 else ctx.d2 v - 5 at hnd
              dsimp only [W] at hW0_9; split_ifs at hnd <;> omega
            have hsp : ∑ v ∈ ctx.A c0, ctx.need v = ∑ v ∈ Bad, ctx.need v + ∑ v ∈ ctx.A c0 \ Bad, ctx.need v :=
              (sum_sdiff (filter_subset _ _)).symm.trans (add_comm _ _)
            have h1 : ∑ v ∈ Bad, ctx.need v ≤ 2 * Bad.card := by
              calc ∑ v ∈ Bad, ctx.need v ≤ ∑ _v ∈ Bad, 2 := sum_le_sum hBad_nd
                _ = 2 * Bad.card := by simp [mul_comm]
            have h2 : ∑ v ∈ ctx.A c0 \ Bad, ctx.need v ≤ 7 * (ctx.A c0 \ Bad).card := by
              calc ∑ v ∈ ctx.A c0 \ Bad, ctx.need v ≤ ∑ _v ∈ ctx.A c0 \ Bad, 7 := sum_le_sum fun v hv => by
                    have hnd := ctx.hneed_def v; rw [if_pos (ctx.hAsub c0 (mem_sdiff.mp hv).1)] at hnd
                    change ctx.need v = if v ∈ ctx.F then ctx.d2 v - 6 else ctx.d2 v - 5 at hnd
                    have h12 := ctx.deg12 v; split_ifs at hnd <;> omega
                _ = 7 * (ctx.A c0 \ Bad).card := by simp [mul_comm]
            have hcs : Bad.card + (ctx.A c0 \ Bad).card = (ctx.A c0).card := by
              have hsubB : Bad ⊆ ctx.A c0 := filter_subset _ _
              rw [card_sdiff_of_subset hsubB]; have := card_le_card hsubB; omega
            have hnd_le5 : ∀ v ∈ ctx.A c0, ctx.need v ≤ 6 := fun v hvA => by
              by_contra hgt7
              have hnd7 : ctx.need v = 7 := by
                have hnd := ctx.hneed_def v; rw [if_pos (ctx.hAsub c0 hvA)] at hnd
                change ctx.need v = if v ∈ ctx.F then ctx.d2 v - 6 else ctx.d2 v - 5 at hnd
                have h12 := ctx.deg12 v; split_ifs at hnd <;> omega
              have hallA : ∀ c : Fin 7, v ∈ ctx.A c := fun c => by
                have hEq : (univ.filter fun x : Fin 7 => v ∈ ctx.A x) = univ :=
                  eq_of_subset_of_card_le (subset_univ _) (by rw [ctx.hAdeg v (ctx.hAsub c0 hvA), hnd7, card_univ, Fintype.card_fin])
                have : c ∈ univ.filter fun x : Fin 7 => v ∈ ctx.A x := hEq.symm ▸ mem_univ c
                exact (mem_filter.mp this).2
              have hH14 : 14 ≤ ∑ c ∈ ctx.Heavy, ctx.W c := by
                calc 14 = ∑ _c ∈ ctx.Heavy, 7 := by simp [hH2]
                  _ ≤ ∑ c ∈ ctx.Heavy, ctx.W c := sum_le_sum fun c hc => by
                      have := (mem_filter.mp hc).2; have : 1 ≤ (ctx.A c).card := card_pos.mpr ⟨v, hallA c⟩; dsimp only [W]; omega
              omega
            have h2' : ∑ v ∈ ctx.A c0 \ Bad, ctx.need v ≤ 6 * (ctx.A c0 \ Bad).card := by
              calc ∑ v ∈ ctx.A c0 \ Bad, ctx.need v ≤ ∑ _v ∈ ctx.A c0 \ Bad, 6 := sum_le_sum fun v hv => hnd_le5 v (mem_sdiff.mp hv).1
                _ = 6 * (ctx.A c0 \ Bad).card := by simp [mul_comm]
            have hA0_le6 : (ctx.A c0).card ≤ 6 := by have := ctx.hw_ge3 c0; dsimp only [W] at hW0_9; omega
            by_cases hA5 : (ctx.A c0).card = 5
            · omega
            · have hA6 : (ctx.A c0).card = 6 := by omega
              have hEq : ctx.A c0 = T ∩ ctx.P := eq_of_subset_of_card_le hA0_subTP (by
                have : (T ∩ ctx.P).card ≤ T.card := card_le_card inter_subset_left; omega)
              have hWc1_6 : ctx.W c1 = 6 := by
                have h1 := card_le_card hA0_subTP
                have h2 : (T ∩ ctx.P).card ≤ T.card := card_le_card inter_subset_left; omega
              rw [← hEq] at hTP_need; omega
          · have h0 : ((ctx.A c0).filter fun v => ctx.score U c0 v ≤ b).card = 0 := by
              rw [card_eq_zero, eq_empty_iff_forall_notMem]
              intro v hv; have := hge_m2 v (mem_filter.mp hv).1; have := (mem_filter.mp hv).2; omega
            omega
    · -- UL.card = 2, W c1 = 5, sumW = 51, w cH1 = w cH2 = 6, A cH1 = A cH2 = ∅, all Light have w = 4!
      have hUL2 : UL.card = 2 := by omega
      have hU2 : U.card = 2 := by rw [hUeq]; exact hUL2
      have hWc1_5 : ctx.W c1 = 5 := by
        have h1 : 9 * UL.card ≤ ∑ c ∈ UL, ctx.W c := by nlinarith
        have h2 : 8 * Mid.card ≤ ∑ c ∈ Mid, ctx.W c := by nlinarith
        rw [hc1_eq, sum_singleton] at hsumL_split; omega
      have hsumH12 : ∑ c ∈ ctx.Heavy, ctx.W c = 12 := by omega
      have hwH6 : ∀ c ∈ ctx.Heavy, ctx.w c = 6 ∧ ctx.A c = ∅ := fun c hc => by
        have hsp := (add_sum_erase ctx.Heavy ctx.W hc).symm
        have hrest : 6 * (ctx.Heavy.erase c).card ≤ ∑ c' ∈ ctx.Heavy.erase c, ctx.W c' := by
          calc 6 * (ctx.Heavy.erase c).card = ∑ _c' ∈ ctx.Heavy.erase c, 6 := by simp [mul_comm]
            _ ≤ ∑ c' ∈ ctx.Heavy.erase c, ctx.W c' := sum_le_sum fun c' hc' => by
                have := (mem_filter.mp (mem_of_mem_erase hc')).2; dsimp only [W]; omega
        rw [card_erase_of_mem hc, hH2] at hrest
        have hWc6 : ctx.W c = 6 := by
          have hge6 : 6 ≤ ctx.W c := by have := (mem_filter.mp hc).2; dsimp only [W]; omega
          omega
        have hw6 : ctx.w c = 6 := by have := (mem_filter.mp hc).2; dsimp only [W] at hWc6; omega
        have hA0 : (ctx.A c).card = 0 := by dsimp only [W] at hWc6; omega
        exact ⟨hw6, card_eq_zero.mp hA0⟩
      have hwL4 : ∀ c ∈ ctx.Light, ctx.w c = 4 := fun c hc => by
        have hsum_w : ∑ x : Fin 7, ctx.w x = 32 := by
          have h1 : ∑ x : Fin 7, ctx.w x = 4 * ∑ x : Fin 7, ctx.a x + 3 * ∑ x : Fin 7, ctx.b x := by
            calc ∑ x : Fin 7, ctx.w x = ∑ x : Fin 7, (4 * ctx.a x + 3 * ctx.b x) := sum_congr rfl fun x _ => ctx.hw_ab x
              _ = 4 * ∑ x : Fin 7, ctx.a x + 3 * ∑ x : Fin 7, ctx.b x := by rw [sum_add_distrib, ← mul_sum, ← mul_sum]
          have hn3_4 : ctx.n3 = 4 := by have := ctx.heavy_le; have : ctx.n3 ≤ 4 := ctx.hn3_hi; omega
          rw [ctx.hsum_a, ctx.hsum_b] at h1; change ∑ x : Fin 7, ctx.w x = 4 * 5 + 3 * ctx.n3 at h1; omega
        have hsp : ∑ x : Fin 7, ctx.w x = ∑ x ∈ ctx.Light, ctx.w x + ∑ x ∈ ctx.Heavy, ctx.w x := by
          conv_lhs => rw [← huLH]; rw [sum_union hdLH]
        have hwH12 : ∑ x ∈ ctx.Heavy, ctx.w x = 12 := by
          calc ∑ x ∈ ctx.Heavy, ctx.w x = ∑ _x ∈ ctx.Heavy, 6 := sum_congr rfl fun x hx => (hwH6 x hx).1
            _ = 12 := by simp [hH2]
        by_contra hne
        have hw3 : ctx.w c ≤ 3 := by have := (mem_filter.mp hc).2; omega
        have hspL := (add_sum_erase ctx.Light ctx.w hc).symm
        have hrest : ∑ x ∈ ctx.Light.erase c, ctx.w x ≤ 4 * (ctx.Light.erase c).card := by
          calc ∑ x ∈ ctx.Light.erase c, ctx.w x ≤ ∑ _x ∈ ctx.Light.erase c, 4 := sum_le_sum fun x hx => (mem_filter.mp (mem_of_mem_erase hx)).2
            _ = 4 * (ctx.Light.erase c).card := by simp [mul_comm]
        rw [card_erase_of_mem hc, hL5] at hrest; omega
      have hA0_5 : (ctx.A c0).card = 5 := by have := hwL4 c0 hc0L; dsimp only [W] at hW0_9; omega
      have hEqA0 : ctx.A c0 = T := eq_of_subset_of_card_le (hLight_subT c0 hc0L) (by omega)
      have hSc1_subA0 : ctx.S c1 ⊆ ctx.A c0 := hEqA0.symm ▸ subset_union_left
      have hSc1_card : (ctx.S c1).card = 4 := by rw [← ctx.hw_def c1]; exact hwL4 c1 hc1_L
      have hA0_need19 : 19 ≤ ∑ v ∈ ctx.A c0, ctx.need v := by
        have hEqTP : T ∩ ctx.P = ctx.A c0 := eq_of_subset_of_card_le (by rw [← hEqA0]; exact inter_subset_left) (by
          exact card_le_card hA0_subTP)
        rw [hEqTP] at hTP_need; omega
      have hnd_le5 : ∀ v ∈ ctx.A c0, ctx.need v ≤ 5 := fun v hvA => by
        rw [← ctx.hAdeg v (ctx.hAsub c0 hvA)]
        have hsub : (univ.filter fun c : Fin 7 => v ∈ ctx.A c) ⊆ ctx.Light := fun c hc => by
          rcases ctx.hw_split c with h4 | h6
          · exact mem_filter.mpr ⟨mem_univ c, h4⟩
          · exfalso; have hA := (mem_filter.mp hc).2; rw [(hwH6 c (mem_filter.mpr ⟨mem_univ c, h6⟩)).2] at hA; exact notMem_empty v hA
        exact (card_le_card hsub).trans (by omega)
      have hsc_ge3 : ∀ v ∈ ctx.A c0, 3 ≤ ctx.score U c0 v := fun v hvA => by
        have hms := ctx.master_score hc0U hvA; have hd := hdb v hvA; have := hwL4 c0 hc0L; omega
      have hc1_ne0 : c1 ≠ c0 := fun h => (mem_filter.mp hc1_Low).2.1 (h ▸ hc0U)
      have hSc1_H : ∀ v ∈ ctx.S c1, 1 ≤ ctx.Hbonus v c0 := fun v hvS => by
        have h1 : 1 ≤ (univ.filter fun c' : Fin 7 => c' ≠ c0 ∧ v ∈ ctx.S c' ∧
            (ctx.w c' ≤ 4 ∨ ∃ A : ↑ctx.L3, ctx.c3 A = c' ∧ v ∈ A.1 ∧ ctx.w c0 + A.1.card < ctx.w c')).card :=
          card_pos.mpr ⟨c1, mem_filter.mpr ⟨mem_univ c1, hc1_ne0, hvS, Or.inl (mem_filter.mp hc1_L).2⟩⟩
        exact h1.trans (ctx.Hbonus_ge_light_and_heavy v c0)
      have hSc1_d4 : ∀ v ∈ ctx.S c1, ctx.d4 v = 1 := fun v hvS => by
        have hsing := ctx.hlight_sing c1 (mem_filter.mp hc1_L).2
        obtain ⟨B, hBeq⟩ := card_eq_one.mp hsing
        have hSeq : ctx.S c1 = B.1 := by rw [ctx.hS_def c1, hBeq, singleton_biUnion]
        have hB4 : B.1.card = 4 := by rw [← hSeq, ← ctx.hw_def c1]; exact hwL4 c1 hc1_L
        have hge1 : 1 ≤ ctx.d4 v := card_pos.mpr ⟨B.1, mem_filter.mpr ⟨(mem_filter.mp B.2).1, hB4, hSeq ▸ hvS⟩⟩
        have hq := ctx.P_q_le3 (ctx.hAsub c0 (hSc1_subA0 hvS)); omega
      refine hno c0 hc0U (Or.inl fun b => ?_)
      by_cases hb5 : 5 ≤ b
      · exact (card_le_card (filter_subset _ _)).trans (by omega)
      · by_cases hb4 : b = 4
        · by_contra hgt
          have hSc1_nd2 : ∀ v ∈ ctx.S c1, ctx.need v ≤ 2 := fun v hvS => by
            have hvA := hSc1_subA0 hvS
            have hEq : (ctx.A c0).filter (fun x => ctx.score U c0 x ≤ b) = ctx.A c0 :=
              eq_of_subset_of_card_le (filter_subset _ _) (by omega)
            have hvF : v ∈ (ctx.A c0).filter fun x => ctx.score U c0 x ≤ b := hEq.symm ▸ hvA
            have hle := (mem_filter.mp hvF).2
            have hsc := ctx.score_ge_of_Ucard hc0U hvA
            have hHb := hSc1_H v hvS
            have hd4 := hSc1_d4 v hvS
            have h12 := ctx.deg12 v
            have hw4 := hwL4 c0 hc0L
            have hnd := ctx.hneed_def v; rw [if_pos (ctx.hAsub c0 hvA)] at hnd
            change ctx.need v = if v ∈ ctx.F then ctx.d2 v - 6 else ctx.d2 v - 5 at hnd
            split_ifs at hnd <;> omega
          have hsp : ∑ v ∈ ctx.A c0, ctx.need v = ∑ v ∈ ctx.A c0 \ ctx.S c1, ctx.need v + ∑ v ∈ ctx.S c1, ctx.need v :=
            (sum_sdiff hSc1_subA0).symm
          have h1 : ∑ v ∈ ctx.S c1, ctx.need v ≤ 8 := by
            calc ∑ v ∈ ctx.S c1, ctx.need v ≤ ∑ _v ∈ ctx.S c1, 2 := sum_le_sum hSc1_nd2
              _ = 8 := by simp [hSc1_card]
          have hdiff1 : (ctx.A c0 \ ctx.S c1).card = 1 := by rw [card_sdiff_of_subset hSc1_subA0, hA0_5, hSc1_card]
          have h2 : ∑ v ∈ ctx.A c0 \ ctx.S c1, ctx.need v ≤ 5 := by
            calc ∑ v ∈ ctx.A c0 \ ctx.S c1, ctx.need v ≤ ∑ _v ∈ ctx.A c0 \ ctx.S c1, 5 := sum_le_sum fun v hv => hnd_le5 v (mem_sdiff.mp hv).1
              _ = 5 := by simp [hdiff1]
          omega
        · by_cases hb3 : b = 3
          · subst hb3; by_contra hgt
            let Bad := (ctx.A c0).filter fun v => ctx.score U c0 v ≤ 3
            have hBad4 : 4 ≤ Bad.card := by change ¬ (Bad.card ≤ 3) at hgt; omega
            let BS := Bad ∩ ctx.S c1
            have hBS3 : 3 ≤ BS.card := by
              have hu : Bad ∪ ctx.S c1 ⊆ ctx.A c0 := union_subset (filter_subset _ _) hSc1_subA0
              have hc := card_le_card hu
              have hiu : (Bad ∪ ctx.S c1).card + BS.card = Bad.card + (ctx.S c1).card := card_union_add_card_inter Bad (ctx.S c1)
              omega
            have hBS_nd2 : ∀ v ∈ BS, ctx.need v ≤ 2 := fun v hv => by
              have hvBad := (mem_inter.mp hv).1
              have hvS := (mem_inter.mp hv).2
              have hvA := (mem_filter.mp hvBad).1
              have hle := (mem_filter.mp hvBad).2
              have hms := ctx.master_score hc0U hvA
              have hHb := hSc1_H v hvS
              have hw4 := hwL4 c0 hc0L
              have hs0 : ctx.saved U v = 0 := by omega
              have hps := ctx.pastA_add_saved hc0U hvA
              have hp_le : ctx.pastA U c0 v ≤ (U.erase c0).card :=
                card_le_card fun c' hc' => mem_erase.mpr ⟨(mem_filter.mp hc').2.1, (mem_filter.mp hc').1⟩
              rw [card_erase_of_mem hc0U, hU2] at hp_le; omega
            have hBSsub : BS ⊆ ctx.A c0 := inter_subset_right.trans hSc1_subA0
            have hsp : ∑ v ∈ ctx.A c0, ctx.need v = ∑ v ∈ ctx.A c0 \ BS, ctx.need v + ∑ v ∈ BS, ctx.need v :=
              (sum_sdiff hBSsub).symm
            have h1 : ∑ v ∈ BS, ctx.need v ≤ 2 * BS.card := by
              calc ∑ v ∈ BS, ctx.need v ≤ ∑ _v ∈ BS, 2 := sum_le_sum hBS_nd2
                _ = 2 * BS.card := by simp [mul_comm]
            have h2 : ∑ v ∈ ctx.A c0 \ BS, ctx.need v ≤ 5 * (ctx.A c0 \ BS).card := by
              calc ∑ v ∈ ctx.A c0 \ BS, ctx.need v ≤ ∑ _v ∈ ctx.A c0 \ BS, 5 := sum_le_sum fun v hv => hnd_le5 v (mem_sdiff.mp hv).1
                _ = 5 * (ctx.A c0 \ BS).card := by simp [mul_comm]
            have hcs : BS.card + (ctx.A c0 \ BS).card = 5 := by
              rw [card_sdiff_of_subset hBSsub, hA0_5]; have := card_le_card hBSsub; omega
            omega
          · have h0 : ((ctx.A c0).filter fun v => ctx.score U c0 v ≤ b).card = 0 := by
              rw [card_eq_zero, eq_empty_iff_forall_notMem]
              intro v hv; have := hsc_ge3 v (mem_filter.mp hv).1; have := (mem_filter.mp hv).2; omega
            omega

lemma exists_F_notMem_S_of_w4 (ctx : CtxH1) (hP4 : 4 ≤ ctx.P.card) {c0 : Fin 7} (hw4 : ctx.w c0 = 4)
    (hAne : (ctx.A c0).Nonempty) (hdisj : Disjoint (ctx.A c0) ctx.F) :
    ∃ f0 ∈ ctx.F, f0 ∉ ctx.S c0 := by
  by_contra hall; push Not at hall
  have hF_subS : ctx.F ⊆ ctx.S c0 ∩ ctx.P := fun f hf => mem_inter.mpr ⟨hall f hf, ctx.hFsub hf⟩
  have hsing := ctx.hlight_sing c0 (by omega)
  obtain ⟨B, hBeq⟩ := card_eq_one.mp hsing
  have hSeq : ctx.S c0 = B.1 := by rw [ctx.hS_def c0, hBeq, singleton_biUnion]
  have hB4 : B.1.card = 4 := by rw [← hSeq, ← ctx.hw_def c0]; exact hw4
  have hBL4 : B.1 ∈ ctx.L.filter fun b => b.card = 4 := mem_filter.mpr ⟨(mem_filter.mp B.2).1, hB4⟩
  have hP_gtF : ctx.F.card < ctx.P.card := by
    obtain ⟨v, hvA⟩ := hAne
    have hsub : insert v ctx.F ⊆ ctx.P := insert_subset (ctx.hAsub c0 hvA) ctx.hFsub
    have hvnF : v ∉ ctx.F := disjoint_left.mp hdisj hvA
    have hc := card_le_card hsub; rw [card_insert_of_notMem hvnF] at hc; omega
  have hF2 : 2 ≤ ctx.F.card := ctx.hF_ge2 hP4
  have hBP_geF : ctx.F.card ≤ (B.1 ∩ ctx.P).card := hSeq ▸ card_le_card hF_subS
  rcases ctx.hF_blk B.1 hBL4 (by omega) with heq | hge <;> omega

set_option maxHeartbeats 1200000 in
lemma peel_WL_eq8_K1 (ctx : CtxH1) {U : Finset (Fin 7)} (hP4 : 4 ≤ ctx.P.card)
    (hHpos : 1 ≤ ctx.Heavy.card) (hno : ∀ c ∈ U, ¬ ctx.CanLast U c)
    (hall8 : ∀ c ∈ U, 8 ≤ ctx.W c) {c0 : Fin 7} (hc0U : c0 ∈ U) (hc0L : c0 ∈ ctx.Light)
    (hW0_8 : ctx.W c0 = 8)
    (hKpos : 1 ≤ (ctx.Light.filter fun c => c ∉ U ∧ ctx.W c ≤ 6).card) : False := by
  let Kset := ctx.Light.filter fun c => c ∉ U ∧ ctx.W c ≤ 6
  have hw0_le4 : ctx.w c0 ≤ 4 := (mem_filter.mp hc0L).2
  have hdb : ∀ v ∈ ctx.A c0, Kset.card ≤ ctx.Hbonus v c0 + ctx.saved U v := fun v hvA => by
    have hsub : Kset ⊆ univ.filter fun c' : Fin 7 => c' ∉ U ∧ ctx.w c' ≤ 4 ∧
        (ctx.W c' + 2 ≤ ctx.W c0 ∨ (6 ≤ ctx.w c0 ∧ ctx.W c' + 1 ≤ ctx.W c0)) := fun c hc =>
      mem_filter.mpr ⟨mem_univ c, (mem_filter.mp hc).2.1, (mem_filter.mp (mem_filter.mp hc).1).2,
        Or.inl (by have := (mem_filter.mp hc).2.2; omega)⟩
    exact (card_le_card hsub).trans (ctx.double_bonus_of_light_out hc0U hvA)
  have hK1 : Kset.card = 1 := by
    by_contra hne
    have hK2 : 2 ≤ Kset.card := by change 1 ≤ Kset.card at hKpos; omega
    refine hno c0 hc0U (Or.inl fun b => ?_)
    by_cases hbr : (ctx.A c0).card ≤ b
    · exact (card_le_card (filter_subset _ _)).trans hbr
    · have h0 : ((ctx.A c0).filter fun v => ctx.score U c0 v ≤ b).card = 0 := by
        rw [card_eq_zero, eq_empty_iff_forall_notMem]
        intro v hv
        have hms := ctx.master_score hc0U (mem_filter.mp hv).1
        have hd := hdb v (mem_filter.mp hv).1; have hle := (mem_filter.mp hv).2
        dsimp only [W] at hW0_8; omega
      omega
  obtain ⟨c1, hc1_eq⟩ := card_eq_one.mp hK1
  have hc1_K : c1 ∈ Kset := hc1_eq ▸ mem_singleton_self c1
  have hc1_L : c1 ∈ ctx.Light := (mem_filter.mp hc1_K).1
  have hc1_notU : c1 ∉ U := (mem_filter.mp hc1_K).2.1
  have hWc1_le6 : ctx.W c1 ≤ 6 := (mem_filter.mp hc1_K).2.2
  have hall_t : ∀ v ∈ ctx.A c0, v ∉ ctx.F ∧ ctx.Hbonus v c0 + ctx.saved U v = 1 := by
    have hge : ∀ v ∈ ctx.A c0, (ctx.A c0).card - 1 ≤ ctx.score U c0 v := fun v hvA => by
      have hms := ctx.master_score hc0U hvA; have hd := hdb v hvA; dsimp only [W] at hW0_8; omega
    have hall_eq : ∀ v ∈ ctx.A c0, ctx.score U c0 v = (ctx.A c0).card - 1 := by
      by_contra hex; push Not at hex
      obtain ⟨v0, hv0A, hv0ne⟩ := hex
      have hv0ge : (ctx.A c0).card ≤ ctx.score U c0 v0 := by have := hge v0 hv0A; omega
      refine hno c0 hc0U (Or.inl fun b => ?_)
      by_cases hbr : (ctx.A c0).card ≤ b
      · exact (card_le_card (filter_subset _ _)).trans hbr
      · by_cases hbe : b = (ctx.A c0).card - 1
        · have hsub : (ctx.A c0).filter (fun v => ctx.score U c0 v ≤ b) ⊆ (ctx.A c0).erase v0 := fun v hv => by
            refine mem_erase.mpr ⟨fun h => ?_, (mem_filter.mp hv).1⟩
            subst h; have := (mem_filter.mp hv).2; omega
          have hc := card_le_card hsub; rw [card_erase_of_mem hv0A] at hc; omega
        · have h0 : ((ctx.A c0).filter fun v => ctx.score U c0 v ≤ b).card = 0 := by
            rw [card_eq_zero, eq_empty_iff_forall_notMem]
            intro v hv; have := hge v (mem_filter.mp hv).1; have := (mem_filter.mp hv).2; omega
          omega
    intro v hvA
    have hms := ctx.master_score hc0U hvA; have hd := hdb v hvA; have heq := hall_eq v hvA
    dsimp only [W] at hW0_8
    have hnF : v ∉ ctx.F := fun hvF => by rw [if_pos hvF] at hms; omega
    rw [if_neg hnF] at hms; exact ⟨hnF, by omega⟩
  have hdisjAF : Disjoint (ctx.A c0) ctx.F := disjoint_left.mpr fun v hvA hvF => (hall_t v hvA).1 hvF
  have hA0_ge4 : 4 ≤ (ctx.A c0).card := by dsimp only [W] at hW0_8; omega
  have hF2 : 2 ≤ ctx.F.card := ctx.hF_ge2 hP4
  have hP6 : 6 ≤ ctx.P.card := by
    have hc := card_le_card (union_subset (ctx.hAsub c0) ctx.hFsub)
    rw [card_union_of_disjoint hdisjAF] at hc; omega
  have hsum51 := ctx.sumW_P5 (by omega)
  have hWnf0 : ctx.Wnf c0 = 8 := by
    have hEq : ctx.A c0 \ ctx.F = ctx.A c0 := sdiff_eq_self_of_disjoint hdisjAF
    dsimp only [Wnf]; rw [hEq]; exact hW0_8
  have hL_subU : ctx.Light.erase c1 ⊆ U := by
    intro co hco
    have hco_ne1 : co ≠ c1 := (mem_erase.mp hco).1
    have hco_L : co ∈ ctx.Light := mem_of_mem_erase hco
    by_contra hcoU
    have hWco_ge7 : 7 ≤ ctx.W co := by
      by_contra hlt
      have : co ∈ Kset := mem_filter.mpr ⟨hco_L, hcoU, by omega⟩
      rw [hc1_eq, mem_singleton] at this; exact hco_ne1 this
    have hv_out : ∀ v ∈ ctx.A c0, v ∉ ctx.S co ∧ v ∉ ctx.A co := fun v hvA0 => by
      let HitS := univ.filter fun c' : Fin 7 => c' ≠ c0 ∧ v ∈ ctx.S c' ∧
        (ctx.w c' ≤ 4 ∨ ∃ A : ↑ctx.L3, ctx.c3 A = c' ∧ v ∈ A.1 ∧ ctx.w c0 + A.1.card < ctx.w c')
      let HitA := univ.filter fun c' : Fin 7 => c' ∉ U ∧ v ∈ ctx.A c'
      have hc1_hit : c1 ∈ HitS ∪ HitA := by
        by_cases hvS : v ∈ ctx.S c1
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ c1, fun h => hc1_notU (h ▸ hc0U), hvS, Or.inl (mem_filter.mp hc1_L).2⟩)
        · by_cases hvA1 : v ∈ ctx.A c1
          · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ c1, hc1_notU, hvA1⟩)
          · exfalso
            have hav := ctx.avail_light_ge2 (ctx.hAsub c0 hvA0) (mem_filter.mp hc1_L).2 hvS
            have hm := ctx.move1 hvA0 hvS hvA1 (by omega); omega
      constructor
      · intro hvSco
        have hco_hit : co ∈ HitS ∪ HitA := mem_union_left _ (mem_filter.mpr ⟨mem_univ co, fun h => hcoU (h ▸ hc0U), hvSco, Or.inl (mem_filter.mp hco_L).2⟩)
        have hsub : ({co, c1} : Finset (Fin 7)) ⊆ HitS ∪ HitA := insert_subset hco_hit (singleton_subset_iff.mpr hc1_hit)
        have hc2 := (card_le_card hsub).trans (card_union_le HitS HitA)
        rw [card_pair hco_ne1] at hc2
        have hHb : HitS.card ≤ ctx.Hbonus v c0 := ctx.Hbonus_ge_light_and_heavy v c0
        have ht := (hall_t v hvA0).2; change 2 ≤ HitS.card + ctx.saved U v at hc2; omega
      · intro hvAco
        have hco_hit : co ∈ HitS ∪ HitA := mem_union_right _ (mem_filter.mpr ⟨mem_univ co, hcoU, hvAco⟩)
        have hsub : ({co, c1} : Finset (Fin 7)) ⊆ HitS ∪ HitA := insert_subset hco_hit (singleton_subset_iff.mpr hc1_hit)
        have hc2 := (card_le_card hsub).trans (card_union_le HitS HitA)
        rw [card_pair hco_ne1] at hc2
        have hHb : HitS.card ≤ ctx.Hbonus v c0 := ctx.Hbonus_ge_light_and_heavy v c0
        have ht := (hall_t v hvA0).2; change 2 ≤ HitS.card + ctx.saved U v at hc2; omega
    have hdisj_co : Disjoint (ctx.A c0) (ctx.A co) := disjoint_left.mpr fun v hv0 hvo => (hv_out v hv0).2 hvo
    obtain ⟨v0, hv0A⟩ := card_pos.mp (by omega : 0 < (ctx.A c0).card)
    have hvo_nS := (hv_out v0 hv0A).1
    have hvo_nA := (hv_out v0 hv0A).2
    have hvo_av : 1 ≤ ctx.avail v0 co := by have := ctx.avail_light_ge2 (ctx.hAsub c0 hv0A) (mem_filter.mp hco_L).2 hvo_nS; omega
    by_cases hWco7 : ctx.W co = 7
    · -- moveNF gives Wnf co >= 7 => A co ∩ F = ∅ => P >= 4 + 3 + 2 = 9 > 8!
      have hnf := ctx.moveNF hv0A hvo_nS hvo_nA hvo_av hw0_le4 (mem_filter.mp hco_L).2 (by omega) (hall_t v0 hv0A).1
      have hAco_disjF : Disjoint (ctx.A co) ctx.F := by
        have hEq : (ctx.A co \ ctx.F).card = (ctx.A co).card := by
          have : (ctx.A co \ ctx.F).card ≤ (ctx.A co).card := card_le_card sdiff_subset
          dsimp only [Wnf, W] at hnf hWco7 hWnf0; omega
        have hEqS : ctx.A co \ ctx.F = ctx.A co := eq_of_subset_of_card_le sdiff_subset (by omega)
        exact disjoint_left.mpr fun x hxA hxF => (mem_sdiff.mp (hEqS.symm ▸ hxA)).2 hxF
      have hAco3 : 3 ≤ (ctx.A co).card := by have := (mem_filter.mp hco_L).2; dsimp only [W] at hWco7; omega
      have h9 : 9 ≤ ctx.P.card := by
        have hd1 : Disjoint (ctx.A c0 ∪ ctx.A co) ctx.F := disjoint_union_left.mpr ⟨hdisjAF, hAco_disjF⟩
        have hc := card_le_card (union_subset (union_subset (ctx.hAsub c0) (ctx.hAsub co)) ctx.hFsub)
        rw [card_union_of_disjoint hd1, card_union_of_disjoint hdisj_co] at hc; omega
      have := ctx.hP_le8; omega
    · -- 8 <= W co => |A co| >= 4 => P = A c0 ∪ A co (size 8), w c0 = 4, w co = 4, F ⊆ A co!
      have hWco8 : 8 ≤ ctx.W co := by omega
      have hAco4 : 4 ≤ (ctx.A co).card := by have := (mem_filter.mp hco_L).2; dsimp only [W] at hWco8; omega
      have hP8 : ctx.P.card = 8 := by
        have hc := card_le_card (union_subset (ctx.hAsub c0) (ctx.hAsub co))
        rw [card_union_of_disjoint hdisj_co] at hc; have := ctx.hP_le8; omega
      have hA0_eq4 : (ctx.A c0).card = 4 := by
        have hc := card_le_card (union_subset (ctx.hAsub c0) (ctx.hAsub co))
        rw [card_union_of_disjoint hdisj_co] at hc; omega
      have hAco_eq4 : (ctx.A co).card = 4 := by
        have hc := card_le_card (union_subset (ctx.hAsub c0) (ctx.hAsub co))
        rw [card_union_of_disjoint hdisj_co] at hc; omega
      have hw0_eq4 : ctx.w c0 = 4 := by dsimp only [W] at hW0_8; omega
      have hWco_eq8 : ctx.W co = 8 := by have := (mem_filter.mp hco_L).2; dsimp only [W] at hWco8 ⊢; omega
      have huP : ctx.A c0 ∪ ctx.A co = ctx.P := eq_of_subset_of_card_le (union_subset (ctx.hAsub c0) (ctx.hAsub co)) (by
        rw [card_union_of_disjoint hdisj_co]; omega)
      have hF_sub_co : ctx.F ⊆ ctx.A co := fun f hf => by
        have hmem : f ∈ ctx.A c0 ∪ ctx.A co := huP.symm ▸ ctx.hFsub hf
        rcases mem_union.mp hmem with h0 | ho
        · exact absurd hf (hall_t f h0).1
        · exact ho
      obtain ⟨f0, hf0F, hf0_nS0⟩ := ctx.exists_F_notMem_S_of_w4 hP4 hw0_eq4 ⟨v0, hv0A⟩ hdisjAF
      have hf0_av : 1 ≤ ctx.avail f0 c0 := by have := ctx.avail_light_ge2 (ctx.hFsub hf0F) hw0_le4 hf0_nS0; omega
      have hsw := ctx.swap2NF hw0_le4 (mem_filter.mp hco_L).2 hv0A (hall_t v0 hv0A).1 hvo_nS hvo_nA hvo_av
        (hF_sub_co hf0F) hf0F hf0_nS0 (fun h => (hall_t f0 h).1 hf0F) hf0_av
      have hF_le1 : ctx.F.card ≤ 1 := by
        have hcs : (ctx.A co \ ctx.F).card + ctx.F.card = (ctx.A co).card := by
          rw [card_sdiff_of_subset hF_sub_co]; have := card_le_card hF_sub_co; omega
        dsimp only [Wnf, W] at hsw hWco_eq8 hWnf0; omega
      omega
  have hLer_s : ∀ c ∈ ctx.Light.erase c1, 8 + (if ctx.s ∈ ctx.A c then 1 else 0) ≤ ctx.W c := fun c hc => by
    have hcU : c ∈ U := hL_subU hc
    have hW8 := hall8 c hcU
    split_ifs with hsA
    · by_contra hlt; have hWc8 : ctx.W c = 8 := by omega
      have hdb_c : ∀ v ∈ ctx.A c, 1 ≤ ctx.Hbonus v c + ctx.saved U v := fun v hvA => by
        have h1 : 1 ≤ (univ.filter fun c' : Fin 7 => c' ∉ U ∧ ctx.w c' ≤ 4 ∧
            (ctx.W c' + 2 ≤ ctx.W c ∨ (6 ≤ ctx.w c ∧ ctx.W c' + 1 ≤ ctx.W c))).card :=
          card_pos.mpr ⟨c1, mem_filter.mpr ⟨mem_univ c1, hc1_notU, (mem_filter.mp hc1_L).2, Or.inl (by omega)⟩⟩
        exact h1.trans (ctx.double_bonus_of_light_out hcU hvA)
      have hge : ∀ v ∈ ctx.A c, (ctx.A c).card - 1 ≤ ctx.score U c v := fun v hvA => by
        have hms := ctx.master_score hcU hvA; have hd := hdb_c v hvA; dsimp only [W] at hWc8; omega
      have hs_ge : (ctx.A c).card ≤ ctx.score U c ctx.s := by
        have hms := ctx.master_score hcU hsA; rw [if_pos ctx.hsF] at hms; have hd := hdb_c ctx.s hsA
        dsimp only [W] at hWc8; omega
      refine hno c hcU (Or.inl fun b => ?_)
      by_cases hbr : (ctx.A c).card ≤ b
      · exact (card_le_card (filter_subset _ _)).trans hbr
      · by_cases hbe : b = (ctx.A c).card - 1
        · have hsub : (ctx.A c).filter (fun v => ctx.score U c v ≤ b) ⊆ (ctx.A c).erase ctx.s := fun v hv => by
            refine mem_erase.mpr ⟨fun h => ?_, (mem_filter.mp hv).1⟩
            subst h; have := (mem_filter.mp hv).2; omega
          have hc1 := card_le_card hsub; rw [card_erase_of_mem hsA] at hc1; omega
        · have h0 : ((ctx.A c).filter fun v => ctx.score U c v ≤ b).card = 0 := by
            rw [card_eq_zero, eq_empty_iff_forall_notMem]
            intro v hv; have := hge v (mem_filter.mp hv).1; have := (mem_filter.mp hv).2; omega
          omega
    · exact hW8
  have hA0_sub_c1 : ctx.A c0 ⊆ ctx.S c1 ∪ ctx.A c1 := fun v hvA0 => by
    by_cases hvS : v ∈ ctx.S c1
    · exact mem_union_left _ hvS
    · by_cases hvA1 : v ∈ ctx.A c1
      · exact mem_union_right _ hvA1
      · exfalso
        have hav := ctx.avail_light_ge2 (ctx.hAsub c0 hvA0) (mem_filter.mp hc1_L).2 hvS
        have hm := ctx.move1 hvA0 hvS hvA1 (by omega); omega
  have hc1_s : (if ctx.w c1 = 4 then 5 else 4) + (if ctx.s ∈ ctx.A c1 then 1 else 0) ≤ ctx.W c1 := by
    have hsNot0 : ctx.s ∉ ctx.A c0 := fun h => (hall_t ctx.s h).1 ctx.hsF
    have hbase : ∀ (extra : Finset (Fin 13)), Disjoint (ctx.A c0) extra → extra ⊆ ctx.A c1 →
        (ctx.A c0).card + extra.card ≤ ctx.W c1 := fun extra hdisj hsub => by
      have hu : ctx.A c0 ∪ extra ⊆ ctx.S c1 ∪ ctx.A c1 := union_subset hA0_sub_c1 (hsub.trans subset_union_right)
      have h1 := (card_le_card hu).trans (card_union_le (ctx.S c1) (ctx.A c1))
      rw [card_union_of_disjoint hdisj, ← ctx.hw_def c1] at h1; exact h1
    have h4s : 4 + (if ctx.s ∈ ctx.A c1 then 1 else 0) ≤ ctx.W c1 := by
      split_ifs with hsA1
      · have := hbase {ctx.s} (disjoint_singleton_right.mpr hsNot0) (singleton_subset_iff.mpr hsA1)
        rw [card_singleton] at this; omega
      · have := hbase ∅ (disjoint_empty_right _) (empty_subset _); rw [card_empty] at this; omega
    by_cases hw1_4 : ctx.w c1 = 4
    · rw [if_pos hw1_4]
      have hA1_ne : (ctx.A c1 \ {ctx.s}).Nonempty ∨ 5 ≤ (ctx.S c1 ∪ (ctx.A c1 \ {ctx.s})).card := by
        by_contra hnot; push Not at hnot
        have hSc1_le4 : (ctx.S c1).card = 4 := by rw [← ctx.hw_def c1]; exact hw1_4
        have hA0_subS : ctx.A c0 ⊆ ctx.S c1 := fun v hvA0 => by
          have hm := hA0_sub_c1 hvA0
          rcases mem_union.mp hm with hS | hA1
          · exact hS
          · exfalso
            have hem : ctx.A c1 \ {ctx.s} = ∅ := hnot.1
            have hmem : v ∈ ctx.A c1 \ {ctx.s} := mem_sdiff.mpr ⟨hA1, fun h => hsNot0 ((mem_singleton.mp h) ▸ hvA0)⟩
            rw [hem] at hmem; exact notMem_empty v hmem
        have hSc1_eq : ctx.S c1 = ctx.A c0 := (eq_of_subset_of_card_le hA0_subS (by omega)).symm
        have hsing := ctx.hlight_sing c1 (mem_filter.mp hc1_L).2
        obtain ⟨B, hBeq⟩ := card_eq_one.mp hsing
        have hSeq : ctx.S c1 = B.1 := by rw [ctx.hS_def c1, hBeq, singleton_biUnion]
        have hB4 : B.1.card = 4 := by rw [← hSeq]; exact hSc1_le4
        have hBL4 : B.1 ∈ ctx.L.filter fun b => b.card = 4 := mem_filter.mpr ⟨(mem_filter.mp B.2).1, hB4⟩
        have hBP4 : 4 ≤ (B.1 ∩ ctx.P).card := by
          have : ctx.A c0 ⊆ B.1 ∩ ctx.P := subset_inter (hSeq ▸ hSc1_eq.symm ▸ Subset.refl _) (ctx.hAsub c0)
          exact hA0_ge4.trans (card_le_card this)
        rcases ctx.hF_blk B.1 hBL4 (by omega) with heq | hF5
        · have hc := card_le_card (union_subset (ctx.hAsub c0) ctx.hFsub); rw [card_union_of_disjoint hdisjAF] at hc; omega
        · have hc := card_le_card (union_subset (ctx.hAsub c0) ctx.hFsub); rw [card_union_of_disjoint hdisjAF] at hc
          have := ctx.hP_le8; omega
      have hge5 : 5 ≤ ctx.w c1 + (ctx.A c1 \ {ctx.s}).card := by
        rcases hA1_ne with hne | h5
        · have : 1 ≤ (ctx.A c1 \ {ctx.s}).card := card_pos.mpr hne; omega
        · have hd : Disjoint (ctx.S c1) (ctx.A c1 \ {ctx.s}) :=
            disjoint_right.mpr fun v hv => (ctx.hAval c1 v (mem_sdiff.mp hv).1).1
          rw [card_union_of_disjoint hd, ← ctx.hw_def c1] at h5; exact h5
      split_ifs with hsA1
      · have hcs : (ctx.A c1 \ {ctx.s}).card + 1 = (ctx.A c1).card := by
          rw [card_sdiff_of_subset (singleton_subset_iff.mpr hsA1), card_singleton]
          have : 1 ≤ (ctx.A c1).card := card_pos.mpr ⟨ctx.s, hsA1⟩; omega
        dsimp only [W]; omega
      · have : (ctx.A c1 \ {ctx.s}).card ≤ (ctx.A c1).card := card_le_card sdiff_subset
        dsimp only [W]; omega
    · rw [if_neg hw1_4]; exact h4s
  have hH_s : ∀ c ∈ ctx.Heavy, ctx.w c + (if ctx.s ∈ ctx.A c then 1 else 0) ≤ ctx.W c := fun c _ => by
    split_ifs with hsA
    · have : 1 ≤ (ctx.A c).card := card_pos.mpr ⟨ctx.s, hsA⟩; dsimp only [W]; omega
    · dsimp only [W]; omega
  have huLH : ctx.Light ∪ ctx.Heavy = univ := by
    ext c; simp only [Light, Heavy, mem_union, mem_filter, mem_univ, true_and, iff_true]; exact ctx.hw_split c
  have hdLH : Disjoint ctx.Light ctx.Heavy := disjoint_left.mpr fun c h1 h2 => by
    have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hsum_all : ∑ c : Fin 7, ctx.W c = ctx.W c1 + ∑ c ∈ ctx.Light.erase c1, ctx.W c + ∑ c ∈ ctx.Heavy, ctx.W c := by
    conv_lhs => rw [← huLH]
    rw [sum_union hdLH, ← add_sum_erase ctx.Light ctx.W hc1_L]
  have htot_s : ∑ c : Fin 7, (if ctx.s ∈ ctx.A c then 1 else 0) = ctx.need ctx.s := by
    rw [sum_boole, Nat.cast_id]; exact ctx.hAdeg ctx.s (ctx.hFsub ctx.hsF)
  have hsp_s : ctx.need ctx.s = (if ctx.s ∈ ctx.A c1 then 1 else 0) +
      ∑ c ∈ ctx.Light.erase c1, (if ctx.s ∈ ctx.A c then 1 else 0) +
      ∑ c ∈ ctx.Heavy, (if ctx.s ∈ ctx.A c then 1 else 0) := by
    rw [← htot_s]; conv_lhs => rw [← huLH]
    rw [sum_union hdLH, ← add_sum_erase ctx.Light _ hc1_L]
  have hs1 := sum_le_sum hLer_s; rw [sum_add_distrib] at hs1; simp only [sum_const, smul_eq_mul] at hs1
  have hs2 := sum_le_sum hH_s; rw [sum_add_distrib] at hs2
  have hH_le2 : ctx.Heavy.card ≤ 2 := by have := ctx.heavy_le; have : ctx.n3 ≤ 4 := ctx.hn3_hi; omega
  have hLH7 := ctx.light_add_heavy
  have her_card : (ctx.Light.erase c1).card = ctx.Light.card - 1 := card_erase_of_mem hc1_L
  have h49_s : 49 + ctx.need ctx.s ≤ ∑ c : Fin 7, ctx.W c := by
    by_cases hH1 : ctx.Heavy.card = 1
    · have hL6 : ctx.Light.card = 6 := by omega
      rw [her_card, hL6] at hs1
      have hHw6 : 6 ≤ ∑ c ∈ ctx.Heavy, ctx.w c := by
        calc 6 = ∑ _c ∈ ctx.Heavy, 6 := by simp [hH1]
          _ ≤ ∑ c ∈ ctx.Heavy, ctx.w c := sum_le_sum fun c hc => (mem_filter.mp hc).2
      by_cases hw1_4 : ctx.w c1 = 4
      · rw [if_pos hw1_4] at hc1_s; omega
      · rw [if_neg hw1_4] at hc1_s; omega
    · have hH2 : ctx.Heavy.card = 2 := by omega
      have hL5 : ctx.Light.card = 5 := by omega
      rw [her_card, hL5] at hs1
      by_cases hw1_4 : ctx.w c1 = 4
      · rw [if_pos hw1_4] at hc1_s
        have hHw12 : 12 ≤ ∑ c ∈ ctx.Heavy, ctx.w c := by
          calc 12 = ∑ _c ∈ ctx.Heavy, 6 := by simp [hH2]
            _ ≤ ∑ c ∈ ctx.Heavy, ctx.w c := sum_le_sum fun c hc => (mem_filter.mp hc).2
        omega
      · rw [if_neg hw1_4] at hc1_s
        have hw1_3 : ctx.w c1 = 3 := by have := (mem_filter.mp hc1_L).2; have := ctx.hw_ge3 c1; omega
        have hsum_w : ∑ x : Fin 7, ctx.w x = 32 := by
          have h1 : ∑ x : Fin 7, ctx.w x = 4 * ∑ x : Fin 7, ctx.a x + 3 * ∑ x : Fin 7, ctx.b x := by
            calc ∑ x : Fin 7, ctx.w x = ∑ x : Fin 7, (4 * ctx.a x + 3 * ctx.b x) := sum_congr rfl fun x _ => ctx.hw_ab x
              _ = 4 * ∑ x : Fin 7, ctx.a x + 3 * ∑ x : Fin 7, ctx.b x := by rw [sum_add_distrib, ← mul_sum, ← mul_sum]
          have hn3_4 : ctx.n3 = 4 := by have := ctx.heavy_le; have : ctx.n3 ≤ 4 := ctx.hn3_hi; omega
          rw [ctx.hsum_a, ctx.hsum_b] at h1; change ∑ x : Fin 7, ctx.w x = 4 * 5 + 3 * ctx.n3 at h1; omega
        have hLw19 : ∑ c ∈ ctx.Light, ctx.w c ≤ 19 := by
          rw [← add_sum_erase ctx.Light ctx.w hc1_L]
          have hrest : ∑ c ∈ ctx.Light.erase c1, ctx.w c ≤ 16 := by
            calc ∑ c ∈ ctx.Light.erase c1, ctx.w c ≤ ∑ _c ∈ ctx.Light.erase c1, 4 :=
                  sum_le_sum fun c hc => (mem_filter.mp (mem_of_mem_erase hc)).2
              _ = 16 := by simp [her_card, hL5]
          omega
        have hspw : ∑ x : Fin 7, ctx.w x = ∑ c ∈ ctx.Light, ctx.w c + ∑ c ∈ ctx.Heavy, ctx.w c := by
          conv_lhs => rw [← huLH]; rw [sum_union hdLH]
        omega
  have hnds_le2 : ctx.need ctx.s ≤ 2 := by omega
  have hds_le8 : ctx.d2 ctx.s ≤ 8 := by
    have h := ctx.hneed_def ctx.s; rw [if_pos (ctx.hFsub ctx.hsF), if_pos ctx.hsF] at h
    change ctx.need ctx.s = ctx.d2 ctx.s - 6 at h; omega
  have h46 := ctx.sumW_le_46_of_d2s_le8 hP4 hds_le8; omega

lemma two_W0_add_P_le9 (ctx : CtxH1) :
    2 * (ctx.P.filter fun v => ctx.d4 v = 0).card + ctx.P.card ≤ 9 := by
  let P0 := ctx.P.filter fun v => ctx.d4 v = 0
  let P1 := ctx.P.filter fun v => ctx.d4 v = 1
  have hu : P0 ∪ P1 = ctx.P := by
    ext v; simp only [P0, P1, mem_union, mem_filter]; constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hv; have := ctx.P_q_le3 hv; by_cases h0 : ctx.d4 v = 0; exact Or.inl ⟨hv, h0⟩; exact Or.inr ⟨hv, by omega⟩
  have hd : Disjoint P0 P1 := disjoint_left.mpr fun v h0 h1 => by
    have := (mem_filter.mp h0).2; have := (mem_filter.mp h1).2; omega
  have hcard : P0.card + P1.card = ctx.P.card := by rw [← card_union_of_disjoint hd, hu]
  have h9 : 3 * P0.card + P1.card ≤ 9 := ctx.W0W1_le9
  change 2 * P0.card + ctx.P.card ≤ 9
  omega

lemma exists_d4_1_of_card3_disjF (ctx : CtxH1) {T : Finset (Fin 13)}
    (hTsub : T ⊆ ctx.P) (hT3 : 3 ≤ T.card) (hdisj : Disjoint T ctx.F) :
    ∃ v ∈ T, ctx.d4 v = 1 := by
  by_contra hall; push Not at hall
  have hT0 : ∀ v ∈ T, ctx.d4 v = 0 := fun v hv => by
    have := ctx.P_q_le3 (hTsub hv); have := hall v hv; omega
  have hTsubP0 : T ⊆ ctx.P.filter fun v => ctx.d4 v = 0 := fun v hv => mem_filter.mpr ⟨hTsub hv, hT0 v hv⟩
  have hP0_ge3 : 3 ≤ (ctx.P.filter fun v => ctx.d4 v = 0).card := hT3.trans (card_le_card hTsubP0)
  have hW0W1 := ctx.W0W1_le9
  have hsNotT : ctx.s ∉ T := fun h => disjoint_left.mp hdisj h ctx.hsF
  have hsP : ctx.s ∈ ctx.P := ctx.hFsub ctx.hsF
  have hqs := ctx.P_q_le3 hsP
  by_cases hs0 : ctx.d4 ctx.s = 0
  · have h4 : 4 ≤ (ctx.P.filter fun v => ctx.d4 v = 0).card := by
      have hsub : insert ctx.s T ⊆ ctx.P.filter fun v => ctx.d4 v = 0 :=
        insert_subset (mem_filter.mpr ⟨hsP, hs0⟩) hTsubP0
      have hc := card_le_card hsub; rw [card_insert_of_notMem hsNotT] at hc; omega
    omega
  · have hs1 : ctx.d4 ctx.s = 1 := by omega
    have h1 : 1 ≤ (ctx.P.filter fun v => ctx.d4 v = 1).card := card_pos.mpr ⟨ctx.s, mem_filter.mpr ⟨hsP, hs1⟩⟩
    omega

lemma card_B4_B3_eq_ab (ctx : CtxH1) (c : Fin 7) :
    (ctx.L3.attach.filter fun A => ctx.c3 A = c ∧ A.1.card = 4).card = ctx.a c ∧
    (ctx.L3.attach.filter fun A => ctx.c3 A = c ∧ A.1.card = 3).card = ctx.b c := by
  let Fc := ctx.L3.attach.filter fun A => ctx.c3 A = c
  let F4 := ctx.L3.attach.filter fun A => ctx.c3 A = c ∧ A.1.card = 4
  let F3 := ctx.L3.attach.filter fun A => ctx.c3 A = c ∧ A.1.card = 3
  have hu : F4 ∪ F3 = Fc := by
    ext A; simp only [F4, F3, Fc, mem_union, mem_filter, mem_attach, true_and]; constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h; have h3 := (mem_filter.mp A.2).2; have h4 := ctx.hb4 A.1 (mem_filter.mp A.2).1
      by_cases hc4 : A.1.card = 4; exact Or.inl ⟨h, hc4⟩; exact Or.inr ⟨h, by omega⟩
  have hd : Disjoint F4 F3 := disjoint_left.mpr fun A h4 h3 => by
    have := (mem_filter.mp h4).2.2; have := (mem_filter.mp h3).2.2; omega
  have hcnt : F4.card + F3.card = ctx.a c + ctx.b c := by
    rw [← card_union_of_disjoint hd, hu]; exact ctx.hcnt_ab c
  have hpw : (Fc : Set ↑ctx.L3).PairwiseDisjoint fun A => A.1 := fun A hA B hB hne => by
    by_contra hnd; rw [Finset.not_disjoint_iff] at hnd
    obtain ⟨x, hxA, hxB⟩ := hnd
    exact ctx.hc3 A B hne ⟨x, mem_inter.mpr ⟨hxA, hxB⟩⟩ ((mem_filter.mp (mem_coe.mp hA)).2.trans (mem_filter.mp (mem_coe.mp hB)).2.symm)
  have hw_eq : 4 * F4.card + 3 * F3.card = ctx.w c := by
    rw [ctx.hw_def c, ctx.hS_def c, card_biUnion hpw, ← hu, sum_union hd]
    have s4 : ∑ A ∈ F4, A.1.card = 4 * F4.card := by
      calc ∑ A ∈ F4, A.1.card = ∑ _A ∈ F4, 4 := sum_congr rfl fun A hA => (mem_filter.mp hA).2.2
        _ = 4 * F4.card := by simp [mul_comm]
    have s3 : ∑ A ∈ F3, A.1.card = 3 * F3.card := by
      calc ∑ A ∈ F3, A.1.card = ∑ _A ∈ F3, 3 := sum_congr rfl fun A hA => (mem_filter.mp hA).2.2
        _ = 3 * F3.card := by simp [mul_comm]
    omega
  have hab := ctx.hw_ab c
  change F4.card = ctx.a c ∧ F3.card = ctx.b c
  exact ⟨by omega, by omega⟩

lemma card_inter_S4_S3_le (ctx : CtxH1) {c1 c2 : Fin 7} (hne : c1 ≠ c2) :
    ((ctx.L3.attach.filter fun A => ctx.c3 A = c1 ∧ A.1.card = 4).biUnion (fun A => A.1) ∩
     (ctx.L3.attach.filter fun B => ctx.c3 B = c2 ∧ B.1.card = 3).biUnion (fun B => B.1)).card ≤
    ctx.a c1 * ctx.b c2 := by
  let F4 := ctx.L3.attach.filter fun A => ctx.c3 A = c1 ∧ A.1.card = 4
  let F3 := ctx.L3.attach.filter fun B => ctx.c3 B = c2 ∧ B.1.card = 3
  have hsub : (F4.biUnion fun A => A.1) ∩ (F3.biUnion fun B => B.1) ⊆
      (F4 ×ˢ F3).biUnion fun p => p.1.1 ∩ p.2.1 := fun x hx => by
    obtain ⟨h1, h2⟩ := mem_inter.mp hx
    obtain ⟨A, hAF, hxA⟩ := mem_biUnion.mp h1
    obtain ⟨B, hBF, hxB⟩ := mem_biUnion.mp h2
    exact mem_biUnion.mpr ⟨(A, B), mem_product.mpr ⟨hAF, hBF⟩, mem_inter.mpr ⟨hxA, hxB⟩⟩
  have h1 := (card_le_card hsub).trans card_biUnion_le
  have h2 : ∑ p ∈ F4 ×ˢ F3, (p.1.1 ∩ p.2.1).card ≤ ∑ _p ∈ F4 ×ˢ F3, 1 := sum_le_sum fun p hp => by
    obtain ⟨hA, hB⟩ := mem_product.mp hp
    have hneAB : p.1.1 ≠ p.2.1 := fun hEq => by
      have hSub : p.1 = p.2 := Subtype.ext hEq
      exact hne ((mem_filter.mp hA).2.1.symm.trans (by rw [hSub]; exact (mem_filter.mp hB).2.1))
    exact ctx.hlin p.1.1 (mem_filter.mp p.1.2).1 p.2.1 (mem_filter.mp p.2.2).1 hneAB
  simp only [sum_const, smul_eq_mul, mul_one, card_product] at h2
  have h4 : F4.card = ctx.a c1 := (ctx.card_B4_B3_eq_ab c1).1
  have h3 : F3.card = ctx.b c2 := (ctx.card_B4_B3_eq_ab c2).2
  rw [h4, h3] at h2
  exact h1.trans h2

lemma card_117_sub_H2_le (ctx : CtxH1) {cH1 cH2 : Fin 7} (hne : cH1 ≠ cH2)
    {T : Finset (Fin 13)} (hT : ∀ v ∈ T, ctx.d4 v = 1 ∧ ctx.d3 v = 1 ∧ ∀ c : Fin 7, v ∈ ctx.S c → c = cH1 ∨ c = cH2) :
    T.card ≤ ctx.a cH1 * ctx.b cH2 + ctx.a cH2 * ctx.b cH1 := by
  let S4 := fun c : Fin 7 => (ctx.L3.attach.filter fun A => ctx.c3 A = c ∧ A.1.card = 4).biUnion fun A => A.1
  let S3 := fun c : Fin 7 => (ctx.L3.attach.filter fun B => ctx.c3 B = c ∧ B.1.card = 3).biUnion fun B => B.1
  have hsub : T ⊆ (S4 cH1 ∩ S3 cH2) ∪ (S4 cH2 ∩ S3 cH1) := fun v hv => by
    obtain ⟨hd4, hd3, hS⟩ := hT v hv
    obtain ⟨b4, hb4⟩ := card_pos.mp (by omega : 0 < ctx.d4 v)
    obtain ⟨hb4L, hb4c, hvb4⟩ := mem_filter.mp hb4
    have hb4L3 : b4 ∈ ctx.L3 := mem_filter.mpr ⟨hb4L, by omega⟩
    let A4 : ↑ctx.L3 := ⟨b4, hb4L3⟩
    obtain ⟨b3, hb3⟩ := card_pos.mp (by omega : 0 < ctx.d3 v)
    obtain ⟨hb3L, hb3c, hvb3⟩ := mem_filter.mp hb3
    have hb3L3 : b3 ∈ ctx.L3 := mem_filter.mpr ⟨hb3L, by omega⟩
    let A3 : ↑ctx.L3 := ⟨b3, hb3L3⟩
    have hneA : A4 ≠ A3 := fun h => by have := congrArg (fun x : ↑ctx.L3 => x.1.card) h; dsimp only [A4, A3] at this; omega
    have hneC : ctx.c3 A4 ≠ ctx.c3 A3 := ctx.hc3 A4 A3 hneA ⟨v, mem_inter.mpr ⟨hvb4, hvb3⟩⟩
    have hvS4 : v ∈ ctx.S (ctx.c3 A4) := by rw [ctx.hS_def]; exact mem_biUnion.mpr ⟨A4, mem_filter.mpr ⟨mem_attach _ _, rfl⟩, hvb4⟩
    have hvS3 : v ∈ ctx.S (ctx.c3 A3) := by rw [ctx.hS_def]; exact mem_biUnion.mpr ⟨A3, mem_filter.mpr ⟨mem_attach _ _, rfl⟩, hvb3⟩
    rcases hS (ctx.c3 A4) hvS4 with hc4 | hc4 <;> rcases hS (ctx.c3 A3) hvS3 with hc3 | hc3
    · exact absurd (hc4.trans hc3.symm) hneC
    · exact mem_union_left _ (mem_inter.mpr ⟨mem_biUnion.mpr ⟨A4, mem_filter.mpr ⟨mem_attach _ _, hc4, hb4c⟩, hvb4⟩,
        mem_biUnion.mpr ⟨A3, mem_filter.mpr ⟨mem_attach _ _, hc3, hb3c⟩, hvb3⟩⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨mem_biUnion.mpr ⟨A4, mem_filter.mpr ⟨mem_attach _ _, hc4, hb4c⟩, hvb4⟩,
        mem_biUnion.mpr ⟨A3, mem_filter.mpr ⟨mem_attach _ _, hc3, hb3c⟩, hvb3⟩⟩)
    · exact absurd (hc4.trans hc3.symm) hneC
  have h1 := (card_le_card hsub).trans (card_union_le _ _)
  have hb1 : (S4 cH1 ∩ S3 cH2).card ≤ ctx.a cH1 * ctx.b cH2 := ctx.card_inter_S4_S3_le hne
  have hb2 : (S4 cH2 ∩ S3 cH1).card ≤ ctx.a cH2 * ctx.b cH1 := ctx.card_inter_S4_S3_le hne.symm
  omega


lemma sum_w_eq_32_of_H2 (ctx : CtxH1) (hH2 : ctx.Heavy.card = 2) :
    ∑ c : Fin 7, ctx.w c = 32 := by
  have h1 : ∑ c : Fin 7, ctx.w c = 4 * ∑ c : Fin 7, ctx.a c + 3 * ∑ c : Fin 7, ctx.b c := by
    calc ∑ c : Fin 7, ctx.w c = ∑ c : Fin 7, (4 * ctx.a c + 3 * ctx.b c) := sum_congr rfl fun c _ => ctx.hw_ab c
      _ = 4 * ∑ c : Fin 7, ctx.a c + 3 * ∑ c : Fin 7, ctx.b c := by rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  have hn3_4 : ctx.n3 = 4 := by have := ctx.heavy_le; have : ctx.n3 ≤ 4 := ctx.hn3_hi; omega
  rw [ctx.hsum_a, ctx.hsum_b] at h1
  change ∑ c : Fin 7, ctx.w c = 4 * 5 + 3 * ctx.n3 at h1; omega

lemma profile_66_facts (ctx : CtxH1) (hH2 : ctx.Heavy.card = 2)
    (hHw12 : ∑ c ∈ ctx.Heavy, ctx.w c = 12) :
    (∀ c ∈ ctx.Heavy, ctx.w c = 6 ∧ ctx.a c = 0) ∧ (∀ c ∈ ctx.Light, ctx.w c = 4) := by
  have hL5 : ctx.Light.card = 5 := by have := ctx.light_add_heavy; omega
  have hwH6 : ∀ c ∈ ctx.Heavy, ctx.w c = 6 ∧ ctx.a c = 0 := fun c hc => by
    have hsp := (add_sum_erase ctx.Heavy ctx.w hc).symm
    have hrest : 6 * (ctx.Heavy.erase c).card ≤ ∑ c' ∈ ctx.Heavy.erase c, ctx.w c' := by
      calc 6 * (ctx.Heavy.erase c).card = ∑ _c' ∈ ctx.Heavy.erase c, 6 := by simp [mul_comm]
        _ ≤ ∑ c' ∈ ctx.Heavy.erase c, ctx.w c' := sum_le_sum fun c' hc' => (mem_filter.mp (mem_of_mem_erase hc')).2
    rw [card_erase_of_mem hc, hH2] at hrest
    have hw6 : ctx.w c = 6 := by have := (mem_filter.mp hc).2; omega
    have hab := ctx.hw_ab c; exact ⟨hw6, by omega⟩
  have huLH : ctx.Light ∪ ctx.Heavy = univ := by
    ext c; simp only [Light, Heavy, mem_union, mem_filter, mem_univ, true_and, iff_true]; exact ctx.hw_split c
  have hdLH : Disjoint ctx.Light ctx.Heavy := disjoint_left.mpr fun c h1 h2 => by
    have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hsum32 := ctx.sum_w_eq_32_of_H2 hH2
  have hLw20 : ∑ c ∈ ctx.Light, ctx.w c = 20 := by
    have hsp : ∑ c : Fin 7, ctx.w c = ∑ c ∈ ctx.Light, ctx.w c + ∑ c ∈ ctx.Heavy, ctx.w c := by
      conv_lhs => rw [← huLH]; rw [sum_union hdLH]
    omega
  refine ⟨hwH6, fun c hc => ?_⟩
  by_contra hne
  have hw3 : ctx.w c ≤ 3 := by have := (mem_filter.mp hc).2; omega
  have hsp := (add_sum_erase ctx.Light ctx.w hc).symm
  have hrest : ∑ c' ∈ ctx.Light.erase c, ctx.w c' ≤ 4 * (ctx.Light.erase c).card := by
    calc ∑ c' ∈ ctx.Light.erase c, ctx.w c' ≤ ∑ _c' ∈ ctx.Light.erase c, 4 :=
          sum_le_sum fun c' hc' => (mem_filter.mp (mem_of_mem_erase hc')).2
      _ = 4 * (ctx.Light.erase c).card := by simp [mul_comm]
  rw [card_erase_of_mem hc, hL5] at hrest; omega

lemma sumW_K0_bounds (ctx : CtxH1) {U : Finset (Fin 7)}
    (hall8 : ∀ c ∈ U, 8 ≤ ctx.W c) (hK0 : ∀ c ∈ ctx.Light, c ∉ U → 7 ≤ ctx.W c) :
    (U ∩ ctx.Light).card + (U ∩ ctx.Heavy).card = U.card ∧
    ∑ c : Fin 7, ctx.W c = ∑ c ∈ ctx.Light, ctx.W c + ∑ c ∈ ctx.Heavy, ctx.W c ∧
    7 * ctx.Light.card + (U ∩ ctx.Light).card ≤ ∑ c ∈ ctx.Light, ctx.W c ∧
    6 * ctx.Heavy.card + 2 * (U ∩ ctx.Heavy).card ≤ ∑ c ∈ ctx.Heavy, ctx.W c ∧
    ∑ c ∈ ctx.Heavy, ctx.w c ≤ ∑ c ∈ ctx.Heavy, ctx.W c := by
  let UL := U ∩ ctx.Light
  let UH := U ∩ ctx.Heavy
  have huLH : ctx.Light ∪ ctx.Heavy = univ := by
    ext c; simp only [Light, Heavy, mem_union, mem_filter, mem_univ, true_and, iff_true]; exact ctx.hw_split c
  have hdLH : Disjoint ctx.Light ctx.Heavy := disjoint_left.mpr fun c h1 h2 => by
    have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hU_split : UL.card + UH.card = U.card := by
    have hu : UL ∪ UH = U := by
      ext c; simp only [UL, UH, mem_union, mem_inter]; constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; rcases ctx.hw_split c with h4 | h6
        · exact Or.inl ⟨h, mem_filter.mpr ⟨mem_univ c, h4⟩⟩
        · exact Or.inr ⟨h, mem_filter.mpr ⟨mem_univ c, h6⟩⟩
    have hd : Disjoint UL UH := disjoint_left.mpr fun c h1 h2 =>
      disjoint_left.mp hdLH (mem_inter.mp h1).2 (mem_inter.mp h2).2
    rw [← card_union_of_disjoint hd, hu]
  have hsum_all : ∑ c : Fin 7, ctx.W c = ∑ c ∈ ctx.Light, ctx.W c + ∑ c ∈ ctx.Heavy, ctx.W c := by
    conv_lhs => rw [← huLH]; rw [sum_union hdLH]
  have hsumL_lb : 7 * ctx.Light.card + UL.card ≤ ∑ c ∈ ctx.Light, ctx.W c := by
    have hsub : UL ⊆ ctx.Light := inter_subset_right
    have hsp : ∑ c ∈ ctx.Light, ctx.W c = ∑ c ∈ UL, ctx.W c + ∑ c ∈ ctx.Light \ UL, ctx.W c :=
      (sum_sdiff hsub).symm.trans (add_comm _ _)
    have h1 : 8 * UL.card ≤ ∑ c ∈ UL, ctx.W c := by
      calc 8 * UL.card = ∑ _c ∈ UL, 8 := by simp [mul_comm]
        _ ≤ ∑ c ∈ UL, ctx.W c := sum_le_sum fun c hc => hall8 c (mem_inter.mp hc).1
    have h2 : 7 * (ctx.Light \ UL).card ≤ ∑ c ∈ ctx.Light \ UL, ctx.W c := by
      calc 7 * (ctx.Light \ UL).card = ∑ _c ∈ ctx.Light \ UL, 7 := by simp [mul_comm]
        _ ≤ ∑ c ∈ ctx.Light \ UL, ctx.W c := sum_le_sum fun c hc =>
            hK0 c (mem_sdiff.mp hc).1 (fun hU => (mem_sdiff.mp hc).2 (mem_inter.mpr ⟨hU, (mem_sdiff.mp hc).1⟩))
    have hcs : UL.card + (ctx.Light \ UL).card = ctx.Light.card := by
      rw [card_sdiff_of_subset hsub]; have := card_le_card hsub; omega
    omega
  have hsumH_lb : 6 * ctx.Heavy.card + 2 * UH.card ≤ ∑ c ∈ ctx.Heavy, ctx.W c := by
    have hsub : UH ⊆ ctx.Heavy := inter_subset_right
    have hsp : ∑ c ∈ ctx.Heavy, ctx.W c = ∑ c ∈ UH, ctx.W c + ∑ c ∈ ctx.Heavy \ UH, ctx.W c :=
      (sum_sdiff hsub).symm.trans (add_comm _ _)
    have h1 : 8 * UH.card ≤ ∑ c ∈ UH, ctx.W c := by
      calc 8 * UH.card = ∑ _c ∈ UH, 8 := by simp [mul_comm]
        _ ≤ ∑ c ∈ UH, ctx.W c := sum_le_sum fun c hc => hall8 c (mem_inter.mp hc).1
    have h2 : 6 * (ctx.Heavy \ UH).card ≤ ∑ c ∈ ctx.Heavy \ UH, ctx.W c := by
      calc 6 * (ctx.Heavy \ UH).card = ∑ _c ∈ ctx.Heavy \ UH, 6 := by simp [mul_comm]
        _ ≤ ∑ c ∈ ctx.Heavy \ UH, ctx.W c := sum_le_sum fun c hc => by
            have := (mem_filter.mp (mem_sdiff.mp hc).1).2; dsimp only [W]; omega
    have hcs : UH.card + (ctx.Heavy \ UH).card = ctx.Heavy.card := by
      rw [card_sdiff_of_subset hsub]; have := card_le_card hsub; omega
    omega
  have hsumH_w : ∑ c ∈ ctx.Heavy, ctx.w c ≤ ∑ c ∈ ctx.Heavy, ctx.W c :=
    sum_le_sum fun c _ => by dsimp only [W]; omega
  exact ⟨hU_split, hsum_all, hsumL_lb, hsumH_lb, hsumH_w⟩

set_option maxHeartbeats 800000 in
lemma peel_WL_eq8_K0_noB6 (ctx : CtxH1) {U : Finset (Fin 7)} (hP5 : 5 ≤ ctx.P.card)
    (hHpos : 1 ≤ ctx.Heavy.card) (hall8 : ∀ c ∈ U, 8 ≤ ctx.W c)
    (hK0 : ∀ c ∈ ctx.Light, c ∉ U → 7 ≤ ctx.W c)
    {c : Fin 7} (hcUL : c ∈ U ∩ ctx.Light) (hWc8 : ctx.W c = 8) :
    ((ctx.A c).filter fun v => ctx.w c + ctx.score U c v = 6).card ≤ (ctx.A c).card - 2 := by
  let UL := U ∩ ctx.Light
  let UH := U ∩ ctx.Heavy
  have hP4 : 4 ≤ ctx.P.card := by omega
  have hH_le2 : ctx.Heavy.card ≤ 2 := by have := ctx.heavy_le; have : ctx.n3 ≤ 4 := ctx.hn3_hi; omega
  have hLH7 := ctx.light_add_heavy
  have huLH : ctx.Light ∪ ctx.Heavy = univ := by
    ext x; simp only [Light, Heavy, mem_union, mem_filter, mem_univ, true_and, iff_true]; exact ctx.hw_split x
  have hdLH : Disjoint ctx.Light ctx.Heavy := disjoint_left.mpr fun x h1 h2 => by
    have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  obtain ⟨hU_split, hsum_all, hsumL_lb, hsumH_lb, hsumH_w⟩ := ctx.sumW_K0_bounds hall8 hK0
  change UL.card + UH.card = U.card at hU_split
  change 7 * ctx.Light.card + UL.card ≤ ∑ c ∈ ctx.Light, ctx.W c at hsumL_lb
  change 6 * ctx.Heavy.card + 2 * UH.card ≤ ∑ c ∈ ctx.Heavy, ctx.W c at hsumH_lb
  have hsum51 := ctx.sumW_P5 hP5
  have hU_le4 : U.card ≤ 4 := by omega
  have hcU : c ∈ U := (mem_inter.mp hcUL).1
  have hcL : c ∈ ctx.Light := (mem_inter.mp hcUL).2
  have hwc4 : ctx.w c ≤ 4 := (mem_filter.mp hcL).2
  let B6 := (ctx.A c).filter fun v => ctx.w c + ctx.score U c v = 6
  by_contra hgt
  have hB6_ge : (ctx.A c).card - 1 ≤ B6.card := by change ¬ (B6.card ≤ (ctx.A c).card - 2) at hgt; omega
  have hB6_ge3 : 3 ≤ B6.card := by dsimp only [W] at hWc8; omega
  have hB6_ch : ∀ v ∈ B6, ctx.Hbonus v c = 0 ∧ v ∉ ctx.F ∧ ctx.saved U v = 0 ∧
      (∀ cL ∈ ctx.Light, v ∉ ctx.S cL) ∧ (univ.filter fun x : Fin 7 => v ∈ ctx.S x) ⊆ ctx.Heavy := fun v hv => by
    have hvA := (mem_filter.mp hv).1
    have h6 := (mem_filter.mp hv).2
    have hms := ctx.master_score hcU hvA
    have hnF : v ∉ ctx.F := fun h => by rw [if_pos h] at hms; omega
    rw [if_neg hnF] at hms
    have hH0 : ctx.Hbonus v c = 0 := by omega
    have hs0 : ctx.saved U v = 0 := by omega
    have hvNotSL : ∀ cL ∈ ctx.Light, v ∉ ctx.S cL := fun cL hcL' => by
      by_cases heq : cL = c
      · exact heq ▸ (ctx.hAval c v hvA).1
      · exact ctx.notMem_S_light_of_H0 hH0 heq (mem_filter.mp hcL').2
    have hSsub : (univ.filter fun x : Fin 7 => v ∈ ctx.S x) ⊆ ctx.Heavy := fun x hx => by
      rcases ctx.hw_split x with h4 | h6'
      · exact absurd (mem_filter.mp hx).2 (hvNotSL x (mem_filter.mpr ⟨mem_univ x, h4⟩))
      · exact mem_filter.mpr ⟨mem_univ x, h6'⟩
    exact ⟨hH0, hnF, hs0, hvNotSL, hSsub⟩
  have hB6_disjF : Disjoint B6 ctx.F := disjoint_left.mpr fun v hv hF => (hB6_ch v hv).2.1 hF
  have hB6_subP : B6 ⊆ ctx.P := (filter_subset _ _).trans (ctx.hAsub c)
  have hUpos : 1 ≤ U.card := card_pos.mpr ⟨c, hcU⟩
  have hB6_nd_leU : ∀ v ∈ B6, ctx.need v ≤ U.card := fun v hv => by
    have hps := ctx.pastA_add_saved hcU (mem_filter.mp hv).1
    have hs0 := (hB6_ch v hv).2.2.1
    have hp_le : ctx.pastA U c v ≤ (U.erase c).card :=
      card_le_card fun c' hc' => mem_erase.mpr ⟨(mem_filter.mp hc').2.1, (mem_filter.mp hc').1⟩
    rw [card_erase_of_mem hcU] at hp_le; omega
  have hH2 : ctx.Heavy.card = 2 := by
    by_contra hne
    have hH1 : ctx.Heavy.card = 1 := by omega
    have hL6 : ctx.Light.card = 6 := by omega
    have hU3 : U.card ≤ 3 := by omega
    obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < B6.card)
    have hch := hB6_ch v hv
    have hdL1 : ctx.d4 v + ctx.d3 v ≤ 1 := by
      rw [← ctx.card_S_mem_eq_dL3 v]; exact (card_le_card hch.2.2.2.2).trans (by omega)
    have h12 := ctx.deg12 v
    have hnd := ctx.hneed_def v; rw [if_pos (hB6_subP hv), if_neg hch.2.1] at hnd
    change ctx.need v = ctx.d2 v - 5 at hnd
    have := hB6_nd_leU v hv; omega
  have hL5 : ctx.Light.card = 5 := by omega
  obtain ⟨cH1, cH2, hHne, hHeq⟩ := card_eq_two.mp hH2
  have hcH1_H : cH1 ∈ ctx.Heavy := hHeq ▸ mem_insert_self cH1 {cH2}
  have hcH2_H : cH2 ∈ ctx.Heavy := hHeq ▸ mem_insert_of_mem (mem_singleton_self cH2)
  have hsumH_eq : ∑ x ∈ ctx.Heavy, ctx.w x = ctx.w cH1 + ctx.w cH2 := by rw [hHeq, sum_pair hHne]
  have hB6_dL2 : ∀ v ∈ B6, ctx.d4 v + ctx.d3 v = 2 ∧ v ∈ ctx.S cH1 ∧ v ∈ ctx.S cH2 := fun v hv => by
    have hch := hB6_ch v hv
    have hdL_le2 : ctx.d4 v + ctx.d3 v ≤ 2 := by
      rw [← ctx.card_S_mem_eq_dL3 v]; exact (card_le_card hch.2.2.2.2).trans (by omega)
    have h12 := ctx.deg12 v
    have hnd := ctx.hneed_def v; rw [if_pos (hB6_subP hv), if_neg hch.2.1] at hnd
    change ctx.need v = ctx.d2 v - 5 at hnd
    have hnd_le := hB6_nd_leU v hv
    have hdL2 : ctx.d4 v + ctx.d3 v = 2 := by
      by_contra hne2
      have hdL1 : ctx.d4 v + ctx.d3 v ≤ 1 := by omega
      have hU4 : U.card = 4 := by omega
      have hUH0 : UH.card = 0 := by omega
      have hUL4 : UL.card = 4 := by omega
      have hHw12 : ∑ x ∈ ctx.Heavy, ctx.w x = 12 := by
        have := (mem_filter.mp hcH1_H).2; have := (mem_filter.mp hcH2_H).2; omega
      have h66 := ctx.profile_66_facts hH2 hHw12
      have hd4_0 : ctx.d4 v = 0 := by
        by_contra hpos
        obtain ⟨b, hb⟩ := card_pos.mp (by omega : 0 < ctx.d4 v)
        obtain ⟨hbL, hb4, hvb⟩ := mem_filter.mp hb
        have hbL3 : b ∈ ctx.L3 := mem_filter.mpr ⟨hbL, by omega⟩
        let A : ↑ctx.L3 := ⟨b, hbL3⟩
        have hvSA : v ∈ ctx.S (ctx.c3 A) := by
          rw [ctx.hS_def]; exact mem_biUnion.mpr ⟨A, mem_filter.mpr ⟨mem_attach _ _, rfl⟩, hvb⟩
        have hcAH : ctx.c3 A ∈ ctx.Heavy := hch.2.2.2.2 (mem_filter.mpr ⟨mem_univ _, hvSA⟩)
        have ha0 : ctx.a (ctx.c3 A) = 0 := (h66.1 (ctx.c3 A) hcAH).2
        have h4pos : 1 ≤ (ctx.L3.attach.filter fun B => ctx.c3 B = ctx.c3 A ∧ B.1.card = 4).card :=
          card_pos.mpr ⟨A, mem_filter.mpr ⟨mem_attach _ _, rfl, hb4⟩⟩
        rw [(ctx.card_B4_B3_eq_ab (ctx.c3 A)).1] at h4pos; omega
      omega
    have hSeq : (univ.filter fun x : Fin 7 => v ∈ ctx.S x) = ctx.Heavy :=
      eq_of_subset_of_card_le hch.2.2.2.2 (by rw [ctx.card_S_mem_eq_dL3 v]; omega)
    have h1 : cH1 ∈ univ.filter fun x : Fin 7 => v ∈ ctx.S x := hSeq.symm ▸ hcH1_H
    have h2 : cH2 ∈ univ.filter fun x : Fin 7 => v ∈ ctx.S x := hSeq.symm ▸ hcH2_H
    exact ⟨hdL2, (mem_filter.mp h1).2, (mem_filter.mp h2).2⟩
  obtain ⟨v1, hv1B, hv1_d4⟩ := ctx.exists_d4_1_of_card3_disjF hB6_subP hB6_ge3 hB6_disjF
  have hB6_wH_bound : ∀ v ∈ B6, ∀ A : ↑ctx.L3, v ∈ A.1 → ctx.w (ctx.c3 A) ≤ ctx.w c + A.1.card := fun v hv A hvA => by
    by_contra hlt
    have hvS : v ∈ ctx.S (ctx.c3 A) := by
      rw [ctx.hS_def]; exact mem_biUnion.mpr ⟨A, mem_filter.mpr ⟨mem_attach _ _, rfl⟩, hvA⟩
    have hneC : ctx.c3 A ≠ c := fun h => (ctx.hAval c v (mem_filter.mp hv).1).1 (h ▸ hvS)
    have h1 : 1 ≤ (univ.filter fun c' : Fin 7 => c' ≠ c ∧ v ∈ ctx.S c' ∧
        (ctx.w c' ≤ 4 ∨ ∃ B : ↑ctx.L3, ctx.c3 B = c' ∧ v ∈ B.1 ∧ ctx.w c + B.1.card < ctx.w c')).card :=
      card_pos.mpr ⟨ctx.c3 A, mem_filter.mpr ⟨mem_univ _, hneC, hvS, Or.inr ⟨A, rfl, hvA, by omega⟩⟩⟩
    have hHb := ctx.Hbonus_ge_light_and_heavy v c
    have h0 := (hB6_ch v hv).1; omega
  have hB6_nd_leUL : ∀ v ∈ B6, ctx.need v ≤ UL.card := fun v hv => by
    have hvP := hB6_subP hv
    have hs0 := (hB6_ch v hv).2.2.1
    have hH := hB6_dL2 v hv
    rw [← ctx.hAdeg v hvP]
    have hsub : (univ.filter fun x : Fin 7 => v ∈ ctx.A x) ⊆ UL := fun x hx => by
      have hvAx := (mem_filter.mp hx).2
      have hxU : x ∈ U := by
        by_contra hnU
        have : 1 ≤ ctx.saved U v := card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_univ x, hnU, hvAx⟩⟩; omega
      refine mem_inter.mpr ⟨hxU, ?_⟩
      rcases ctx.hw_split x with h4 | h6
      · exact mem_filter.mpr ⟨mem_univ x, h4⟩
      · exfalso
        have hxH : x ∈ ctx.Heavy := mem_filter.mpr ⟨mem_univ x, h6⟩
        rw [hHeq, mem_insert, mem_singleton] at hxH
        rcases hxH with rfl | rfl
        · exact (ctx.hAval x v hvAx).1 hH.2.1
        · exact (ctx.hAval x v hvAx).1 hH.2.2
    exact card_le_card hsub
  let B117 := B6.filter fun v => ctx.d4 v = 1
  let B028 := B6.filter fun v => ctx.d4 v = 0
  have huB : B117 ∪ B028 = B6 := by
    ext v; simp only [B117, B028, mem_union, mem_filter]; constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hv; have := ctx.P_q_le3 (hB6_subP hv)
      by_cases h1 : ctx.d4 v = 1; exact Or.inl ⟨hv, h1⟩; exact Or.inr ⟨hv, by omega⟩
  have hdB : Disjoint B117 B028 := disjoint_left.mpr fun v h1 h0 => by
    have := (mem_filter.mp h1).2; have := (mem_filter.mp h0).2; omega
  have hBcard : B117.card + B028.card = B6.card := by rw [← card_union_of_disjoint hdB, huB]
  have hB117_le : B117.card ≤ ctx.a cH1 * ctx.b cH2 + ctx.a cH2 * ctx.b cH1 := by
    refine ctx.card_117_sub_H2_le hHne fun v hv => ?_
    have hvB := (mem_filter.mp hv).1
    have hd4 := (mem_filter.mp hv).2
    have hdL := (hB6_dL2 v hvB).1
    refine ⟨hd4, by omega, fun x hx => ?_⟩
    have hxH : x ∈ ctx.Heavy := (hB6_ch v hvB).2.2.2.2 (mem_filter.mpr ⟨mem_univ x, hx⟩)
    rw [hHeq, mem_insert, mem_singleton] at hxH; exact hxH
  have hB117_pos : 1 ≤ B117.card := card_pos.mpr ⟨v1, mem_filter.mpr ⟨hv1B, hv1_d4⟩⟩
  have hUL_ge2 : 2 ≤ UL.card := by
    have hnd := ctx.hneed_def v1; rw [if_pos (hB6_subP hv1B), if_neg (hB6_ch v1 hv1B).2.1] at hnd
    change ctx.need v1 = ctx.d2 v1 - 5 at hnd
    have h12 := ctx.deg12 v1; have hdL := (hB6_dL2 v1 hv1B).1
    have := hB6_nd_leUL v1 hv1B; omega
  have hUL_ge3_of_028 : 1 ≤ B028.card → 3 ≤ UL.card := fun hpos => by
    obtain ⟨v0, hv0⟩ := card_pos.mp hpos
    have hv0B := (mem_filter.mp hv0).1; have hd4 := (mem_filter.mp hv0).2
    have hnd := ctx.hneed_def v0; rw [if_pos (hB6_subP hv0B), if_neg (hB6_ch v0 hv0B).2.1] at hnd
    change ctx.need v0 = ctx.d2 v0 - 5 at hnd
    have h12 := ctx.deg12 v0; have hdL := (hB6_dL2 v0 hv0B).1
    have := hB6_nd_leUL v0 hv0B; omega
  have hwH1_le8 : ctx.w cH1 ≤ 8 := by by_contra hgt; have : ctx.Heavy.card = 1 := ctx.h9_H1 cH1 (by omega); omega
  have hwH2_le8 : ctx.w cH2 ≤ 8 := by by_contra hgt; have : ctx.Heavy.card = 1 := ctx.h9_H1 cH2 (by omega); omega
  have hwH1_ge6 : 6 ≤ ctx.w cH1 := (mem_filter.mp hcH1_H).2
  have hwH2_ge6 : 6 ≤ ctx.w cH2 := (mem_filter.mp hcH2_H).2
  have hab1 := ctx.hw_ab cH1; have hab2 := ctx.hw_ab cH2
  have hHw_ge13 : 13 ≤ ctx.w cH1 + ctx.w cH2 := by
    by_contra hlt
    have hw1_6 : ctx.w cH1 = 6 := by omega
    have hw2_6 : ctx.w cH2 = 6 := by omega
    have ha10 : ctx.a cH1 = 0 := by omega
    have ha20 : ctx.a cH2 = 0 := by omega
    rw [ha10, ha20] at hB117_le
    simp only [zero_mul, mul_zero, add_zero, Nat.le_zero] at hB117_le
    omega
  by_cases hwc3 : ctx.w c = 3
  · have hB6_4 : 4 ≤ B6.card := by dsimp only [W] at hWc8; omega
    have hB028_0 : B028.card = 0 := by
      by_contra hne0
      obtain ⟨v0, hv0⟩ := card_pos.mp (by omega : 0 < B028.card)
      have hv0B := (mem_filter.mp hv0).1; have hd4 := (mem_filter.mp hv0).2
      have hS3_le6 : ∀ x ∈ ctx.Heavy, v0 ∈ ctx.S x → ctx.w x ≤ 6 := fun x _ hvS => by
        rw [ctx.hS_def] at hvS; obtain ⟨A, hAF, hvA⟩ := mem_biUnion.mp hvS
        have hAc := (mem_filter.mp hAF).2
        have hA3 : A.1.card = 3 := by
          have h3 := (mem_filter.mp A.2).2; have h4 := ctx.hb4 A.1 (mem_filter.mp A.2).1
          by_contra hne3; have h4eq : A.1.card = 4 := by omega
          have : 1 ≤ ctx.d4 v0 := card_pos.mpr ⟨A.1, mem_filter.mpr ⟨(mem_filter.mp A.2).1, h4eq, hvA⟩⟩; omega
        have := hB6_wH_bound v0 hv0B A hvA; rw [hAc] at this; omega
      have := hS3_le6 cH1 hcH1_H (hB6_dL2 v0 hv0B).2.1
      have := hS3_le6 cH2 hcH2_H (hB6_dL2 v0 hv0B).2.2; omega
    have h7le : ctx.w cH1 ≤ 7 ∧ ctx.w cH2 ≤ 7 := by
      have h1 : ∀ x ∈ ctx.Heavy, v1 ∈ ctx.S x → ctx.w x ≤ 7 := fun x _ hvS => by
        rw [ctx.hS_def] at hvS; obtain ⟨A, hAF, hvA⟩ := mem_biUnion.mp hvS
        have hAc := (mem_filter.mp hAF).2; have h4 := ctx.hb4 A.1 (mem_filter.mp A.2).1
        have := hB6_wH_bound v1 hv1B A hvA; rw [hAc] at this; omega
      exact ⟨h1 cH1 hcH1_H (hB6_dL2 v1 hv1B).2.1, h1 cH2 hcH2_H (hB6_dL2 v1 hv1B).2.2⟩
    have hmul_le2 := ab_cross_le2 hab1 hab2 hwH1_ge6 hwH1_le8 hwH2_ge6 hwH2_le8 (Or.inl h7le)
    omega
  have hwc4_eq : ctx.w c = 4 := by have := ctx.hw_ge3 c; omega
  have hB028_bpos : 1 ≤ B028.card → 1 ≤ ctx.b cH1 ∧ 1 ≤ ctx.b cH2 := fun hpos => by
    obtain ⟨v0, hv0⟩ := card_pos.mp hpos
    have hv0B := (mem_filter.mp hv0).1; have hd4 := (mem_filter.mp hv0).2
    have hS3_b : ∀ x ∈ ctx.Heavy, v0 ∈ ctx.S x → 1 ≤ ctx.b x := fun x _ hvS => by
      rw [ctx.hS_def] at hvS; obtain ⟨A, hAF, hvA⟩ := mem_biUnion.mp hvS
      have hAc := (mem_filter.mp hAF).2
      have hA3 : A.1.card = 3 := by
        have h3 := (mem_filter.mp A.2).2; have h4 := ctx.hb4 A.1 (mem_filter.mp A.2).1
        by_contra hne3; have h4eq : A.1.card = 4 := by omega
        have : 1 ≤ ctx.d4 v0 := card_pos.mpr ⟨A.1, mem_filter.mpr ⟨(mem_filter.mp A.2).1, h4eq, hvA⟩⟩; omega
      have h3pos : 1 ≤ (ctx.L3.attach.filter fun B => ctx.c3 B = x ∧ B.1.card = 3).card :=
        card_pos.mpr ⟨A, mem_filter.mpr ⟨mem_attach _ _, hAc, hA3⟩⟩
      rw [(ctx.card_B4_B3_eq_ab x).2] at h3pos; exact h3pos
    exact ⟨hS3_b cH1 hcH1_H (hB6_dL2 v0 hv0B).2.1, hS3_b cH2 hcH2_H (hB6_dL2 v0 hv0B).2.2⟩
  have hHw_le14 : ctx.w cH1 + ctx.w cH2 ≤ 14 := by
    by_contra hgt
    have hB028_0 : B028.card = 0 := by
      by_contra hne0; have := hB028_bpos (by omega); omega
    have hmul_le2 := ab_cross_le2 hab1 hab2 hwH1_ge6 hwH1_le8 hwH2_ge6 hwH2_le8 (Or.inr (by omega))
    omega
  have hsum_Hw_UL : 35 + UL.card + (ctx.w cH1 + ctx.w cH2) ≤ ∑ x : Fin 7, ctx.W x := by omega
  by_cases hHw14 : ctx.w cH1 + ctx.w cH2 = 14
  · by_cases h77 : ctx.w cH1 = 7
    · have h77' : ctx.w cH2 = 7 := by omega
      have hmul2 := ab_cross_le2 hab1 hab2 hwH1_ge6 hwH1_le8 hwH2_ge6 hwH2_le8 (Or.inl ⟨by omega, by omega⟩)
      have hUL3 := hUL_ge3_of_028 (by omega); omega
    · have hB028_0 : B028.card = 0 := by
        by_contra hne0; have := hB028_bpos (by omega); omega
      have hUL2 : UL.card = 2 := by omega
      have hP6 : ctx.P.card ≤ 6 := by by_contra hgt; have := ctx.sumW_P7 (by omega); omega
      let c8 := if ctx.w cH1 = 8 then cH1 else cH2
      have ha8 : ctx.a c8 = 2 := by dsimp only [c8]; split_ifs <;> omega
      have hB6_in_c8 : ∀ v ∈ B6, v ∈ (ctx.L3.attach.filter fun A => ctx.c3 A = c8 ∧ A.1.card = 4).biUnion (fun A => A.1) := fun v hv => by
        have hv1 : ctx.d4 v = 1 := by
          have : v ∈ B117 := by rw [← huB] at hv; rcases mem_union.mp hv with h1 | h0; exact h1; exfalso; have : 1 ≤ B028.card := card_pos.mpr ⟨v, h0⟩; omega
          exact (mem_filter.mp this).2
        obtain ⟨b, hb⟩ := card_pos.mp (by omega : 0 < ctx.d4 v)
        obtain ⟨hbL, hb4, hvb⟩ := mem_filter.mp hb
        have hbL3 : b ∈ ctx.L3 := mem_filter.mpr ⟨hbL, by omega⟩
        let A : ↑ctx.L3 := ⟨b, hbL3⟩
        have hvSA : v ∈ ctx.S (ctx.c3 A) := by rw [ctx.hS_def]; exact mem_biUnion.mpr ⟨A, mem_filter.mpr ⟨mem_attach _ _, rfl⟩, hvb⟩
        have hcH : ctx.c3 A ∈ ctx.Heavy := (hB6_ch v hv).2.2.2.2 (mem_filter.mpr ⟨mem_univ _, hvSA⟩)
        have ha_pos : 1 ≤ ctx.a (ctx.c3 A) := by
          have h1 : 1 ≤ (ctx.L3.attach.filter fun B => ctx.c3 B = ctx.c3 A ∧ B.1.card = 4).card :=
            card_pos.mpr ⟨A, mem_filter.mpr ⟨mem_attach _ _, rfl, hb4⟩⟩
          rw [(ctx.card_B4_B3_eq_ab (ctx.c3 A)).1] at h1; exact h1
        have hc_eq : ctx.c3 A = c8 := by
          rw [hHeq, mem_insert, mem_singleton] at hcH
          dsimp only [c8]
          rcases hcH with h1 | h2
          · rw [h1] at ha_pos ⊢; split_ifs; rfl; omega
          · rw [h2] at ha_pos ⊢; split_ifs; omega; rfl
        exact mem_biUnion.mpr ⟨A, mem_filter.mpr ⟨mem_attach _ _, hc_eq, hb4⟩, hvb⟩
      have hF3 : 3 ≤ ctx.F.card := by
        let F4 := ctx.L3.attach.filter fun A => ctx.c3 A = c8 ∧ A.1.card = 4
        have hF4c : F4.card = 2 := by rw [(ctx.card_B4_B3_eq_ab c8).1]; exact ha8
        have hex2 : ∃ A ∈ F4, 2 ≤ (A.1 ∩ B6).card := by
          by_contra hall; push Not at hall
          have hsub : B6 ⊆ F4.biUnion fun A => A.1 ∩ B6 := fun v hv => by
            obtain ⟨A, hAF, hvA⟩ := mem_biUnion.mp (hB6_in_c8 v hv)
            exact mem_biUnion.mpr ⟨A, hAF, mem_inter.mpr ⟨hvA, hv⟩⟩
          have h1 := (card_le_card hsub).trans card_biUnion_le
          have h2 : ∑ A ∈ F4, (A.1 ∩ B6).card ≤ ∑ _A ∈ F4, 1 := sum_le_sum fun A hA => by have := hall A hA; omega
          simp only [sum_const, smul_eq_mul, mul_one, hF4c] at h2; omega
        obtain ⟨A, hAF, hA2⟩ := hex2
        have hA4L : A.1 ∈ ctx.L.filter fun b => b.card = 4 := mem_filter.mpr ⟨(mem_filter.mp A.2).1, (mem_filter.mp hAF).2.2⟩
        have hAP2 : 2 ≤ (A.1 ∩ ctx.P).card := hA2.trans (card_le_card fun v hv => mem_inter.mpr ⟨(mem_inter.mp hv).1, hB6_subP (mem_inter.mp hv).2⟩)
        rcases ctx.hF_blk A.1 hA4L hAP2 with heq | hge
        · have hc := card_le_card (union_subset hB6_subP ctx.hFsub); rw [card_union_of_disjoint hB6_disjF] at hc; omega
        · omega
      have hP6eq : ctx.P.card = 6 := by
        have hc := card_le_card (union_subset hB6_subP ctx.hFsub); rw [card_union_of_disjoint hB6_disjF] at hc; omega
      have hB6_eq3 : B6.card = 3 := by
        have hc := card_le_card (union_subset hB6_subP ctx.hFsub); rw [card_union_of_disjoint hB6_disjF] at hc; omega
      have hF_eq3 : ctx.F.card = 3 := by
        have hc := card_le_card (union_subset hB6_subP ctx.hFsub); rw [card_union_of_disjoint hB6_disjF] at hc; omega
      have huP : B6 ∪ ctx.F = ctx.P := eq_of_subset_of_card_le (union_subset hB6_subP ctx.hFsub) (by rw [card_union_of_disjoint hB6_disjF]; omega)
      have hLw18 : ∑ x ∈ ctx.Light, ctx.w x = 18 := by
        have hsum32 := ctx.sum_w_eq_32_of_H2 hH2
        have hsp : ∑ x : Fin 7, ctx.w x = ∑ x ∈ ctx.Light, ctx.w x + ∑ x ∈ ctx.Heavy, ctx.w x := by
          conv_lhs => rw [← huLH]; rw [sum_union hdLH]
        omega
      have hex_co3 : ∃ co ∈ ctx.Light \ UL, ctx.w co = 3 := by
        by_contra hall; push Not at hall
        have hLout3 : (ctx.Light \ UL).card = 3 := by rw [card_sdiff_of_subset inter_subset_right, hL5, hUL2]
        have hsumO : ∑ x ∈ ctx.Light \ UL, ctx.w x = 12 := by
          have h1 : ∑ x ∈ ctx.Light \ UL, ctx.w x = ∑ _x ∈ ctx.Light \ UL, 4 := sum_congr rfl fun x hx => by
            have h4 := (mem_filter.mp (mem_sdiff.mp hx).1).2; have h3 := ctx.hw_ge3 x; have := hall x hx; omega
          rw [h1]; simp [hLout3]
        have hsumU : 7 ≤ ∑ x ∈ UL, ctx.w x := by
          rw [← add_sum_erase UL ctx.w hcUL]
          have her : (UL.erase c).card = 1 := by rw [card_erase_of_mem hcUL, hUL2]
          have hrest : 3 ≤ ∑ x ∈ UL.erase c, ctx.w x := by
            calc 3 = ∑ _x ∈ UL.erase c, 3 := by simp [her]
              _ ≤ ∑ x ∈ UL.erase c, ctx.w x := sum_le_sum fun x _ => ctx.hw_ge3 x
          omega
        have hsp : ∑ x ∈ ctx.Light, ctx.w x = ∑ x ∈ UL, ctx.w x + ∑ x ∈ ctx.Light \ UL, ctx.w x :=
          (sum_sdiff inter_subset_right).symm.trans (add_comm _ _)
        omega
      obtain ⟨co, hco, hwco3⟩ := hex_co3
      have hcoL : co ∈ ctx.Light := (mem_sdiff.mp hco).1
      have hcoU : co ∉ U := fun hU => (mem_sdiff.mp hco).2 (mem_inter.mpr ⟨hU, hcoL⟩)
      have hWco7 := hK0 co hcoL hcoU
      have hAco4 : 4 ≤ (ctx.A co).card := by dsimp only [W] at hWco7; omega
      have hAco_subF : ctx.A co ⊆ ctx.F := fun v hv => by
        have hm : v ∈ B6 ∪ ctx.F := huP.symm ▸ ctx.hAsub co hv
        rcases mem_union.mp hm with hB | hF
        · exfalso; have : 1 ≤ ctx.saved U v := card_pos.mpr ⟨co, mem_filter.mpr ⟨mem_univ co, hcoU, hv⟩⟩
          have := (hB6_ch v hB).2.2.1; omega
        · exact hF
      have := hAco4.trans (card_le_card hAco_subF); omega
  · have hHw13 : ctx.w cH1 + ctx.w cH2 = 13 := by omega
    have hmul2 := ab_cross_le2 hab1 hab2 hwH1_ge6 hwH1_le8 hwH2_ge6 hwH2_le8 (Or.inl ⟨by omega, by omega⟩)
    have hB028_ge1 : 1 ≤ B028.card := by omega
    have hUL3 := hUL_ge3_of_028 hB028_ge1
    have hsum51eq : ∑ x : Fin 7, ctx.W x = 51 := by omega
    have hP6 : ctx.P.card ≤ 6 := by by_contra hgt; have := ctx.sumW_P7 (by omega); omega
    have hsumH13 : ∑ x ∈ ctx.Heavy, ctx.W x = 13 := by omega
    have hAH_empty : ∀ x ∈ ctx.Heavy, ctx.A x = ∅ := fun x hx => by
      by_contra hne; obtain ⟨u, hu⟩ := nonempty_iff_ne_empty.mpr hne
      have h1 : 1 ≤ (ctx.A x).card := card_pos.mpr ⟨u, hu⟩
      have hsp := (add_sum_erase ctx.Heavy ctx.W hx).symm
      have hspw := (add_sum_erase ctx.Heavy ctx.w hx).symm
      have hrest : ∑ y ∈ ctx.Heavy.erase x, ctx.w y ≤ ∑ y ∈ ctx.Heavy.erase x, ctx.W y :=
        sum_le_sum fun y _ => by dsimp only [W]; omega
      have hWx : ctx.W x = ctx.w x + (ctx.A x).card := rfl; omega
    have hnd_le5 : ∀ v ∈ ctx.P, ctx.need v ≤ 5 := fun v hv => by
      rw [← ctx.hAdeg v hv]
      have hsub : (univ.filter fun x : Fin 7 => v ∈ ctx.A x) ⊆ ctx.Light := fun x hx => by
        rcases ctx.hw_split x with h4 | h6
        · exact mem_filter.mpr ⟨mem_univ x, h4⟩
        · exfalso; have hA := (mem_filter.mp hx).2; rw [hAH_empty x (mem_filter.mpr ⟨mem_univ x, h6⟩)] at hA; exact notMem_empty v hA
      exact (card_le_card hsub).trans (by omega)
    have hsum_need19 : ∑ v ∈ ctx.P, ctx.need v = 19 := by
      have := ctx.sumW_eq_need; have hn3_4 : ctx.n3 = 4 := by have := ctx.heavy_le; have : ctx.n3 ≤ 4 := ctx.hn3_hi; omega
      omega
    have hW0_2P := ctx.two_W0_add_P_le9
    by_cases hB028_ge2 : 2 ≤ B028.card
    · have hW0_ge2 : 2 ≤ (ctx.P.filter fun v => ctx.d4 v = 0).card :=
        hB028_ge2.trans (card_le_card fun v hv => mem_filter.mpr ⟨hB6_subP (mem_filter.mp hv).1, (mem_filter.mp hv).2⟩)
      have hP5eq : ctx.P.card = 5 := by omega
      have hF2 : 2 ≤ ctx.F.card := ctx.hF_ge2 hP4
      have hB6_3 : B6.card = 3 := by
        have hc := card_le_card (union_subset hB6_subP ctx.hFsub); rw [card_union_of_disjoint hB6_disjF] at hc; omega
      have hF_2 : ctx.F.card = 2 := by
        have hc := card_le_card (union_subset hB6_subP ctx.hFsub); rw [card_union_of_disjoint hB6_disjF] at hc; omega
      have huP : B6 ∪ ctx.F = ctx.P := eq_of_subset_of_card_le (union_subset hB6_subP ctx.hFsub) (by rw [card_union_of_disjoint hB6_disjF]; omega)
      have hB6_sum : ∑ v ∈ B6, ctx.need v ≤ 8 := by
        rw [← huB, sum_union hdB]
        have s1 : ∑ v ∈ B117, ctx.need v ≤ 2 * B117.card := by
          calc ∑ v ∈ B117, ctx.need v ≤ ∑ _v ∈ B117, 2 := sum_le_sum fun v hv => by
                have hvB := (mem_filter.mp hv).1; have hd4 := (mem_filter.mp hv).2
                have hnd := ctx.hneed_def v; rw [if_pos (hB6_subP hvB), if_neg (hB6_ch v hvB).2.1] at hnd
                change ctx.need v = ctx.d2 v - 5 at hnd
                have h12 := ctx.deg12 v; have hdL := (hB6_dL2 v hvB).1; omega
            _ = 2 * B117.card := by simp [mul_comm]
        have s0 : ∑ v ∈ B028, ctx.need v ≤ 3 * B028.card := by
          calc ∑ v ∈ B028, ctx.need v ≤ ∑ _v ∈ B028, 3 := sum_le_sum fun v hv => by
                have hvB := (mem_filter.mp hv).1; have hd4 := (mem_filter.mp hv).2
                have hnd := ctx.hneed_def v; rw [if_pos (hB6_subP hvB), if_neg (hB6_ch v hvB).2.1] at hnd
                change ctx.need v = ctx.d2 v - 5 at hnd
                have h12 := ctx.deg12 v; have hdL := (hB6_dL2 v hvB).1; omega
            _ = 3 * B028.card := by simp [mul_comm]
        omega
      have hF_sum : ∑ v ∈ ctx.F, ctx.need v ≤ 10 := by
        calc ∑ v ∈ ctx.F, ctx.need v ≤ ∑ _v ∈ ctx.F, 5 := sum_le_sum fun v hv => hnd_le5 v (ctx.hFsub hv)
          _ = 10 := by simp [hF_2]
      rw [← huP, sum_union hB6_disjF] at hsum_need19; omega
    · have hB028_1 : B028.card = 1 := by omega
      have hB117_2 : B117.card = 2 := by omega
      let c7 := if ctx.w cH1 = 7 then cH1 else cH2
      have ha7 : ctx.a c7 = 1 := by dsimp only [c7]; split_ifs <;> omega
      obtain ⟨A7, hA7_eq⟩ := card_eq_one.mp (by rw [(ctx.card_B4_B3_eq_ab c7).1]; exact ha7)
      have hA7_mem : A7 ∈ ctx.L3.attach.filter fun A => ctx.c3 A = c7 ∧ A.1.card = 4 := hA7_eq ▸ mem_singleton_self A7
      have hB117_subA7 : B117 ⊆ A7.1 ∩ ctx.P := fun v hv => by
        have hvB := (mem_filter.mp hv).1; have hd4 := (mem_filter.mp hv).2
        obtain ⟨b, hb⟩ := card_pos.mp (by omega : 0 < ctx.d4 v)
        obtain ⟨hbL, hb4, hvb⟩ := mem_filter.mp hb
        have hbL3 : b ∈ ctx.L3 := mem_filter.mpr ⟨hbL, by omega⟩
        let A : ↑ctx.L3 := ⟨b, hbL3⟩
        have hvSA : v ∈ ctx.S (ctx.c3 A) := by rw [ctx.hS_def]; exact mem_biUnion.mpr ⟨A, mem_filter.mpr ⟨mem_attach _ _, rfl⟩, hvb⟩
        have hcH : ctx.c3 A ∈ ctx.Heavy := (hB6_ch v hvB).2.2.2.2 (mem_filter.mpr ⟨mem_univ _, hvSA⟩)
        have ha_pos : 1 ≤ ctx.a (ctx.c3 A) := by
          have h1 : 1 ≤ (ctx.L3.attach.filter fun B => ctx.c3 B = ctx.c3 A ∧ B.1.card = 4).card :=
            card_pos.mpr ⟨A, mem_filter.mpr ⟨mem_attach _ _, rfl, hb4⟩⟩
          rw [(ctx.card_B4_B3_eq_ab (ctx.c3 A)).1] at h1; exact h1
        have hc_eq : ctx.c3 A = c7 := by
          rw [hHeq, mem_insert, mem_singleton] at hcH
          dsimp only [c7]
          rcases hcH with h1 | h2
          · rw [h1] at ha_pos ⊢; split_ifs; rfl; omega
          · rw [h2] at ha_pos ⊢; split_ifs; omega; rfl
        have hAeq : A = A7 := mem_singleton.mp (hA7_eq ▸ mem_filter.mpr ⟨mem_attach _ _, hc_eq, hb4⟩)
        exact mem_inter.mpr ⟨hAeq ▸ hvb, hB6_subP hvB⟩
      have hF3 : 3 ≤ ctx.F.card := by
        have hA7L4 : A7.1 ∈ ctx.L.filter fun b => b.card = 4 := mem_filter.mpr ⟨(mem_filter.mp A7.2).1, (mem_filter.mp hA7_mem).2.2⟩
        rcases ctx.hF_blk A7.1 hA7L4 (by have := card_le_card hB117_subA7; omega) with heq | hge
        · have hc := card_le_card (union_subset hB6_subP ctx.hFsub); rw [card_union_of_disjoint hB6_disjF] at hc; omega
        · have := card_le_card hB117_subA7; omega
      have hP6eq : ctx.P.card = 6 := by
        have hc := card_le_card (union_subset hB6_subP ctx.hFsub); rw [card_union_of_disjoint hB6_disjF] at hc; omega
      have hB6_3 : B6.card = 3 := by
        have hc := card_le_card (union_subset hB6_subP ctx.hFsub); rw [card_union_of_disjoint hB6_disjF] at hc; omega
      have hF_3 : ctx.F.card = 3 := by
        have hc := card_le_card (union_subset hB6_subP ctx.hFsub); rw [card_union_of_disjoint hB6_disjF] at hc; omega
      have huP : B6 ∪ ctx.F = ctx.P := eq_of_subset_of_card_le (union_subset hB6_subP ctx.hFsub) (by rw [card_union_of_disjoint hB6_disjF]; omega)
      have hB6_sum : ∑ v ∈ B6, ctx.need v ≤ 7 := by
        rw [← huB, sum_union hdB]
        have s1 : ∑ v ∈ B117, ctx.need v ≤ 4 := by
          calc ∑ v ∈ B117, ctx.need v ≤ ∑ _v ∈ B117, 2 := sum_le_sum fun v hv => by
                have hvB := (mem_filter.mp hv).1; have hd4 := (mem_filter.mp hv).2
                have hnd := ctx.hneed_def v; rw [if_pos (hB6_subP hvB), if_neg (hB6_ch v hvB).2.1] at hnd
                change ctx.need v = ctx.d2 v - 5 at hnd
                have h12 := ctx.deg12 v; have hdL := (hB6_dL2 v hvB).1; omega
            _ = 4 := by simp [hB117_2]
        have s0 : ∑ v ∈ B028, ctx.need v ≤ 3 := by
          calc ∑ v ∈ B028, ctx.need v ≤ ∑ _v ∈ B028, 3 := sum_le_sum fun v hv => by
                have hvB := (mem_filter.mp hv).1; have hd4 := (mem_filter.mp hv).2
                have hnd := ctx.hneed_def v; rw [if_pos (hB6_subP hvB), if_neg (hB6_ch v hvB).2.1] at hnd
                change ctx.need v = ctx.d2 v - 5 at hnd
                have h12 := ctx.deg12 v; have hdL := (hB6_dL2 v hvB).1; omega
            _ = 3 := by simp [hB028_1]
        omega
      have hF_sum12 : 12 ≤ ∑ f ∈ ctx.F, ctx.need f := by rw [← huP, sum_union hB6_disjF] at hsum_need19; omega
      let Fhi := ctx.F.filter fun f => 4 ≤ ctx.need f
      have hFhi_ge2 : 2 ≤ Fhi.card := by
        by_contra hlt
        have hsp : ∑ f ∈ ctx.F, ctx.need f = ∑ f ∈ Fhi, ctx.need f + ∑ f ∈ ctx.F \ Fhi, ctx.need f :=
          (sum_sdiff (filter_subset _ _)).symm.trans (add_comm _ _)
        have s1 : ∑ f ∈ Fhi, ctx.need f ≤ 5 * Fhi.card := by
          calc ∑ f ∈ Fhi, ctx.need f ≤ ∑ _f ∈ Fhi, 5 := sum_le_sum fun f hf => hnd_le5 f (ctx.hFsub (mem_filter.mp hf).1)
            _ = 5 * Fhi.card := by simp [mul_comm]
        have s2 : ∑ f ∈ ctx.F \ Fhi, ctx.need f ≤ 3 * (ctx.F \ Fhi).card := by
          calc ∑ f ∈ ctx.F \ Fhi, ctx.need f ≤ ∑ _f ∈ ctx.F \ Fhi, 3 := sum_le_sum fun f hf => by
                by_contra h4; exact (mem_sdiff.mp hf).2 (mem_filter.mpr ⟨(mem_sdiff.mp hf).1, by omega⟩)
            _ = 3 * (ctx.F \ Fhi).card := by simp [mul_comm]
        have hcs : Fhi.card + (ctx.F \ Fhi).card = 3 := by
          have hsubF : Fhi ⊆ ctx.F := filter_subset _ _
          rw [card_sdiff_of_subset hsubF, hF_3]; have := card_le_card hsubF; omega
        omega
      have hW0_ge3 : 3 ≤ (ctx.P.filter fun v => ctx.d4 v = 0).card := by
        have hdFB : Disjoint Fhi B028 := disjoint_left.mpr fun v h1 h2 =>
          disjoint_left.mp hB6_disjF (mem_filter.mp h2).1 (mem_filter.mp h1).1
        have hsub0 : Fhi ∪ B028 ⊆ ctx.P.filter fun v => ctx.d4 v = 0 := fun v hv => by
          rcases mem_union.mp hv with hF | hB
          · refine mem_filter.mpr ⟨ctx.hFsub (mem_filter.mp hF).1, ?_⟩
            have hnd := ctx.hneed_def v; rw [if_pos (ctx.hFsub (mem_filter.mp hF).1), if_pos (mem_filter.mp hF).1] at hnd
            change ctx.need v = ctx.d2 v - 6 at hnd
            have h12 := ctx.deg12 v; have := (mem_filter.mp hF).2; omega
          · exact mem_filter.mpr ⟨hB6_subP (mem_filter.mp hB).1, (mem_filter.mp hB).2⟩
        have hc := card_le_card hsub0; rw [card_union_of_disjoint hdFB] at hc; omega
      omega

lemma peel_WL_eq8_K0_T1 (ctx : CtxH1) {U : Finset (Fin 7)} (hP5 : 5 ≤ ctx.P.card)
    (hHpos : 1 ≤ ctx.Heavy.card) (hno : ∀ c ∈ U, ¬ ctx.CanLast U c)
    (hall8 : ∀ c ∈ U, 8 ≤ ctx.W c) (hK0 : ∀ c ∈ ctx.Light, c ∉ U → 7 ≤ ctx.W c)
    {c : Fin 7} (hcUL : c ∈ U ∩ ctx.Light) (hWc8 : ctx.W c = 8) :
    ∀ v ∈ ctx.A c, ctx.Hbonus v c + (if v ∈ ctx.F then 1 else 0) + ctx.saved U v ≤ 1 ∧
      ctx.d2 v + ctx.Hbonus v c ≤ 6 + U.card := by
  have hcU : c ∈ U := (mem_inter.mp hcUL).1
  have hwc4 : ctx.w c ≤ 4 := (mem_filter.mp (mem_inter.mp hcUL).2).2
  have hA_ge4 : 4 ≤ (ctx.A c).card := by dsimp only [W] at hWc8; omega
  have hB6_le := ctx.peel_WL_eq8_K0_noB6 hP5 hHpos hall8 hK0 hcUL hWc8
  have hall_le7 : ∀ v ∈ ctx.A c, ctx.w c + ctx.score U c v ≤ 7 := by
    by_contra hex; push Not at hex
    obtain ⟨v0, hv0A, hv0_8⟩ := hex
    refine hno c hcU (Or.inl fun b => ?_)
    by_cases hbr : (ctx.A c).card ≤ b
    · exact (card_le_card (filter_subset _ _)).trans hbr
    · by_cases hb1 : b = (ctx.A c).card - 1
      · have hsub : (ctx.A c).filter (fun v => ctx.score U c v ≤ b) ⊆ (ctx.A c).erase v0 := fun v hv =>
          mem_erase.mpr ⟨fun h => by subst h; have := (mem_filter.mp hv).2; dsimp only [W] at hWc8; omega, (mem_filter.mp hv).1⟩
        have hc := card_le_card hsub; rw [card_erase_of_mem hv0A] at hc; omega
      · by_cases hb2 : b = (ctx.A c).card - 2
        · have hsub : (ctx.A c).filter (fun v => ctx.score U c v ≤ b) ⊆ (ctx.A c).filter fun v => ctx.w c + ctx.score U c v = 6 :=
            fun v hv => mem_filter.mpr ⟨(mem_filter.mp hv).1, by
              have hms := ctx.master_score hcU (mem_filter.mp hv).1
              have hle := (mem_filter.mp hv).2; dsimp only [W] at hWc8; omega⟩
          exact (card_le_card hsub).trans (by omega)
        · have h0 : ((ctx.A c).filter fun v => ctx.score U c v ≤ b).card = 0 := by
            rw [card_eq_zero, eq_empty_iff_forall_notMem]
            intro v hv; have := ctx.master_score hcU (mem_filter.mp hv).1
            have := (mem_filter.mp hv).2; dsimp only [W] at hWc8; omega
          omega
  intro v hvA
  have h7 := hall_le7 v hvA
  have hms := ctx.master_score hcU hvA
  have hsc := ctx.score_ge_of_Ucard hcU hvA
  exact ⟨by omega, by omega⟩

lemma sum_ALout_le_sum_saved (ctx : CtxH1) (U : Finset (Fin 7)) :
    ∑ o ∈ ctx.Light \ (U ∩ ctx.Light), (ctx.A o).card ≤ ∑ v ∈ ctx.P, ctx.saved U v := by
  have h1 : ∑ o ∈ ctx.Light \ (U ∩ ctx.Light), (ctx.A o).card =
      ∑ v ∈ ctx.P, ((ctx.Light \ (U ∩ ctx.Light)).filter fun o => v ∈ ctx.A o).card := by
    calc ∑ o ∈ ctx.Light \ (U ∩ ctx.Light), (ctx.A o).card
        = ∑ o ∈ ctx.Light \ (U ∩ ctx.Light), ∑ v ∈ ctx.P, if v ∈ ctx.A o then 1 else 0 :=
          sum_congr rfl fun o _ => by
            rw [sum_boole, Nat.cast_id]
            congr 1; ext v; simp only [mem_filter, iff_and_self]; exact fun h => ctx.hAsub o h
      _ = ∑ v ∈ ctx.P, ∑ o ∈ ctx.Light \ (U ∩ ctx.Light), if v ∈ ctx.A o then 1 else 0 := sum_comm
      _ = ∑ v ∈ ctx.P, ((ctx.Light \ (U ∩ ctx.Light)).filter fun o => v ∈ ctx.A o).card :=
          sum_congr rfl fun v _ => by rw [sum_boole, Nat.cast_id]
  rw [h1]
  refine sum_le_sum fun v _ => card_le_card fun o ho => ?_
  have hoS := (mem_filter.mp ho).1
  have hoA := (mem_filter.mp ho).2
  exact mem_filter.mpr ⟨mem_univ o, fun hU => (mem_sdiff.mp hoS).2 (mem_inter.mpr ⟨hU, (mem_sdiff.mp hoS).1⟩), hoA⟩

set_option maxHeartbeats 600000 in
lemma peel_WL_eq8_K0_H1 (ctx : CtxH1) {U : Finset (Fin 7)} (hP5 : 5 ≤ ctx.P.card)
    (hH1 : ctx.Heavy.card = 1) (hno : ∀ c ∈ U, ¬ ctx.CanLast U c)
    (hall8 : ∀ c ∈ U, 8 ≤ ctx.W c) {c0 : Fin 7} (hc0U : c0 ∈ U) (hc0L : c0 ∈ ctx.Light)
    (hW0_8 : ctx.W c0 = 8) (hK0 : ∀ c ∈ ctx.Light, c ∉ U → 7 ≤ ctx.W c) : False := by
  let UL := U ∩ ctx.Light
  let UH := U ∩ ctx.Heavy
  have hHpos : 1 ≤ ctx.Heavy.card := by omega
  have hL6 : ctx.Light.card = 6 := by have := ctx.light_add_heavy; omega
  obtain ⟨hU_split, hsum_all, hsumL_lb, hsumH_lb, _⟩ := ctx.sumW_K0_bounds hall8 hK0
  change UL.card + UH.card = U.card at hU_split
  change 7 * ctx.Light.card + UL.card ≤ ∑ c ∈ ctx.Light, ctx.W c at hsumL_lb
  change 6 * ctx.Heavy.card + 2 * UH.card ≤ ∑ c ∈ ctx.Heavy, ctx.W c at hsumH_lb
  have hsum51 := ctx.sumW_P5 hP5
  have hU_le3 : U.card ≤ 3 := by omega
  have hc0UL : c0 ∈ UL := mem_inter.mpr ⟨hc0U, hc0L⟩
  have hT1 := ctx.peel_WL_eq8_K0_T1 hP5 hHpos hno hall8 hK0 hc0UL hW0_8
  have hA0_ge4 : 4 ≤ (ctx.A c0).card := by have := (mem_filter.mp hc0L).2; dsimp only [W] at hW0_8; omega
  have hHer1 : (ctx.Heavy.erase c0).card = 1 := by
    rw [erase_eq_of_notMem (fun h => by have := (mem_filter.mp h).2; have := (mem_filter.mp hc0L).2; omega), hH1]
  have hd2_Hb_ge8 : ∀ v ∈ ctx.A c0, 8 ≤ ctx.d2 v + ctx.Hbonus v c0 := fun v hv => by
    have hHb := ctx.Hbonus_ge_dL3_sub_heavy (ctx.hAval c0 v hv).1
    have h12 := ctx.deg12 v; have hq := ctx.P_q_le3 (ctx.hAsub c0 hv); omega
  obtain ⟨cH, hcH_eq⟩ := card_eq_one.mp hH1
  have hcH_H : cH ∈ ctx.Heavy := hcH_eq ▸ mem_singleton_self cH
  have hU_ge2 : 2 ≤ U.card := by
    obtain ⟨v0, hv0⟩ := card_pos.mp (by omega : 0 < (ctx.A c0).card)
    have := hd2_Hb_ge8 v0 hv0; have := (hT1 v0 hv0).2; omega
  by_cases hU2 : U.card = 2
  · -- U.card = 2: every v ∈ A c0 has d2 + Hbonus = 8 and Hbonus <= 1 => (1,1,7) with Hbonus = 1, saved = 0, v ∉ F, v ∈ S cH!
    have hA0_ch : ∀ v ∈ ctx.A c0, ctx.d2 v = 7 ∧ ctx.Hbonus v c0 = 1 ∧ ctx.saved U v = 0 ∧ v ∉ ctx.F ∧ v ∈ ctx.S cH := fun v hv => by
      have h8 := hd2_Hb_ge8 v hv
      have h1 := (hT1 v hv).1
      have h2 := (hT1 v hv).2
      have h12 := ctx.deg12 v; have hq := ctx.P_q_le3 (ctx.hAsub c0 hv)
      have hHb := ctx.Hbonus_ge_dL3_sub_heavy (ctx.hAval c0 v hv).1
      have hd2_7 : ctx.d2 v = 7 := by omega
      have hHb1 : ctx.Hbonus v c0 = 1 := by omega
      have hnF : v ∉ ctx.F := fun hF => by rw [if_pos hF] at h1; omega
      have hs0 : ctx.saved U v = 0 := by omega
      have hvSH : v ∈ ctx.S cH := by
        by_contra hnSH
        have hHb2 : ctx.d4 v + ctx.d3 v ≤ ctx.Hbonus v c0 := by
          have hsub : (univ.filter fun c' : Fin 7 => v ∈ ctx.S c') ⊆
              univ.filter fun c' : Fin 7 => c' ≠ c0 ∧ v ∈ ctx.S c' ∧
                (ctx.w c' ≤ 4 ∨ ∃ A : ↑ctx.L3, ctx.c3 A = c' ∧ v ∈ A.1 ∧ ctx.w c0 + A.1.card < ctx.w c') := fun c' hc' => by
            have hvSc' := (mem_filter.mp hc').2
            have hne0 : c' ≠ c0 := fun h => (ctx.hAval c0 v hv).1 (h ▸ hvSc')
            refine mem_filter.mpr ⟨mem_univ c', hne0, hvSc', Or.inl ?_⟩
            rcases ctx.hw_split c' with h4 | h6
            · exact h4
            · exfalso; have hc'H : c' ∈ ctx.Heavy := mem_filter.mpr ⟨mem_univ c', h6⟩
              rw [hcH_eq, mem_singleton] at hc'H; exact hnSH (hc'H ▸ hvSc')
          rw [← ctx.card_S_mem_eq_dL3 v]; exact (card_le_card hsub).trans (ctx.Hbonus_ge_light_and_heavy v c0)
        omega
      exact ⟨hd2_7, hHb1, hs0, hnF, hvSH⟩
    have hUH0 : UH.card = 0 := by
      by_contra hne0
      have hUH1 : UH.card = 1 := by omega
      have hcHU : cH ∈ U := by
        have hsub : UH ⊆ ctx.Heavy := inter_subset_right
        have hEq : UH = ctx.Heavy := eq_of_subset_of_card_le hsub (by omega)
        exact (mem_inter.mp (hEq.symm ▸ hcH_H)).1
      have hUeq : U = {c0, cH} := (eq_of_subset_of_card_le (insert_subset hc0U (singleton_subset_iff.mpr hcHU)) (by
        rw [card_pair (fun h => by have := (mem_filter.mp hc0L).2; have := (mem_filter.mp hcH_H).2; rw [h] at *; omega)]; omega)).symm
      obtain ⟨v0, hv0⟩ := card_pos.mp (by omega : 0 < (ctx.A c0).card)
      have hch := hA0_ch v0 hv0
      have hps := ctx.pastA_add_saved hc0U hv0
      have hnd := ctx.hneed_def v0; rw [if_pos (ctx.hAsub c0 hv0), if_neg hch.2.2.2.1] at hnd
      change ctx.need v0 = ctx.d2 v0 - 5 at hnd
      obtain ⟨c', hc'⟩ := card_pos.mp (by omega : 0 < ctx.pastA U c0 v0)
      have hc'U := (mem_filter.mp hc').1; have hc'ne := (mem_filter.mp hc').2.1; have hv0A' := (mem_filter.mp hc').2.2
      rw [hUeq, mem_insert, mem_singleton] at hc'U
      rcases hc'U with h1 | h2
      · exact hc'ne h1
      · exact (ctx.hAval cH v0 (h2 ▸ hv0A')).1 hch.2.2.2.2
    have hUL2 : UL.card = 2 := by omega
    have hLout4 : (ctx.Light \ UL).card = 4 := by rw [card_sdiff_of_subset inter_subset_right, hL6, hUL2]
    have hAo_sub : ∀ o ∈ ctx.Light \ UL, ctx.A o ⊆ ctx.P \ ctx.A c0 := fun o ho v hv => by
      refine mem_sdiff.mpr ⟨ctx.hAsub o hv, fun hv0 => ?_⟩
      have hoU : o ∉ U := fun hU => (mem_sdiff.mp ho).2 (mem_inter.mpr ⟨hU, (mem_sdiff.mp ho).1⟩)
      have : 1 ≤ ctx.saved U v := card_pos.mpr ⟨o, mem_filter.mpr ⟨mem_univ o, hoU, hv⟩⟩
      have := (hA0_ch v hv0).2.2.1; omega
    obtain ⟨o0, ho0⟩ := card_pos.mp (by omega : 0 < (ctx.Light \ UL).card)
    have ho0L : o0 ∈ ctx.Light := (mem_sdiff.mp ho0).1
    have ho0U : o0 ∉ U := fun hU => (mem_sdiff.mp ho0).2 (mem_inter.mpr ⟨hU, ho0L⟩)
    have hAo0_3 : 3 ≤ (ctx.A o0).card := by
      have hWo := hK0 o0 ho0L ho0U; have := (mem_filter.mp ho0L).2; dsimp only [W] at hWo; omega
    have hP7 : 7 ≤ ctx.P.card := by
      have h1 : 3 ≤ (ctx.P \ ctx.A c0).card := hAo0_3.trans (card_le_card (hAo_sub o0 ho0))
      rw [card_sdiff_of_subset (ctx.hAsub c0)] at h1; omega
    have hsum50 := ctx.sumW_P7 hP7
    have hP7eq : ctx.P.card = 7 := by by_contra hne7; have := ctx.sumW_P8 (by have := ctx.hP_le8; omega); omega
    have hA0_4 : (ctx.A c0).card = 4 := by
      have h1 : 3 ≤ (ctx.P \ ctx.A c0).card := hAo0_3.trans (card_le_card (hAo_sub o0 ho0))
      rw [card_sdiff_of_subset (ctx.hAsub c0)] at h1; omega
    have hsumH6 : ∑ x ∈ ctx.Heavy, ctx.W x = 6 := by omega
    have hwH6 : ctx.w cH = 6 := by
      rw [hcH_eq, sum_singleton] at hsumH6; have := (mem_filter.mp hcH_H).2; dsimp only [W] at hsumH6; omega
    have hsumL44 : ∑ x ∈ ctx.Light, ctx.W x = 44 := by omega
    have hwo4 : ∀ o ∈ ctx.Light \ UL, ctx.w o = 4 := fun o ho => by
      have hoL := (mem_sdiff.mp ho).1
      have hoU : o ∉ U := fun hU => (mem_sdiff.mp ho).2 (mem_inter.mpr ⟨hU, hoL⟩)
      have hWo7 := hK0 o hoL hoU
      have hAo_le3 : (ctx.A o).card ≤ 3 := (card_le_card (hAo_sub o ho)).trans (by rw [card_sdiff_of_subset (ctx.hAsub c0)]; omega)
      have := (mem_filter.mp hoL).2; dsimp only [W] at hWo7; omega
    have hT1_all : ∀ c ∈ UL, ctx.W c = 8 := fun c hc => by
      by_contra hne8
      have hge9 : 9 ≤ ctx.W c := by have := hall8 c (mem_inter.mp hc).1; omega
      have hsp := (add_sum_erase UL ctx.W hc).symm
      have hrest : 8 * (UL.erase c).card ≤ ∑ x ∈ UL.erase c, ctx.W x := by
        calc 8 * (UL.erase c).card = ∑ _x ∈ UL.erase c, 8 := by simp [mul_comm]
          _ ≤ ∑ x ∈ UL.erase c, ctx.W x := sum_le_sum fun x hx => hall8 x (mem_inter.mp (mem_of_mem_erase hx)).1
      rw [card_erase_of_mem hc, hUL2] at hrest
      have hspL : ∑ x ∈ ctx.Light, ctx.W x = ∑ x ∈ UL, ctx.W x + ∑ x ∈ ctx.Light \ UL, ctx.W x :=
        (sum_sdiff inter_subset_right).symm.trans (add_comm _ _)
      have hO : 28 ≤ ∑ x ∈ ctx.Light \ UL, ctx.W x := by
        calc 28 = ∑ _x ∈ ctx.Light \ UL, 7 := by simp [hLout4]
          _ ≤ ∑ x ∈ ctx.Light \ UL, ctx.W x := sum_le_sum fun x hx =>
              hK0 x (mem_sdiff.mp hx).1 (fun hU => (mem_sdiff.mp hx).2 (mem_inter.mpr ⟨hU, (mem_sdiff.mp hx).1⟩))
      omega
    have hwUL4 : ∀ c ∈ UL, ctx.w c = 4 := fun c hc => by
      have hWc8 := hT1_all c hc
      have hTc := ctx.peel_WL_eq8_K0_T1 hP5 hHpos hno hall8 hK0 hc hWc8
      have hAc_sub : ctx.A c ⊆ ctx.A c0 := fun v hv => by
        by_contra hn0
        have hvDiff : v ∈ ctx.P \ ctx.A c0 := mem_sdiff.mpr ⟨ctx.hAsub c hv, hn0⟩
        have hEqo : ∀ o ∈ ctx.Light \ UL, ctx.A o = ctx.P \ ctx.A c0 := fun o ho => by
          have hoL := (mem_sdiff.mp ho).1
          have hoU : o ∉ U := fun hU => (mem_sdiff.mp ho).2 (mem_inter.mpr ⟨hU, hoL⟩)
          have hWo7 := hK0 o hoL hoU; have hw4 := hwo4 o ho
          exact eq_of_subset_of_card_le (hAo_sub o ho) (by rw [card_sdiff_of_subset (ctx.hAsub c0)]; dsimp only [W] at hWo7; omega)
        have hsav4 : 4 ≤ ctx.saved U v := by
          have hsub : ctx.Light \ UL ⊆ univ.filter fun x : Fin 7 => x ∉ U ∧ v ∈ ctx.A x := fun o ho =>
            mem_filter.mpr ⟨mem_univ o, fun hU => (mem_sdiff.mp ho).2 (mem_inter.mpr ⟨hU, (mem_sdiff.mp ho).1⟩), (hEqo o ho).symm ▸ hvDiff⟩
          exact (by omega : 4 ≤ (ctx.Light \ UL).card).trans (card_le_card hsub)
        have := (hTc v hv).1; omega
      have hle4 : (ctx.A c).card ≤ 4 := (card_le_card hAc_sub).trans (by omega)
      have := (mem_filter.mp (mem_inter.mp hc).2).2; dsimp only [W] at hWc8; omega
    have hsum_w30 : ∑ x : Fin 7, ctx.w x = 30 := by
      have huLH : ctx.Light ∪ ctx.Heavy = univ := by
        ext x; simp only [Light, Heavy, mem_union, mem_filter, mem_univ, true_and, iff_true]; exact ctx.hw_split x
      have hdLH : Disjoint ctx.Light ctx.Heavy := disjoint_left.mpr fun x h1 h2 => by
        have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
      have hsp : ∑ x : Fin 7, ctx.w x = ∑ x ∈ ctx.Light, ctx.w x + ∑ x ∈ ctx.Heavy, ctx.w x := by
        conv_lhs => rw [← huLH]; rw [sum_union hdLH]
      have hL24 : ∑ x ∈ ctx.Light, ctx.w x = 24 := by
        have h1 : ∑ x ∈ ctx.Light, ctx.w x = ∑ _x ∈ ctx.Light, 4 := sum_congr rfl fun x hx => by
          by_cases hxU : x ∈ UL; exact hwUL4 x hxU; exact hwo4 x (mem_sdiff.mpr ⟨hx, hxU⟩)
        rw [h1]; simp [hL6]
      rw [hsp, hL24, hcH_eq, sum_singleton, hwH6]
    have hsum_mod : ∑ x : Fin 7, ctx.w x = 20 + 3 * ctx.n3 := by
      have h1 : ∑ x : Fin 7, ctx.w x = 4 * ∑ x : Fin 7, ctx.a x + 3 * ∑ x : Fin 7, ctx.b x := by
        calc ∑ x : Fin 7, ctx.w x = ∑ x : Fin 7, (4 * ctx.a x + 3 * ctx.b x) := sum_congr rfl fun x _ => ctx.hw_ab x
          _ = 4 * ∑ x : Fin 7, ctx.a x + 3 * ∑ x : Fin 7, ctx.b x := by rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      rw [ctx.hsum_a, ctx.hsum_b] at h1; change ∑ x : Fin 7, ctx.w x = 4 * 5 + 3 * ctx.n3 at h1; omega
    omega
  · -- U.card = 3: UH = 0, UL = 3, sumW = 51 tight => P.card <= 6, W cH = 6 (a cH = 0), |Light \ UL| = 3!
    have hU3 : U.card = 3 := by omega
    have hUH0 : UH.card = 0 := by omega
    have hUL3 : UL.card = 3 := by omega
    have hsum51eq : ∑ x : Fin 7, ctx.W x = 51 := by omega
    have hP6 : ctx.P.card ≤ 6 := by by_contra hgt; have := ctx.sumW_P7 (by omega); omega
    have hsumH6 : ∑ x ∈ ctx.Heavy, ctx.W x = 6 := by omega
    have hwH6 : ctx.w cH = 6 := by
      rw [hcH_eq, sum_singleton] at hsumH6; have := (mem_filter.mp hcH_H).2; dsimp only [W] at hsumH6; omega
    have haH0 : ctx.a cH = 0 := by have := ctx.hw_ab cH; omega
    have hd4_sav0 : ∀ v ∈ ctx.A c0, ctx.d4 v = 1 → ctx.saved U v = 0 := fun v hv hd4 => by
      obtain ⟨b, hb⟩ := card_pos.mp (by omega : 0 < ctx.d4 v)
      obtain ⟨hbL, hb4, hvb⟩ := mem_filter.mp hb
      have hbL3 : b ∈ ctx.L3 := mem_filter.mpr ⟨hbL, by omega⟩
      let A : ↑ctx.L3 := ⟨b, hbL3⟩
      have hvSA : v ∈ ctx.S (ctx.c3 A) := by rw [ctx.hS_def]; exact mem_biUnion.mpr ⟨A, mem_filter.mpr ⟨mem_attach _ _, rfl⟩, hvb⟩
      have hneH : ctx.c3 A ≠ cH := fun h => by
        have h1 : 1 ≤ (ctx.L3.attach.filter fun B => ctx.c3 B = cH ∧ B.1.card = 4).card :=
          card_pos.mpr ⟨A, mem_filter.mpr ⟨mem_attach _ _, h, hb4⟩⟩
        rw [(ctx.card_B4_B3_eq_ab cH).1] at h1; omega
      have hcAL : ctx.w (ctx.c3 A) ≤ 4 := by
        rcases ctx.hw_split (ctx.c3 A) with h4 | h6
        · exact h4
        · exfalso; have hH : ctx.c3 A ∈ ctx.Heavy := mem_filter.mpr ⟨mem_univ _, h6⟩
          rw [hcH_eq, mem_singleton] at hH; exact hneH hH
      have hne0 : ctx.c3 A ≠ c0 := fun h => (ctx.hAval c0 v hv).1 (h ▸ hvSA)
      have hHb1 : 1 ≤ ctx.Hbonus v c0 := by
        have h1 : 1 ≤ (univ.filter fun c' : Fin 7 => c' ≠ c0 ∧ v ∈ ctx.S c' ∧
            (ctx.w c' ≤ 4 ∨ ∃ B : ↑ctx.L3, ctx.c3 B = c' ∧ v ∈ B.1 ∧ ctx.w c0 + B.1.card < ctx.w c')).card :=
          card_pos.mpr ⟨ctx.c3 A, mem_filter.mpr ⟨mem_univ _, hne0, hvSA, Or.inl hcAL⟩⟩
        exact h1.trans (ctx.Hbonus_ge_light_and_heavy v c0)
      have := (hT1 v hv).1; omega
    have hLout3 : (ctx.Light \ UL).card = 3 := by rw [card_sdiff_of_subset inter_subset_right, hL6, hUL3]
    have hAL_ge9 : 9 ≤ ∑ o ∈ ctx.Light \ UL, (ctx.A o).card := by
      calc 9 = ∑ _o ∈ ctx.Light \ UL, 3 := by simp [hLout3]
        _ ≤ ∑ o ∈ ctx.Light \ UL, (ctx.A o).card := sum_le_sum fun o ho => by
            have hoL := (mem_sdiff.mp ho).1
            have hoU : o ∉ U := fun hU => (mem_sdiff.mp ho).2 (mem_inter.mpr ⟨hU, hoL⟩)
            have hWo7 := hK0 o hoL hoU; have := (mem_filter.mp hoL).2; dsimp only [W] at hWo7; omega
    have hsav_sum := hAL_ge9.trans (ctx.sum_ALout_le_sum_saved U)
    have hspP : ∑ v ∈ ctx.P, ctx.saved U v = ∑ v ∈ ctx.A c0, ctx.saved U v + ∑ v ∈ ctx.P \ ctx.A c0, ctx.saved U v :=
      (sum_sdiff (ctx.hAsub c0)).symm.trans (add_comm _ _)
    let A0_0 := (ctx.A c0).filter fun v => ctx.d4 v = 0
    have hA0_sav : ∑ v ∈ ctx.A c0, ctx.saved U v ≤ A0_0.card := by
      have hspA : ∑ v ∈ ctx.A c0, ctx.saved U v = ∑ v ∈ A0_0, ctx.saved U v + ∑ v ∈ ctx.A c0 \ A0_0, ctx.saved U v :=
        (sum_sdiff (filter_subset _ _)).symm.trans (add_comm _ _)
      have s0 : ∑ v ∈ A0_0, ctx.saved U v ≤ A0_0.card := by
        calc ∑ v ∈ A0_0, ctx.saved U v ≤ ∑ _v ∈ A0_0, 1 := sum_le_sum fun v hv => by have := (hT1 v (mem_filter.mp hv).1).1; omega
          _ = A0_0.card := by simp
      have s1 : ∑ v ∈ ctx.A c0 \ A0_0, ctx.saved U v = 0 := sum_eq_zero fun v hv => by
        have hvA := (mem_sdiff.mp hv).1
        have hne0 : ctx.d4 v ≠ 0 := fun h0 => (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨hvA, h0⟩)
        have hq := ctx.P_q_le3 (ctx.hAsub c0 hvA)
        exact hd4_sav0 v hvA (by omega)
      omega
    have hA0_leW0 : A0_0.card ≤ (ctx.P.filter fun v => ctx.d4 v = 0).card :=
      card_le_card fun v hv => mem_filter.mpr ⟨ctx.hAsub c0 (mem_filter.mp hv).1, (mem_filter.mp hv).2⟩
    have hAH0 : ctx.A cH = ∅ := by
      rw [hcH_eq, sum_singleton] at hsumH6; rw [← card_eq_zero]; dsimp only [W] at hsumH6; omega
    have hR_sav : ∑ v ∈ ctx.P \ ctx.A c0, ctx.saved U v ≤ 3 * (ctx.P \ ctx.A c0).card := by
      calc ∑ v ∈ ctx.P \ ctx.A c0, ctx.saved U v ≤ ∑ _v ∈ ctx.P \ ctx.A c0, 3 := sum_le_sum fun v _ => by
            have hsub : (univ.filter fun x : Fin 7 => x ∉ U ∧ v ∈ ctx.A x) ⊆ ctx.Light \ UL := fun x hx => by
              have hxU := (mem_filter.mp hx).2.1; have hvAx := (mem_filter.mp hx).2.2
              rcases ctx.hw_split x with h4 | h6
              · exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ x, h4⟩, fun h => hxU (mem_inter.mp h).1⟩
              · exfalso; have hxH : x ∈ ctx.Heavy := mem_filter.mpr ⟨mem_univ x, h6⟩
                rw [hcH_eq, mem_singleton] at hxH; rw [hxH, hAH0] at hvAx; exact notMem_empty v hvAx
            exact (card_le_card hsub).trans (by omega)
        _ = 3 * (ctx.P \ ctx.A c0).card := by simp [mul_comm]
    have hdiff : (ctx.P \ ctx.A c0).card = ctx.P.card - (ctx.A c0).card := card_sdiff_of_subset (ctx.hAsub c0)
    have h2W0 := ctx.two_W0_add_P_le9
    omega

lemma b_pos_of_d4_0_in_H2 (ctx : CtxH1) {cH1 cH2 : Fin 7}
    (hHeq : ctx.Heavy = {cH1, cH2}) {v : Fin 13} (hd4 : ctx.d4 v = 0)
    (hv1 : v ∈ ctx.S cH1) (hv2 : v ∈ ctx.S cH2) : 1 ≤ ctx.b cH1 ∧ 1 ≤ ctx.b cH2 := by
  have h1 : ∀ x : Fin 7, v ∈ ctx.S x → 1 ≤ ctx.b x := fun x hvS => by
    rw [ctx.hS_def] at hvS; obtain ⟨A, hAF, hvA⟩ := mem_biUnion.mp hvS
    have hAc := (mem_filter.mp hAF).2
    have hA3 : A.1.card = 3 := by
      have h3 := (mem_filter.mp A.2).2; have h4 := ctx.hb4 A.1 (mem_filter.mp A.2).1
      by_contra hne3; have h4eq : A.1.card = 4 := by omega
      have : 1 ≤ ctx.d4 v := card_pos.mpr ⟨A.1, mem_filter.mpr ⟨(mem_filter.mp A.2).1, h4eq, hvA⟩⟩; omega
    have h3pos : 1 ≤ (ctx.L3.attach.filter fun B => ctx.c3 B = x ∧ B.1.card = 3).card :=
      card_pos.mpr ⟨A, mem_filter.mpr ⟨mem_attach _ _, hAc, hA3⟩⟩
    rw [(ctx.card_B4_B3_eq_ab x).2] at h3pos; exact h3pos
  exact ⟨h1 cH1 hv1, h1 cH2 hv2⟩

lemma mem_S_H2_of_Hb_eq (ctx : CtxH1) {cH1 cH2 : Fin 7} (hHne : cH1 ≠ cH2)
    (hHeq : ctx.Heavy = {cH1, cH2}) {c : Fin 7} (hcL : c ∈ ctx.Light) {v : Fin 13}
    (hvA : v ∈ ctx.A c) (hHb : ctx.Hbonus v c + 2 ≤ ctx.d4 v + ctx.d3 v) :
    v ∈ ctx.S cH1 ∧ v ∈ ctx.S cH2 := by
  have hLsub : ((univ.filter fun x : Fin 7 => v ∈ ctx.S x) \ ctx.Heavy).card ≤ ctx.Hbonus v c := by
    have hsub : (univ.filter fun x : Fin 7 => v ∈ ctx.S x) \ ctx.Heavy ⊆
        univ.filter fun c' : Fin 7 => c' ≠ c ∧ v ∈ ctx.S c' ∧
          (ctx.w c' ≤ 4 ∨ ∃ A : ↑ctx.L3, ctx.c3 A = c' ∧ v ∈ A.1 ∧ ctx.w c + A.1.card < ctx.w c') := fun x hx => by
      have hvSx := (mem_filter.mp (mem_sdiff.mp hx).1).2
      have hneC : x ≠ c := fun h => (ctx.hAval c v hvA).1 (h ▸ hvSx)
      have hw4 : ctx.w x ≤ 4 := by
        rcases ctx.hw_split x with h4 | h6; exact h4
        exact absurd (mem_filter.mpr ⟨mem_univ x, h6⟩) (mem_sdiff.mp hx).2
      exact mem_filter.mpr ⟨mem_univ x, hneC, hvSx, Or.inl hw4⟩
    exact (card_le_card hsub).trans (ctx.Hbonus_ge_light_and_heavy v c)
  have h1 := card_sdiff_add_card_inter (univ.filter fun x : Fin 7 => v ∈ ctx.S x) ctx.Heavy
  rw [ctx.card_S_mem_eq_dL3 v] at h1
  have hint2 : 2 ≤ ((univ.filter fun x : Fin 7 => v ∈ ctx.S x) ∩ ctx.Heavy).card := by omega
  have hHcard2 : ctx.Heavy.card = 2 := by rw [hHeq, card_pair hHne]
  have hEq : (univ.filter fun x : Fin 7 => v ∈ ctx.S x) ∩ ctx.Heavy = ctx.Heavy :=
    eq_of_subset_of_card_le inter_subset_right (by omega)
  have h1m : cH1 ∈ (univ.filter fun x : Fin 7 => v ∈ ctx.S x) ∩ ctx.Heavy := hEq.symm ▸ (hHeq ▸ mem_insert_self cH1 {cH2})
  have h2m : cH2 ∈ (univ.filter fun x : Fin 7 => v ∈ ctx.S x) ∩ ctx.Heavy := hEq.symm ▸ (hHeq ▸ mem_insert_of_mem (mem_singleton_self cH2))
  exact ⟨(mem_filter.mp (mem_inter.mp h1m).1).2, (mem_filter.mp (mem_inter.mp h2m).1).2⟩

lemma sum_ALout_eq_sum_savedL (ctx : CtxH1) (U : Finset (Fin 7)) :
    ∑ o ∈ ctx.Light \ (U ∩ ctx.Light), (ctx.A o).card =
      ∑ v ∈ ctx.P, ((ctx.Light \ (U ∩ ctx.Light)).filter fun o => v ∈ ctx.A o).card := by
  calc ∑ o ∈ ctx.Light \ (U ∩ ctx.Light), (ctx.A o).card
      = ∑ o ∈ ctx.Light \ (U ∩ ctx.Light), ∑ v ∈ ctx.P, if v ∈ ctx.A o then 1 else 0 :=
        sum_congr rfl fun o _ => by
          rw [sum_boole, Nat.cast_id]
          congr 1; ext v; simp only [mem_filter, iff_and_self]; exact fun h => ctx.hAsub o h
    _ = ∑ v ∈ ctx.P, ∑ o ∈ ctx.Light \ (U ∩ ctx.Light), if v ∈ ctx.A o then 1 else 0 := sum_comm
    _ = ∑ v ∈ ctx.P, ((ctx.Light \ (U ∩ ctx.Light)).filter fun o => v ∈ ctx.A o).card :=
        sum_congr rfl fun v _ => by rw [sum_boole, Nat.cast_id]

lemma savedL_le_saved (ctx : CtxH1) (U : Finset (Fin 7)) (v : Fin 13) :
    ((ctx.Light \ (U ∩ ctx.Light)).filter fun o => v ∈ ctx.A o).card ≤ ctx.saved U v :=
  card_le_card fun o ho =>
    mem_filter.mpr ⟨mem_univ o,
      fun hU => (mem_sdiff.mp (mem_filter.mp ho).1).2 (mem_inter.mpr ⟨hU, (mem_sdiff.mp (mem_filter.mp ho).1).1⟩),
      (mem_filter.mp ho).2⟩

set_option maxHeartbeats 800000 in
lemma peel_WL_eq8_K0_H2_U1 (ctx : CtxH1) {U : Finset (Fin 7)} (hP5 : 5 ≤ ctx.P.card)
    (hH2 : ctx.Heavy.card = 2) (hU1 : U.card = 1) (hno : ∀ c ∈ U, ¬ ctx.CanLast U c)
    (hall8 : ∀ c ∈ U, 8 ≤ ctx.W c) {c0 : Fin 7} (hc0U : c0 ∈ U) (hc0L : c0 ∈ ctx.Light)
    (hW0_8 : ctx.W c0 = 8) (hK0 : ∀ c ∈ ctx.Light, c ∉ U → 7 ≤ ctx.W c) : False := by
  let UL := U ∩ ctx.Light
  have hHpos : 1 ≤ ctx.Heavy.card := by omega
  have hL5 : ctx.Light.card = 5 := by have := ctx.light_add_heavy; omega
  have hUeq : U = {c0} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hc0U) (by simp [hU1])).symm
  have hc0UL : c0 ∈ UL := mem_inter.mpr ⟨hc0U, hc0L⟩
  have hUL1 : UL.card = 1 := by
    have : UL = {c0} := by ext x; simp only [UL, hUeq, mem_inter, mem_singleton]; exact ⟨fun h => h.1, fun h => ⟨h, h ▸ hc0L⟩⟩
    rw [this, card_singleton]
  have hT1 := ctx.peel_WL_eq8_K0_T1 hP5 hHpos hno hall8 hK0 hc0UL hW0_8
  have hwc0_4 : ctx.w c0 ≤ 4 := (mem_filter.mp hc0L).2
  have hwc0_3 : 3 ≤ ctx.w c0 := ctx.hw_ge3 c0
  have hpast0 : ∀ v ∈ ctx.A c0, ctx.pastA U c0 v = 0 := fun v _ => by
    rw [pastA, card_eq_zero, eq_empty_iff_forall_notMem]
    intro x hx; have hxU := (mem_filter.mp hx).1; rw [hUeq, mem_singleton] at hxU; exact (mem_filter.mp hx).2.1 hxU
  have hex036 : ∃ v0 ∈ ctx.A c0, ctx.d4 v0 = 0 ∧ ctx.d3 v0 = 3 := by
    by_contra hall; push Not at hall
    have hdL_le2 : ∀ v ∈ ctx.A c0, (ctx.L.filter fun b => 3 ≤ b.card ∧ v ∈ b).card ≤ 2 := fun v hv => by
      rw [ctx.dL3_eq v]; have hq := ctx.P_q_le3 (ctx.hAsub c0 hv); have := hall v hv; omega
    have hav_ge : ∀ v ∈ ctx.A c0, 7 - ctx.w c0 + ctx.loss U c0 v ≤ ctx.avail v c0 := fun v hv => by
      have hdL := hdL_le2 v hv; rw [ctx.dL3_eq v] at hdL
      have h12 := ctx.deg12 v; have hq := ctx.P_q_le3 (ctx.hAsub c0 hv); have hd2_7 : 7 ≤ ctx.d2 v := by omega
      have hps := ctx.pastA_add_saved hc0U hv; have hp0 := hpast0 v hv
      have hnd := ctx.hneed_def v; rw [if_pos (ctx.hAsub c0 hv)] at hnd
      change ctx.need v = if v ∈ ctx.F then ctx.d2 v - 6 else ctx.d2 v - 5 at hnd
      have hms := ctx.master_score hc0U hv; dsimp only [score] at hms
      rw [ctx.loss_eq_pastA, hp0] at hms ⊢
      split_ifs at hnd hms <;> omega
    by_cases hw4 : ctx.w c0 = 4
    · have hA4 : (ctx.A c0).card = 4 := by dsimp only [W] at hW0_8; omega
      refine hno c0 hc0U (Or.inr (Or.inr (Or.inl ⟨hwc0_4, hA4, hdL_le2, fun v hv => by have := hav_ge v hv; omega, ?_, ?_⟩)))
      · have hEq : (ctx.A c0).filter (fun v => 3 + ctx.loss U c0 v ≤ ctx.avail v c0) = ctx.A c0 :=
          filter_true_of_mem fun v hv => by have := hav_ge v hv; omega
        rw [hEq, hA4]; omega
      · have hEq : (ctx.A c0).filter (fun v => ctx.pastA U c0 v = 0) = ctx.A c0 := filter_true_of_mem hpast0
        rw [hEq, hA4]; omega
    · have hw3 : ctx.w c0 = 3 := by omega
      have hA5 : (ctx.A c0).card = 5 := by dsimp only [W] at hW0_8; omega
      exact hno c0 hc0U (Or.inr (Or.inr (Or.inr ⟨hw3, hA5, hdL_le2, fun v hv => by have := hav_ge v hv; omega, hpast0⟩)))
  obtain ⟨v0, hv0A, hv0_d4, hv0_d3⟩ := hex036
  obtain ⟨cH1, cH2, hHne, hHeq⟩ := card_eq_two.mp hH2
  have hcH1_H : cH1 ∈ ctx.Heavy := hHeq ▸ mem_insert_self cH1 {cH2}
  have hcH2_H : cH2 ∈ ctx.Heavy := hHeq ▸ mem_insert_of_mem (mem_singleton_self cH2)
  have hwH1_le8 : ctx.w cH1 ≤ 8 := by by_contra hgt; have : ctx.Heavy.card = 1 := ctx.h9_H1 cH1 (by omega); omega
  have hwH2_le8 : ctx.w cH2 ≤ 8 := by by_contra hgt; have : ctx.Heavy.card = 1 := ctx.h9_H1 cH2 (by omega); omega
  have hwH1_ge6 : 6 ≤ ctx.w cH1 := (mem_filter.mp hcH1_H).2
  have hwH2_ge6 : 6 ≤ ctx.w cH2 := (mem_filter.mp hcH2_H).2
  have hv0_SH := ctx.mem_S_H2_of_Hb_eq hHne hHeq hc0L hv0A (by have := (hT1 v0 hv0A).1; omega)
  have hbpos := ctx.b_pos_of_d4_0_in_H2 hHeq hv0_d4 hv0_SH.1 hv0_SH.2
  have hwH1_le7 : ctx.w cH1 ≤ 7 := by have := ctx.hw_ab cH1; omega
  have hwH2_le7 : ctx.w cH2 ≤ 7 := by have := ctx.hw_ab cH2; omega
  have hmul2 := ab_cross_le2 (ctx.hw_ab cH1) (ctx.hw_ab cH2) hwH1_ge6 hwH1_le8 hwH2_ge6 hwH2_le8 (Or.inl ⟨hwH1_le7, hwH2_le7⟩)
  let B036 := (ctx.A c0).filter fun v => ctx.d4 v = 0
  let B117 := (ctx.A c0).filter fun v => ctx.d4 v = 1
  have huB : B036 ∪ B117 = ctx.A c0 := by
    ext v; simp only [B036, B117, mem_union, mem_filter]; constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hv; have := ctx.P_q_le3 (ctx.hAsub c0 hv)
      by_cases h0 : ctx.d4 v = 0; exact Or.inl ⟨hv, h0⟩; exact Or.inr ⟨hv, by omega⟩
  have hdB : Disjoint B036 B117 := disjoint_left.mpr fun v h0 h1 => by
    have := (mem_filter.mp h0).2; have := (mem_filter.mp h1).2; omega
  have hBcard : B036.card + B117.card = (ctx.A c0).card := by rw [← card_union_of_disjoint hdB, huB]
  have hB117_le2 : B117.card ≤ 2 := by
    have hle : B117.card ≤ ctx.a cH1 * ctx.b cH2 + ctx.a cH2 * ctx.b cH1 := by
      refine ctx.card_117_sub_H2_le hHne fun v hv => ?_
      have hvA := (mem_filter.mp hv).1; have hd4 := (mem_filter.mp hv).2
      have h12 := ctx.deg12 v; have hq := ctx.P_q_le3 (ctx.hAsub c0 hvA)
      have ht := hT1 v hvA
      have hd3 : ctx.d3 v = 1 := by omega
      have hH0 : ctx.Hbonus v c0 = 0 := by omega
      refine ⟨hd4, hd3, fun x hx => ?_⟩
      rcases ctx.hw_split x with h4 | h6
      · exfalso; by_cases hxc : x = c0
        · exact (ctx.hAval c0 v hvA).1 (hxc ▸ hx)
        · exact ctx.notMem_S_light_of_H0 hH0 hxc h4 hx
      · have hxH : x ∈ ctx.Heavy := mem_filter.mpr ⟨mem_univ x, h6⟩
        rw [hHeq, mem_insert, mem_singleton] at hxH; exact hxH
    omega
  have hA0_ge4 : 4 ≤ (ctx.A c0).card := by dsimp only [W] at hW0_8; omega
  have hB036_ge2 : 2 ≤ B036.card := by omega
  have hW0_ge2 : 2 ≤ (ctx.P.filter fun v => ctx.d4 v = 0).card :=
    hB036_ge2.trans (card_le_card fun v hv => mem_filter.mpr ⟨ctx.hAsub c0 (mem_filter.mp hv).1, (mem_filter.mp hv).2⟩)
  have h2W0 := ctx.two_W0_add_P_le9
  have hP5eq : ctx.P.card = 5 := by omega
  have hB036_sav0 : ∀ v ∈ B036, ctx.saved U v = 0 := fun v hv => by
    have hvA := (mem_filter.mp hv).1; have hd4 := (mem_filter.mp hv).2
    have h12 := ctx.deg12 v; have hq := ctx.P_q_le3 (ctx.hAsub c0 hvA)
    have ht := hT1 v hvA
    have hd3_3 : ctx.d3 v = 3 := by omega
    have hHer : (ctx.Heavy.erase c0).card = 2 := by
      rw [erase_eq_of_notMem (fun h => by have := (mem_filter.mp h).2; omega), hH2]
    have hHb := ctx.Hbonus_ge_dL3_sub_heavy (ctx.hAval c0 v hvA).1; omega
  have hB036_subP : B036 ⊆ ctx.P := (filter_subset _ _).trans (ctx.hAsub c0)
  have hAo_sub : ∀ o ∈ ctx.Light \ UL, ctx.A o ⊆ ctx.P \ B036 := fun o ho v hv =>
    mem_sdiff.mpr ⟨ctx.hAsub o hv, fun hvB => by
      have hoU : o ∉ U := fun hU => (mem_sdiff.mp ho).2 (mem_inter.mpr ⟨hU, (mem_sdiff.mp ho).1⟩)
      have : 1 ≤ ctx.saved U v := card_pos.mpr ⟨o, mem_filter.mpr ⟨mem_univ o, hoU, hv⟩⟩
      have := hB036_sav0 v hvB; omega⟩
  have hLout4 : (ctx.Light \ UL).card = 4 := by rw [card_sdiff_of_subset inter_subset_right, hL5, hUL1]
  have hB036_eq2 : B036.card = 2 := by
    obtain ⟨o0, ho0⟩ := card_pos.mp (by omega : 0 < (ctx.Light \ UL).card)
    have ho0L := (mem_sdiff.mp ho0).1
    have ho0U : o0 ∉ U := fun hU => (mem_sdiff.mp ho0).2 (mem_inter.mpr ⟨hU, ho0L⟩)
    have hAo3 : 3 ≤ (ctx.A o0).card := by have hWo := hK0 o0 ho0L ho0U; have := (mem_filter.mp ho0L).2; dsimp only [W] at hWo; omega
    have hc := hAo3.trans (card_le_card (hAo_sub o0 ho0)); rw [card_sdiff_of_subset hB036_subP] at hc; omega
  have hB117_eq2 : B117.card = 2 := by omega
  obtain ⟨v1, hv1⟩ := card_pos.mp (by omega : 0 < B117.card)
  have hv1A := (mem_filter.mp hv1).1
  have hv1_diff : v1 ∈ ctx.P \ B036 := mem_sdiff.mpr ⟨ctx.hAsub c0 hv1A, fun h0 => disjoint_left.mp hdB h0 hv1⟩
  have hsav4 : 4 ≤ ctx.saved U v1 := by
    have hsub : ctx.Light \ UL ⊆ univ.filter fun x : Fin 7 => x ∉ U ∧ v1 ∈ ctx.A x := fun o ho => by
      have hoL := (mem_sdiff.mp ho).1
      have hoU : o ∉ U := fun hU => (mem_sdiff.mp ho).2 (mem_inter.mpr ⟨hU, hoL⟩)
      have hAo3 : 3 ≤ (ctx.A o).card := by have hWo := hK0 o hoL hoU; have := (mem_filter.mp hoL).2; dsimp only [W] at hWo; omega
      have hEq : ctx.A o = ctx.P \ B036 := eq_of_subset_of_card_le (hAo_sub o ho) (by rw [card_sdiff_of_subset hB036_subP]; omega)
      exact mem_filter.mpr ⟨mem_univ o, hoU, hEq.symm ▸ hv1_diff⟩
    exact (by omega : 4 ≤ (ctx.Light \ UL).card).trans (card_le_card hsub)
  have := (hT1 v1 hv1A).1; omega

set_option maxHeartbeats 1200000 in
lemma peel_WL_eq8_K0_H2_U2 (ctx : CtxH1) {U : Finset (Fin 7)} (hP5 : 5 ≤ ctx.P.card)
    (hH2 : ctx.Heavy.card = 2) (hU2 : U.card = 2) (hno : ∀ c ∈ U, ¬ ctx.CanLast U c)
    (hall8 : ∀ c ∈ U, 8 ≤ ctx.W c) {c0 : Fin 7} (hc0U : c0 ∈ U) (hc0L : c0 ∈ ctx.Light)
    (hW0_8 : ctx.W c0 = 8) (hK0 : ∀ c ∈ ctx.Light, c ∉ U → 7 ≤ ctx.W c) : False := by
  let UL := U ∩ ctx.Light
  let UH := U ∩ ctx.Heavy
  have hHpos : 1 ≤ ctx.Heavy.card := by omega
  have hL5 : ctx.Light.card = 5 := by have := ctx.light_add_heavy; omega
  have hP4 : 4 ≤ ctx.P.card := by omega
  obtain ⟨hU_split, hsum_all, hsumL_lb, hsumH_lb, hsumH_w⟩ := ctx.sumW_K0_bounds hall8 hK0
  change UL.card + UH.card = U.card at hU_split
  change 7 * ctx.Light.card + UL.card ≤ ∑ c ∈ ctx.Light, ctx.W c at hsumL_lb
  change 6 * ctx.Heavy.card + 2 * UH.card ≤ ∑ c ∈ ctx.Heavy, ctx.W c at hsumH_lb
  have hsum51 := ctx.sumW_P5 hP5
  have hsum32 := ctx.sum_w_eq_32_of_H2 hH2
  have huLH : ctx.Light ∪ ctx.Heavy = univ := by
    ext x; simp only [Light, Heavy, mem_union, mem_filter, mem_univ, true_and, iff_true]; exact ctx.hw_split x
  have hdLH : Disjoint ctx.Light ctx.Heavy := disjoint_left.mpr fun x h1 h2 => by
    have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  obtain ⟨cH1, cH2, hHne, hHeq⟩ := card_eq_two.mp hH2
  have hcH1_H : cH1 ∈ ctx.Heavy := hHeq ▸ mem_insert_self cH1 {cH2}
  have hcH2_H : cH2 ∈ ctx.Heavy := hHeq ▸ mem_insert_of_mem (mem_singleton_self cH2)
  have hsumH_w_eq : ∑ x ∈ ctx.Heavy, ctx.w x = ctx.w cH1 + ctx.w cH2 := by rw [hHeq, sum_pair hHne]
  have hwH1_le8 : ctx.w cH1 ≤ 8 := by by_contra hgt; have : ctx.Heavy.card = 1 := ctx.h9_H1 cH1 (by omega); omega
  have hwH2_le8 : ctx.w cH2 ≤ 8 := by by_contra hgt; have : ctx.Heavy.card = 1 := ctx.h9_H1 cH2 (by omega); omega
  have hwH1_ge6 : 6 ≤ ctx.w cH1 := (mem_filter.mp hcH1_H).2
  have hwH2_ge6 : 6 ≤ ctx.w cH2 := (mem_filter.mp hcH2_H).2
  have hsumLw : ∑ x ∈ ctx.Light, ctx.w x = 32 - (ctx.w cH1 + ctx.w cH2) := by
    have hsp : ∑ x : Fin 7, ctx.w x = ∑ x ∈ ctx.Light, ctx.w x + ∑ x ∈ ctx.Heavy, ctx.w x := by
      conv_lhs => rw [← huLH]; rw [sum_union hdLH]
    omega
  have hc0UL : c0 ∈ UL := mem_inter.mpr ⟨hc0U, hc0L⟩
  have hT1_0 := ctx.peel_WL_eq8_K0_T1 hP5 hHpos hno hall8 hK0 hc0UL hW0_8
  have hA0_ge4 : 4 ≤ (ctx.A c0).card := by have := (mem_filter.mp hc0L).2; dsimp only [W] at hW0_8; omega
  have h2W0 := ctx.two_W0_add_P_le9
  have hHer0 : (ctx.Heavy.erase c0).card = 2 := by
    rw [erase_eq_of_notMem (fun h => by have := (mem_filter.mp h).2; have := (mem_filter.mp hc0L).2; omega), hH2]
  by_cases hUH1 : UH.card = 1
  · -- Subcase A: UH = 1, UL = 1! U = {c0, cH}, cH ∈ Heavy, cH' ∈ Heavy \ U!
    have hUL1 : UL.card = 1 := by omega
    have hLout4 : (ctx.Light \ UL).card = 4 := by rw [card_sdiff_of_subset inter_subset_right, hL5, hUL1]
    obtain ⟨cH, hcHUH⟩ := card_pos.mp (by omega : 0 < UH.card)
    have hcHU : cH ∈ U := (mem_inter.mp hcHUH).1
    have hcHH : cH ∈ ctx.Heavy := (mem_inter.mp hcHUH).2
    have hne_0H : c0 ≠ cH := fun h => by have := (mem_filter.mp hc0L).2; have := (mem_filter.mp hcHH).2; rw [h] at *; omega
    have hUeq : U = {c0, cH} := (eq_of_subset_of_card_le (insert_subset hc0U (singleton_subset_iff.mpr hcHU)) (by rw [card_pair hne_0H]; omega)).symm
    let cHo := if cH = cH1 then cH2 else cH1
    have hHeq' : ctx.Heavy = {cH, cHo} := by
      rw [hHeq]; rw [hHeq, mem_insert, mem_singleton] at hcHH
      rcases hcHH with rfl | rfl
      · simp [cHo]
      · simp [cHo, hHne.symm]; exact pair_comm cH1 cH
    have hHne' : cH ≠ cHo := by
      dsimp only [cHo]; rw [hHeq, mem_insert, mem_singleton] at hcHH
      rcases hcHH with rfl | rfl
      · simp [hHne]
      · simp [hHne.symm]
    have hcHoH : cHo ∈ ctx.Heavy := hHeq' ▸ mem_insert_of_mem (mem_singleton_self cHo)
    have hW_cH : 8 ≤ ctx.W cH := hall8 cH hcHU
    have hsumH_eq' : ∑ x ∈ ctx.Heavy, ctx.W x = ctx.W cH + ctx.W cHo := by rw [hHeq', sum_pair hHne']
    have hW_cHo_ge : ctx.w cHo ≤ ctx.W cHo := by dsimp only [W]; omega
    have hwcHo_ge6 : 6 ≤ ctx.w cHo := (mem_filter.mp hcHoH).2
    have hwcHo_le7 : ctx.w cHo ≤ 7 := by omega
    have hP_le7 : ctx.P.card ≤ 7 := by by_contra hgt; have := ctx.sumW_P8 (by have := ctx.hP_le8; omega); omega
    have hwcH_le8 : ctx.w cH ≤ 8 := by by_contra hgt; have : ctx.Heavy.card = 1 := ctx.h9_H1 cH (by omega); omega
    have hwcH_ge6 : 6 ≤ ctx.w cH := (mem_filter.mp hcHH).2
    have hpast_iff : ∀ v ∈ ctx.A c0, ctx.pastA U c0 v = if v ∈ ctx.A cH then 1 else 0 := fun v _ => by
      by_cases hvH : v ∈ ctx.A cH
      · rw [if_pos hvH]; have hEq : U.filter (fun x => x ≠ c0 ∧ v ∈ ctx.A x) = {cH} := by
          ext x; simp only [hUeq, mem_filter, mem_insert, mem_singleton]
          constructor
          · rintro ⟨rfl | rfl, hne, _⟩; exact absurd rfl hne; rfl
          · rintro rfl; exact ⟨Or.inr rfl, hne_0H.symm, hvH⟩
        rw [pastA, hEq, card_singleton]
      · rw [if_neg hvH]; rw [pastA, card_eq_zero, eq_empty_iff_forall_notMem]
        intro x hx; have hxU := (mem_filter.mp hx).1; rw [hUeq, mem_insert, mem_singleton] at hxU
        rcases hxU with rfl | rfl; exact (mem_filter.mp hx).2.1 rfl; exact hvH (mem_filter.mp hx).2.2
    have hA0_d2_le7 : ∀ v ∈ ctx.A c0, ctx.d2 v ≤ 7 := fun v hv => by
      have ht := hT1_0 v hv; have h12 := ctx.deg12 v; have hq := ctx.P_q_le3 (ctx.hAsub c0 hv)
      have hHb := ctx.Hbonus_ge_dL3_sub_heavy (ctx.hAval c0 v hv).1
      by_contra hgt
      have hd2_8 : ctx.d2 v = 8 := by omega
      have hd4_0 : ctx.d4 v = 0 := by omega
      have hd3_2 : ctx.d3 v = 2 := by omega
      have hHb0 : ctx.Hbonus v c0 = 0 := by omega
      have hvSH := (ctx.mem_S_H2_of_Hb_eq hHne' hHeq' hc0L hv (by omega)).1
      have hvnAH : v ∉ ctx.A cH := fun h => (ctx.hAval cH v h).1 hvSH
      have hp0 : ctx.pastA U c0 v = 0 := by rw [hpast_iff v hv, if_neg hvnAH]
      have hps := ctx.pastA_add_saved hc0U hv
      have hnd := ctx.hneed_def v; rw [if_pos (ctx.hAsub c0 hv)] at hnd
      change ctx.need v = if v ∈ ctx.F then ctx.d2 v - 6 else ctx.d2 v - 5 at hnd
      split_ifs at hnd ht <;> omega
    let B036 := (ctx.A c0).filter fun v => ctx.d4 v = 0
    let B117_0 := (ctx.A c0).filter fun v => ctx.d4 v = 1 ∧ ctx.Hbonus v c0 = 0
    let B117_H := (ctx.A c0).filter fun v => ctx.d4 v = 1 ∧ ctx.Hbonus v c0 = 1
    have hB_part : B036.card + B117_0.card + B117_H.card = (ctx.A c0).card := by
      have hu : B036 ∪ (B117_0 ∪ B117_H) = ctx.A c0 := by
        ext v; simp only [B036, B117_0, B117_H, mem_union, mem_filter]; constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro hv; have hq := ctx.P_q_le3 (ctx.hAsub c0 hv); have ht := hT1_0 v hv
          by_cases h0 : ctx.d4 v = 0
          · exact Or.inl ⟨hv, h0⟩
          · by_cases hb0 : ctx.Hbonus v c0 = 0
            · exact Or.inr (Or.inl ⟨hv, by omega, hb0⟩)
            · exact Or.inr (Or.inr ⟨hv, by omega, by omega⟩)
      have hd1 : Disjoint B036 (B117_0 ∪ B117_H) := disjoint_left.mpr fun v h0 h1 => by
        have := (mem_filter.mp h0).2; rcases mem_union.mp h1 with ha | hb
        · have := (mem_filter.mp ha).2.1; omega
        · have := (mem_filter.mp hb).2.1; omega
      have hd2 : Disjoint B117_0 B117_H := disjoint_left.mpr fun v ha hb => by
        have := (mem_filter.mp ha).2.2; have := (mem_filter.mp hb).2.2; omega
      rw [← hu, card_union_of_disjoint hd1, card_union_of_disjoint hd2]; omega
    have hB036_ch : ∀ v ∈ B036, ctx.d3 v = 3 ∧ ctx.Hbonus v c0 = 1 ∧ ctx.saved U v = 0 ∧ v ∉ ctx.F ∧ v ∈ ctx.S cH ∧ v ∈ ctx.S cHo := fun v hv => by
      have hvA := (mem_filter.mp hv).1; have hd4 := (mem_filter.mp hv).2
      have h12 := ctx.deg12 v; have hd7 := hA0_d2_le7 v hvA; have ht := hT1_0 v hvA
      have hHb := ctx.Hbonus_ge_dL3_sub_heavy (ctx.hAval c0 v hvA).1
      have hd3_3 : ctx.d3 v = 3 := by omega
      have hHb1 : ctx.Hbonus v c0 = 1 := by omega
      have hnF : v ∉ ctx.F := fun hF => by rw [if_pos hF] at ht; omega
      have hs0 : ctx.saved U v = 0 := by omega
      have hSH := ctx.mem_S_H2_of_Hb_eq hHne' hHeq' hc0L hvA (by omega)
      exact ⟨hd3_3, hHb1, hs0, hnF, hSH.1, hSH.2⟩
    have hB117_H_ch : ∀ v ∈ B117_H, v ∈ ctx.A cH ∧ ctx.saved U v = 0 ∧ v ∉ ctx.F := fun v hv => by
      have hvA := (mem_filter.mp hv).1; have hd4 := (mem_filter.mp hv).2.1; have hHb1 := (mem_filter.mp hv).2.2
      have ht := hT1_0 v hvA; have hnF : v ∉ ctx.F := fun hF => by rw [if_pos hF] at ht; omega
      have hs0 : ctx.saved U v = 0 := by omega
      have h12 := ctx.deg12 v; have hd7 := hA0_d2_le7 v hvA
      have hnd := ctx.hneed_def v; rw [if_pos (ctx.hAsub c0 hvA), if_neg hnF] at hnd
      change ctx.need v = ctx.d2 v - 5 at hnd
      have hps := ctx.pastA_add_saved hc0U hvA
      have hp1 : ctx.pastA U c0 v = 1 := by omega
      have hvAH : v ∈ ctx.A cH := by rw [hpast_iff v hvA] at hp1; split_ifs at hp1 with h; exact h
      exact ⟨hvAH, hs0, hnF⟩
    have hB117_0_le : B117_0.card ≤ ctx.a cH * ctx.b cHo + ctx.a cHo * ctx.b cH := by
      refine ctx.card_117_sub_H2_le hHne' fun v hv => ?_
      have hvA := (mem_filter.mp hv).1; have hd4 := (mem_filter.mp hv).2.1; have hHb0 := (mem_filter.mp hv).2.2
      have h12 := ctx.deg12 v; have hq := ctx.P_q_le3 (ctx.hAsub c0 hvA); have hd7 := hA0_d2_le7 v hvA
      refine ⟨hd4, by omega, fun x hx => ?_⟩
      rcases ctx.hw_split x with h4 | h6
      · exfalso; by_cases hxc : x = c0
        · exact (ctx.hAval c0 v hvA).1 (hxc ▸ hx)
        · exact ctx.notMem_S_light_of_H0 hHb0 hxc h4 hx
      · have hxH : x ∈ ctx.Heavy := mem_filter.mpr ⟨mem_univ x, h6⟩
        rw [hHeq', mem_insert, mem_singleton] at hxH; exact hxH
    have hB117_H_le : B117_H.card ≤ (ctx.A cH).card := card_le_card fun v hv => (hB117_H_ch v hv).1
    have hB117_0_p0 : ∀ v ∈ B117_0, ctx.pastA U c0 v = 0 := fun v hv => by
      have hvA := (mem_filter.mp hv).1; have hd4 := (mem_filter.mp hv).2.1; have hHb0 := (mem_filter.mp hv).2.2
      have h12 := ctx.deg12 v; have hd7 := hA0_d2_le7 v hvA
      have hvSH := (ctx.mem_S_H2_of_Hb_eq hHne' hHeq' hc0L hvA (by omega)).1
      rw [hpast_iff v hvA, if_neg (fun h => (ctx.hAval cH v h).1 hvSH)]
    have hSL : ∀ v, ((ctx.Light \ UL).filter fun o => v ∈ ctx.A o).card ≤ ctx.saved U v := fun v => ctx.savedL_le_saved U v
    have hAL_eq : ∑ o ∈ ctx.Light \ UL, (ctx.A o).card = ∑ v ∈ ctx.P, ((ctx.Light \ UL).filter fun o => v ∈ ctx.A o).card := ctx.sum_ALout_eq_sum_savedL U
    have hAL_le : ∑ o ∈ ctx.Light \ UL, (ctx.A o).card ≤ B117_0.card + 4 * (ctx.P.card - (ctx.A c0).card) := by
      rw [hAL_eq]
      have hspP : ∑ v ∈ ctx.P, ((ctx.Light \ UL).filter fun o => v ∈ ctx.A o).card =
          ∑ v ∈ ctx.A c0, ((ctx.Light \ UL).filter fun o => v ∈ ctx.A o).card +
          ∑ v ∈ ctx.P \ ctx.A c0, ((ctx.Light \ UL).filter fun o => v ∈ ctx.A o).card :=
        (sum_sdiff (ctx.hAsub c0)).symm.trans (add_comm _ _)
      have sA : ∑ v ∈ ctx.A c0, ((ctx.Light \ UL).filter fun o => v ∈ ctx.A o).card ≤ B117_0.card := by
        have hspA : ∑ v ∈ ctx.A c0, ((ctx.Light \ UL).filter fun o => v ∈ ctx.A o).card =
            ∑ v ∈ B117_0, ((ctx.Light \ UL).filter fun o => v ∈ ctx.A o).card +
            ∑ v ∈ ctx.A c0 \ B117_0, ((ctx.Light \ UL).filter fun o => v ∈ ctx.A o).card :=
          (sum_sdiff (filter_subset _ _)).symm.trans (add_comm _ _)
        have s0 : ∑ v ∈ B117_0, ((ctx.Light \ UL).filter fun o => v ∈ ctx.A o).card ≤ B117_0.card := by
          calc ∑ v ∈ B117_0, ((ctx.Light \ UL).filter fun o => v ∈ ctx.A o).card
              ≤ ∑ _v ∈ B117_0, 1 := sum_le_sum fun v hv => by
                  have h1 := hSL v; have h2 := (hT1_0 v (mem_filter.mp hv).1).1; omega
            _ = B117_0.card := by simp
        have s1 : ∑ v ∈ ctx.A c0 \ B117_0, ((ctx.Light \ UL).filter fun o => v ∈ ctx.A o).card = 0 := sum_eq_zero fun v hv => by
          have hvA := (mem_sdiff.mp hv).1; have hnot := (mem_sdiff.mp hv).2
          have h1 := hSL v; have hq := ctx.P_q_le3 (ctx.hAsub c0 hvA); have ht := hT1_0 v hvA
          by_cases h0 : ctx.d4 v = 0
          · have := (hB036_ch v (mem_filter.mpr ⟨hvA, h0⟩)).2.2.1; omega
          · have hHb1 : ctx.Hbonus v c0 = 1 := by
              by_contra hne1; exact hnot (mem_filter.mpr ⟨hvA, by omega, by omega⟩)
            have := (hB117_H_ch v (mem_filter.mpr ⟨hvA, by omega, hHb1⟩)).2.1; omega
        omega
      have sR : ∑ v ∈ ctx.P \ ctx.A c0, ((ctx.Light \ UL).filter fun o => v ∈ ctx.A o).card ≤ 4 * (ctx.P \ ctx.A c0).card := by
        calc ∑ v ∈ ctx.P \ ctx.A c0, ((ctx.Light \ UL).filter fun o => v ∈ ctx.A o).card
            ≤ ∑ _v ∈ ctx.P \ ctx.A c0, 4 := sum_le_sum fun v _ => (card_le_card (filter_subset _ _)).trans (by omega)
          _ = 4 * (ctx.P \ ctx.A c0).card := by simp [mul_comm]
      rw [card_sdiff_of_subset (ctx.hAsub c0)] at sR; omega
    have hAL_ge12 : 12 ≤ ∑ o ∈ ctx.Light \ UL, (ctx.A o).card := by
      calc 12 = ∑ _o ∈ ctx.Light \ UL, 3 := by simp [hLout4]
        _ ≤ ∑ o ∈ ctx.Light \ UL, (ctx.A o).card := sum_le_sum fun o ho => by
            have hoL := (mem_sdiff.mp ho).1
            have hoU : o ∉ U := fun hU => (mem_sdiff.mp ho).2 (mem_inter.mpr ⟨hU, hoL⟩)
            have hWo7 := hK0 o hoL hoU; have := (mem_filter.mp hoL).2; dsimp only [W] at hWo7; omega
    by_cases hB0_pos : 1 ≤ B036.card
    · -- B036 >= 1 => b cH >= 1 and b cHo >= 1 => w cH <= 7, w cHo <= 7 => |B117_0| <= 2!
      obtain ⟨v0, hv0⟩ := card_pos.mp hB0_pos
      have hch0 := hB036_ch v0 hv0
      have hbpos := ctx.b_pos_of_d4_0_in_H2 hHeq' (mem_filter.mp hv0).2 hch0.2.2.2.2.1 hch0.2.2.2.2.2
      have hwcH_le7 : ctx.w cH ≤ 7 := by have := ctx.hw_ab cH; omega
      have hmul2 := ab_cross_le2 (ctx.hw_ab cH) (ctx.hw_ab cHo) hwcH_ge6 hwcH_le8 hwcHo_ge6 (by omega) (Or.inl ⟨hwcH_le7, hwcHo_le7⟩)
      have hP7eq : ctx.P.card = 7 := by omega
      have hA0_4 : (ctx.A c0).card = 4 := by omega
      have hwc0_4 : ctx.w c0 = 4 := by dsimp only [W] at hW0_8; omega
      have hsum50 := ctx.sumW_P7 (by omega)
      have hW_cH_8 : ctx.W cH = 8 := by omega
      have hwcHo_6 : ctx.w cHo = 6 := by omega
      have haHo_0 : ctx.a cHo = 0 := by have := ctx.hw_ab cHo; omega
      have hW0_le1 : (ctx.P.filter fun v => ctx.d4 v = 0).card ≤ 1 := by omega
      have hB0_leW0 : B036.card ≤ (ctx.P.filter fun v => ctx.d4 v = 0).card :=
        card_le_card fun v hv => mem_filter.mpr ⟨ctx.hAsub c0 (mem_filter.mp hv).1, (mem_filter.mp hv).2⟩
      have hB0_eq1 : B036.card = 1 := by omega
      have hwcH_7 : ctx.w cH = 7 := by
        by_contra hne7
        have hw6 : ctx.w cH = 6 := by omega
        have haH0 : ctx.a cH = 0 := by have := ctx.hw_ab cH; omega
        rw [haH0, haHo_0] at hB117_0_le; simp only [zero_mul, mul_zero, add_zero, Nat.le_zero] at hB117_0_le
        have hAH_le2 : (ctx.A cH).card ≤ 2 := by dsimp only [W] at hW_cH_8; omega
        omega
      have hAH_1 : (ctx.A cH).card = 1 := by dsimp only [W] at hW_cH_8; omega
      have hsum_need18 : ∑ v ∈ ctx.P, ctx.need v = 18 := by
        have := ctx.sumW_eq_need; have hn3_4 : ctx.n3 = 4 := by have := ctx.heavy_le; have : ctx.n3 ≤ 4 := ctx.hn3_hi; omega
        omega
      have hP0_eq : ctx.P.filter (fun v => ctx.d4 v = 0) = B036 :=
        eq_of_subset_of_card_le (fun v hv => by
          by_contra hnot; exact absurd (by
            have hsub : insert v B036 ⊆ ctx.P.filter fun x => ctx.d4 x = 0 :=
              insert_subset hv fun x hx => mem_filter.mpr ⟨ctx.hAsub c0 (mem_filter.mp hx).1, (mem_filter.mp hx).2⟩
            have hc := card_le_card hsub; rw [card_insert_of_notMem hnot] at hc; exact hc) (by omega)) (by omega)
      have hsum_add : ∑ v ∈ ctx.P, (ctx.need v + if v ∈ ctx.F then 1 else 0) = 18 + ctx.F.card := by
        rw [sum_add_distrib, hsum_need18, sum_boole, Nat.cast_id]
        congr 2; ext v; simp only [mem_filter, and_iff_right_iff_imp]; exact fun h => ctx.hFsub h
      have hspP : ∑ v ∈ ctx.P, (ctx.need v + if v ∈ ctx.F then 1 else 0) =
          ∑ v ∈ ctx.A c0, (ctx.need v + if v ∈ ctx.F then 1 else 0) +
          ∑ v ∈ ctx.P \ ctx.A c0, (ctx.need v + if v ∈ ctx.F then 1 else 0) :=
        (sum_sdiff (ctx.hAsub c0)).symm.trans (add_comm _ _)
      have sA : ∑ v ∈ ctx.A c0, (ctx.need v + if v ∈ ctx.F then 1 else 0) ≤ 7 := by
        have hspA : ∑ v ∈ ctx.A c0, (ctx.need v + if v ∈ ctx.F then 1 else 0) =
            ∑ v ∈ B036, (ctx.need v + if v ∈ ctx.F then 1 else 0) +
            ∑ v ∈ ctx.A c0 \ B036, (ctx.need v + if v ∈ ctx.F then 1 else 0) :=
          (sum_sdiff (filter_subset _ _)).symm.trans (add_comm _ _)
        have s0 : ∑ v ∈ B036, (ctx.need v + if v ∈ ctx.F then 1 else 0) ≤ 1 := by
          calc ∑ v ∈ B036, (ctx.need v + if v ∈ ctx.F then 1 else 0) ≤ ∑ _v ∈ B036, 1 := sum_le_sum fun v hv => by
                have hvA := (mem_filter.mp hv).1; have hch := hB036_ch v hv
                have hnd := ctx.hneed_def v; rw [if_pos (ctx.hAsub c0 hvA), if_neg hch.2.2.2.1] at hnd
                change ctx.need v = ctx.d2 v - 5 at hnd
                have h12 := ctx.deg12 v; have hd4 := (mem_filter.mp hv).2; rw [if_neg hch.2.2.2.1]; omega
            _ = 1 := by simp [hB0_eq1]
        have s1 : ∑ v ∈ ctx.A c0 \ B036, (ctx.need v + if v ∈ ctx.F then 1 else 0) ≤ 2 * (ctx.A c0 \ B036).card := by
          calc ∑ v ∈ ctx.A c0 \ B036, (ctx.need v + if v ∈ ctx.F then 1 else 0) ≤ ∑ _v ∈ ctx.A c0 \ B036, 2 := sum_le_sum fun v hv => by
                have hvA := (mem_sdiff.mp hv).1; have hd7 := hA0_d2_le7 v hvA
                have hnd := ctx.hneed_def v; rw [if_pos (ctx.hAsub c0 hvA)] at hnd
                change ctx.need v = if v ∈ ctx.F then ctx.d2 v - 6 else ctx.d2 v - 5 at hnd
                split_ifs at hnd ⊢ <;> omega
            _ = 2 * (ctx.A c0 \ B036).card := by simp [mul_comm]
        have hB0_sub : B036 ⊆ ctx.A c0 := filter_subset _ _
        rw [card_sdiff_of_subset hB0_sub] at s1; omega
      have sR : ∑ v ∈ ctx.P \ ctx.A c0, (ctx.need v + if v ∈ ctx.F then 1 else 0) ≤ 4 * (ctx.P \ ctx.A c0).card := by
        calc ∑ v ∈ ctx.P \ ctx.A c0, (ctx.need v + if v ∈ ctx.F then 1 else 0) ≤ ∑ _v ∈ ctx.P \ ctx.A c0, 4 := sum_le_sum fun v hv => by
              have hvP := (mem_sdiff.mp hv).1; have hvnA := (mem_sdiff.mp hv).2
              have hd4_1 : ctx.d4 v = 1 := by
                have hq := ctx.P_q_le3 hvP; by_contra hne1
                have hv0' : v ∈ B036 := hP0_eq ▸ mem_filter.mpr ⟨hvP, by omega⟩
                exact hvnA (mem_filter.mp hv0').1
              have h12 := ctx.deg12 v
              have hnd := ctx.hneed_def v; rw [if_pos hvP] at hnd
              change ctx.need v = if v ∈ ctx.F then ctx.d2 v - 6 else ctx.d2 v - 5 at hnd
              split_ifs at hnd ⊢ <;> omega
          _ = 4 * (ctx.P \ ctx.A c0).card := by simp [mul_comm]
      rw [card_sdiff_of_subset (ctx.hAsub c0)] at sR
      have hF2 := ctx.hF_ge2 hP4; omega
    · -- B036 = ∅! Every v ∈ A c0 has d4 = 1, d3 = 1, d2 = 7 (so d4+d3 = 2 <= 2 AND w c0 + score >= 7!)
      have hB0_0 : B036.card = 0 := by omega
      have hA0_117 : ∀ v ∈ ctx.A c0, ctx.d4 v = 1 ∧ ctx.d3 v = 1 ∧ ctx.d2 v = 7 ∧ 7 - ctx.w c0 + ctx.loss U c0 v ≤ ctx.avail v c0 := fun v hv => by
        have hq := ctx.P_q_le3 (ctx.hAsub c0 hv); have h12 := ctx.deg12 v; have hd7 := hA0_d2_le7 v hv
        have hd4_1 : ctx.d4 v = 1 := by
          by_contra hne1; have : 1 ≤ B036.card := card_pos.mpr ⟨v, mem_filter.mpr ⟨hv, by omega⟩⟩; omega
        have hms := ctx.master_score hc0U hv; dsimp only [score] at hms
        have hge7 : 7 ≤ ctx.w c0 + (ctx.avail v c0 - ctx.loss U c0 v) := by
          by_cases hb0 : ctx.Hbonus v c0 = 0
          · have hp0 := hB117_0_p0 v (mem_filter.mpr ⟨hv, hd4_1, hb0⟩)
            have hps := ctx.pastA_add_saved hc0U hv
            have hnd := ctx.hneed_def v; rw [if_pos (ctx.hAsub c0 hv)] at hnd
            change ctx.need v = if v ∈ ctx.F then ctx.d2 v - 6 else ctx.d2 v - 5 at hnd
            split_ifs at hnd hms <;> omega
          · omega
        refine ⟨hd4_1, by omega, by omega, ?_⟩
        have hloss_le : ctx.loss U c0 v ≤ ctx.avail v c0 := by
          have := ctx.avail_light_ge2 (ctx.hAsub c0 hv) (mem_filter.mp hc0L).2 (ctx.hAval c0 v hv).1
          rw [ctx.loss_eq_pastA, hpast_iff v hv]; split_ifs <;> omega
        omega
      by_cases hwc0_4 : ctx.w c0 = 4
      · -- w c0 = 4, |A c0| = 4! If B117_H.card <= 1, tutte_r4 peels c0! So B117_H.card >= 2 => |A cH| >= 2 => w cH = 6 (a cH = 0)!
        have hA0_4 : (ctx.A c0).card = 4 := by dsimp only [W] at hW0_8; omega
        have hBH_ge2 : 2 ≤ B117_H.card := by
          by_contra hlt
          have h3p0 : 3 ≤ ((ctx.A c0).filter fun v => ctx.pastA U c0 v = 0).card := by
            have hsub : B117_0 ⊆ (ctx.A c0).filter fun v => ctx.pastA U c0 v = 0 := fun v hv =>
              mem_filter.mpr ⟨(mem_filter.mp hv).1, hB117_0_p0 v hv⟩
            exact (by omega : 3 ≤ B117_0.card).trans (card_le_card hsub)
          refine hno c0 hc0U (Or.inr (Or.inr (Or.inl ⟨(mem_filter.mp hc0L).2, hA0_4,
            fun v hv => by rw [ctx.dL3_eq v]; have := hA0_117 v hv; omega,
            fun v hv => by have := (hA0_117 v hv).2.2.2; omega, ?_, h3p0⟩)))
          have hEq : (ctx.A c0).filter (fun v => 3 + ctx.loss U c0 v ≤ ctx.avail v c0) = ctx.A c0 :=
            filter_true_of_mem fun v hv => by have := (hA0_117 v hv).2.2.2; omega
          rw [hEq, hA0_4]; omega
        have hP7eq : ctx.P.card = 7 := by omega
        have hsum50 := ctx.sumW_P7 (by omega)
        have hW_cH_8 : ctx.W cH = 8 := by omega
        have hwcH_6 : ctx.w cH = 6 := by dsimp only [W] at hW_cH_8; omega
        have hwcHo_6 : ctx.w cHo = 6 := by omega
        have haH0 : ctx.a cH = 0 := by have := ctx.hw_ab cH; omega
        have haHo0 : ctx.a cHo = 0 := by have := ctx.hw_ab cHo; omega
        rw [haH0, haHo0] at hB117_0_le; simp only [zero_mul, mul_zero, add_zero, Nat.le_zero] at hB117_0_le
        have hAH_le2 : (ctx.A cH).card ≤ 2 := by dsimp only [W] at hW_cH_8; omega
        omega
      · -- w c0 = 3, |A c0| = 5! If B117_H = 0, tutte_r5 peels c0! So B117_H >= 1 => |A cH| >= 1 => w cH <= 7 (if P=7) or P <= 6!
        have hwc0_3 : ctx.w c0 = 3 := by have := ctx.hw_ge3 c0; have := (mem_filter.mp hc0L).2; omega
        have hA0_5 : (ctx.A c0).card = 5 := by dsimp only [W] at hW0_8; omega
        have hBH_pos : 1 ≤ B117_H.card := by
          by_contra h0
          have hall_p0 : ∀ v ∈ ctx.A c0, ctx.pastA U c0 v = 0 := fun v hv => by
            have h117 := hA0_117 v hv; have ht := hT1_0 v hv
            by_cases hb0 : ctx.Hbonus v c0 = 0
            · exact hB117_0_p0 v (mem_filter.mpr ⟨hv, h117.1, hb0⟩)
            · exfalso; have : 1 ≤ B117_H.card := card_pos.mpr ⟨v, mem_filter.mpr ⟨hv, h117.1, by omega⟩⟩; omega
          exact hno c0 hc0U (Or.inr (Or.inr (Or.inr ⟨hwc0_3, hA0_5,
            fun v hv => by rw [ctx.dL3_eq v]; have := hA0_117 v hv; omega,
            fun v hv => by have := (hA0_117 v hv).2.2.2; omega, hall_p0⟩)))
        have hP7eq : ctx.P.card = 7 := by
          by_contra hne7; have hP6 : ctx.P.card ≤ 6 := by omega
          omega
        have hsum50 := ctx.sumW_P7 (by omega)
        have hW_cH_8 : ctx.W cH = 8 := by omega
        have hwcH_le7 : ctx.w cH ≤ 7 := by dsimp only [W] at hW_cH_8; omega
        have hwcHo_6 : ctx.w cHo = 6 := by omega
        have hmul2 := ab_cross_le2 (ctx.hw_ab cH) (ctx.hw_ab cHo) hwcH_ge6 hwcH_le8 hwcHo_ge6 (by omega) (Or.inl ⟨hwcH_le7, by omega⟩)
        omega
  · -- Subcase B: UH = 0, UL = 2! U = {c0, c1} ⊆ Light, |Light \ UL| = 3!
    have hUL_ge1 : 1 ≤ UL.card := card_pos.mpr ⟨c0, hc0UL⟩
    have hUH0 : UH.card = 0 := by omega
    have hSL : ∀ v, ((ctx.Light \ UL).filter fun o => v ∈ ctx.A o).card ≤ ctx.saved U v := fun v => ctx.savedL_le_saved U v
    have hAL_eq : ∑ o ∈ ctx.Light \ UL, (ctx.A o).card = ∑ v ∈ ctx.P, ((ctx.Light \ UL).filter fun o => v ∈ ctx.A o).card := ctx.sum_ALout_eq_sum_savedL U
    have hUL2 : UL.card = 2 := by omega
    have hLout3 : (ctx.Light \ UL).card = 3 := by rw [card_sdiff_of_subset inter_subset_right, hL5, hUL2]
    obtain ⟨c1, hc1U, hc1ne⟩ := exists_mem_ne (by omega : 1 < U.card) c0
    have hUeq : U = {c0, c1} := (eq_of_subset_of_card_le (insert_subset hc0U (singleton_subset_iff.mpr hc1U)) (by rw [card_pair hc1ne.symm]; omega)).symm
    have hc1L : c1 ∈ ctx.Light := by
      have hUL_eq : UL = U := eq_of_subset_of_card_le inter_subset_left (by omega)
      exact (mem_inter.mp (hUL_eq.symm ▸ hc1U)).2
    have hc1UL : c1 ∈ UL := mem_inter.mpr ⟨hc1U, hc1L⟩
    have hwc0_4 : ctx.w c0 ≤ 4 := (mem_filter.mp hc0L).2
    have hwc1_4 : ctx.w c1 ≤ 4 := (mem_filter.mp hc1L).2
    have hHw_le14 : ctx.w cH1 + ctx.w cH2 ≤ 14 := by omega
    have hW1_8 : ctx.W c1 = 8 := by
      by_contra hne8
      have hW1_ge9 : 9 ≤ ctx.W c1 := by have := hall8 c1 hc1U; omega
      have hA1_ge5 : 5 ≤ (ctx.A c1).card := by dsimp only [W] at hW1_ge9; omega
      have hsumL_ge38 : 38 ≤ ∑ x ∈ ctx.Light, ctx.W x := by
        have hsub : UL ⊆ ctx.Light := inter_subset_right
        have hsp : ∑ x ∈ ctx.Light, ctx.W x = ∑ x ∈ UL, ctx.W x + ∑ x ∈ ctx.Light \ UL, ctx.W x :=
          (sum_sdiff hsub).symm.trans (add_comm _ _)
        have hUL_eq : UL = {c0, c1} := by
          ext x; simp only [UL, hUeq, mem_inter, mem_insert, mem_singleton]
          exact ⟨fun h => h.1, fun h => ⟨h, by rcases h with rfl | rfl; exact hc0L; exact hc1L⟩⟩
        have hU17 : 17 ≤ ∑ x ∈ UL, ctx.W x := by rw [hUL_eq, sum_pair hc1ne.symm]; omega
        have hO21 : 21 ≤ ∑ x ∈ ctx.Light \ UL, ctx.W x := by
          calc 21 = ∑ _x ∈ ctx.Light \ UL, 7 := by simp [hLout3]
            _ ≤ ∑ x ∈ ctx.Light \ UL, ctx.W x := sum_le_sum fun x hx =>
                hK0 x (mem_sdiff.mp hx).1 (fun hU => (mem_sdiff.mp hx).2 (mem_inter.mpr ⟨hU, (mem_sdiff.mp hx).1⟩))
        omega
      have hHw_le13 : ctx.w cH1 + ctx.w cH2 ≤ 13 := by omega
      have hP_le7 : ctx.P.card ≤ 7 := by by_contra hgt; have := ctx.sumW_P8 (by have := ctx.hP_le8; omega); omega
      by_cases hP7eq : ctx.P.card = 7
      · have hsum50 := ctx.sumW_P7 (by omega)
        have hHw12 : ∑ x ∈ ctx.Heavy, ctx.w x = 12 := by omega
        have h66 := ctx.profile_66_facts hH2 hHw12
        have hWo7 : ∀ o ∈ ctx.Light \ UL, ctx.W o = 7 := fun o ho => by
          by_contra hne7
          have hge8 : 8 ≤ ctx.W o := by
            have := hK0 o (mem_sdiff.mp ho).1 (fun hU => (mem_sdiff.mp ho).2 (mem_inter.mpr ⟨hU, (mem_sdiff.mp ho).1⟩)); omega
          have hsp := (add_sum_erase (ctx.Light \ UL) ctx.W ho).symm
          have her : ((ctx.Light \ UL).erase o).card = 2 := by rw [card_erase_of_mem ho, hLout3]
          have hrest : 14 ≤ ∑ x ∈ (ctx.Light \ UL).erase o, ctx.W x := by
            calc 14 = ∑ _x ∈ (ctx.Light \ UL).erase o, 7 := by simp [her]
              _ ≤ ∑ x ∈ (ctx.Light \ UL).erase o, ctx.W x := sum_le_sum fun x hx =>
                  hK0 x (mem_sdiff.mp (mem_of_mem_erase hx)).1 (fun hU => (mem_sdiff.mp (mem_of_mem_erase hx)).2 (mem_inter.mpr ⟨hU, (mem_sdiff.mp (mem_of_mem_erase hx)).1⟩))
          have hUL_eq : UL = {c0, c1} := by
            ext x; simp only [UL, hUeq, mem_inter, mem_insert, mem_singleton]
            exact ⟨fun h => h.1, fun h => ⟨h, by rcases h with rfl | rfl; exact hc0L; exact hc1L⟩⟩
          have hU17 : 17 ≤ ∑ x ∈ UL, ctx.W x := by rw [hUL_eq, sum_pair hc1ne.symm]; omega
          have hspL : ∑ x ∈ ctx.Light, ctx.W x = ∑ x ∈ UL, ctx.W x + ∑ x ∈ ctx.Light \ UL, ctx.W x :=
            (sum_sdiff inter_subset_right).symm.trans (add_comm _ _)
          omega
        have hint_ge2 : 2 ≤ (ctx.A c0 ∩ ctx.A c1).card := by
          have hu := card_le_card (union_subset (ctx.hAsub c0) (ctx.hAsub c1))
          have := card_union_add_card_inter (ctx.A c0) (ctx.A c1); omega
        have hex_v1 : ∃ v ∈ ctx.A c0 ∩ ctx.A c1, ctx.d4 v = 1 := by
          by_contra hall; push Not at hall
          have hsub : ctx.A c0 ∩ ctx.A c1 ⊆ ctx.P.filter fun v => ctx.d4 v = 0 := fun v hv => by
            have hvP := ctx.hAsub c0 (mem_inter.mp hv).1; have hq := ctx.P_q_le3 hvP; have := hall v hv
            exact mem_filter.mpr ⟨hvP, by omega⟩
          have := hint_ge2.trans (card_le_card hsub); omega
        obtain ⟨v, hvI, hvd4⟩ := hex_v1
        have hv0 := (mem_inter.mp hvI).1; have hv1 := (mem_inter.mp hvI).2
        have hHb1 : 1 ≤ ctx.Hbonus v c0 := by
          obtain ⟨b, hb⟩ := card_pos.mp (by omega : 0 < ctx.d4 v)
          obtain ⟨hbL, hb4, hvb⟩ := mem_filter.mp hb
          let A : ↑ctx.L3 := ⟨b, mem_filter.mpr ⟨hbL, by omega⟩⟩
          have hvSA : v ∈ ctx.S (ctx.c3 A) := by rw [ctx.hS_def]; exact mem_biUnion.mpr ⟨A, mem_filter.mpr ⟨mem_attach _ _, rfl⟩, hvb⟩
          have hcL' : ctx.w (ctx.c3 A) ≤ 4 := by
            rcases ctx.hw_split (ctx.c3 A) with h4 | h6; exact h4
            exfalso; have ha0 := (h66.1 (ctx.c3 A) (mem_filter.mpr ⟨mem_univ _, h6⟩)).2
            have h1 : 1 ≤ (ctx.L3.attach.filter fun B => ctx.c3 B = ctx.c3 A ∧ B.1.card = 4).card :=
              card_pos.mpr ⟨A, mem_filter.mpr ⟨mem_attach _ _, rfl, hb4⟩⟩
            rw [(ctx.card_B4_B3_eq_ab (ctx.c3 A)).1] at h1; omega
          have hne0 : ctx.c3 A ≠ c0 := fun h => (ctx.hAval c0 v hv0).1 (h ▸ hvSA)
          have h1 : 1 ≤ (univ.filter fun c' : Fin 7 => c' ≠ c0 ∧ v ∈ ctx.S c' ∧
              (ctx.w c' ≤ 4 ∨ ∃ B : ↑ctx.L3, ctx.c3 B = c' ∧ v ∈ B.1 ∧ ctx.w c0 + B.1.card < ctx.w c')).card :=
            card_pos.mpr ⟨ctx.c3 A, mem_filter.mpr ⟨mem_univ _, hne0, hvSA, Or.inl hcL'⟩⟩
          exact h1.trans (ctx.Hbonus_ge_light_and_heavy v c0)
        have hsav0 : ctx.saved U v = 0 := by have := (hT1_0 v hv0).1; omega
        have hvSo : ∀ o ∈ ctx.Light \ UL, v ∈ ctx.S o := fun o ho => by
          by_contra hnS
          have hoL := (mem_sdiff.mp ho).1
          have hoU : o ∉ U := fun hU => (mem_sdiff.mp ho).2 (mem_inter.mpr ⟨hU, hoL⟩)
          have hvnA : v ∉ ctx.A o := fun hA => by
            have : 1 ≤ ctx.saved U v := card_pos.mpr ⟨o, mem_filter.mpr ⟨mem_univ o, hoU, hA⟩⟩; omega
          have hav := ctx.avail_light_ge2 (ctx.hAsub c1 hv1) (mem_filter.mp hoL).2 hnS
          have hm := ctx.move1 hv1 hnS hvnA (by omega); have := hWo7 o ho; omega
        have hdL3 : 3 ≤ ctx.d4 v + ctx.d3 v := by
          rw [← ctx.card_S_mem_eq_dL3 v]
          exact (by omega : 3 ≤ (ctx.Light \ UL).card).trans (card_le_card fun o ho => mem_filter.mpr ⟨mem_univ o, hvSo o ho⟩)
        have hq := ctx.P_q_le3 (ctx.hAsub c0 hv0); omega
      · -- P.card <= 6! Count sum_{Light \ UL} |A o| <= (W0 + |A c0 \ A c1|) + 3 * (P.card - |A c0|)!
        have hP6 : ctx.P.card ≤ 6 := by omega
        have hAL_ge9 : 9 ≤ ∑ o ∈ ctx.Light \ UL, (ctx.A o).card := by
          calc 9 = ∑ _o ∈ ctx.Light \ UL, 3 := by simp [hLout3]
            _ ≤ ∑ o ∈ ctx.Light \ UL, (ctx.A o).card := sum_le_sum fun o ho => by
                have hoL := (mem_sdiff.mp ho).1
                have hoU : o ∉ U := fun hU => (mem_sdiff.mp ho).2 (mem_inter.mpr ⟨hU, hoL⟩)
                have hWo7 := hK0 o hoL hoU; have := (mem_filter.mp hoL).2; dsimp only [W] at hWo7; omega
        rw [hAL_eq] at hAL_ge9
        have hspP : ∑ v ∈ ctx.P, ((ctx.Light \ UL).filter fun o => v ∈ ctx.A o).card =
            ∑ v ∈ ctx.A c0, ((ctx.Light \ UL).filter fun o => v ∈ ctx.A o).card +
            ∑ v ∈ ctx.P \ ctx.A c0, ((ctx.Light \ UL).filter fun o => v ∈ ctx.A o).card :=
          (sum_sdiff (ctx.hAsub c0)).symm.trans (add_comm _ _)
        let Skeep := (ctx.A c0).filter fun v => ctx.d4 v = 0 ∨ v ∉ ctx.A c1
        have sA : ∑ v ∈ ctx.A c0, ((ctx.Light \ UL).filter fun o => v ∈ ctx.A o).card ≤ Skeep.card := by
          have hspA : ∑ v ∈ ctx.A c0, ((ctx.Light \ UL).filter fun o => v ∈ ctx.A o).card =
              ∑ v ∈ Skeep, ((ctx.Light \ UL).filter fun o => v ∈ ctx.A o).card +
              ∑ v ∈ ctx.A c0 \ Skeep, ((ctx.Light \ UL).filter fun o => v ∈ ctx.A o).card :=
            (sum_sdiff (filter_subset _ _)).symm.trans (add_comm _ _)
          have s0 : ∑ v ∈ Skeep, ((ctx.Light \ UL).filter fun o => v ∈ ctx.A o).card ≤ Skeep.card := by
            calc ∑ v ∈ Skeep, ((ctx.Light \ UL).filter fun o => v ∈ ctx.A o).card
                ≤ ∑ _v ∈ Skeep, 1 := sum_le_sum fun v hv => by
                    have h1 := hSL v; have h2 := (hT1_0 v (mem_filter.mp hv).1).1; omega
              _ = Skeep.card := by simp
          have s1 : ∑ v ∈ ctx.A c0 \ Skeep, ((ctx.Light \ UL).filter fun o => v ∈ ctx.A o).card = 0 := sum_eq_zero fun v hv => by
            have hv0 := (mem_sdiff.mp hv).1; have hnot := (mem_sdiff.mp hv).2
            have hq := ctx.P_q_le3 (ctx.hAsub c0 hv0)
            have hd4_1 : ctx.d4 v = 1 := by
              by_contra hne1; exact hnot (mem_filter.mpr ⟨hv0, Or.inl (by omega)⟩)
            have hv1 : v ∈ ctx.A c1 := by by_contra hn1; exact hnot (mem_filter.mpr ⟨hv0, Or.inr hn1⟩)
            have hd2_7 : ctx.d2 v = 7 := by have h12 := ctx.deg12 v; have ht := hT1_0 v hv0; omega
            have hnd := ctx.hneed_def v; rw [if_pos (ctx.hAsub c0 hv0)] at hnd
            change ctx.need v = if v ∈ ctx.F then ctx.d2 v - 6 else ctx.d2 v - 5 at hnd
            have hps := ctx.pastA_add_saved hc0U hv0
            have hp1 : 1 ≤ ctx.pastA U c0 v := card_pos.mpr ⟨c1, mem_filter.mpr ⟨hc1U, hc1ne, hv1⟩⟩
            have h1 := hSL v; split_ifs at hnd <;> omega
          omega
        have hSkeep_le : Skeep.card ≤ (ctx.P.filter fun v => ctx.d4 v = 0).card + (ctx.A c0 \ ctx.A c1).card := by
          have hsub : Skeep ⊆ (ctx.P.filter fun v => ctx.d4 v = 0) ∪ (ctx.A c0 \ ctx.A c1) := fun v hv => by
            rcases (mem_filter.mp hv).2 with h0 | hn1
            · exact mem_union_left _ (mem_filter.mpr ⟨ctx.hAsub c0 (mem_filter.mp hv).1, h0⟩)
            · exact mem_union_right _ (mem_sdiff.mpr ⟨(mem_filter.mp hv).1, hn1⟩)
          exact (card_le_card hsub).trans (card_union_le _ _)
        have hdiff_le : (ctx.A c0 \ ctx.A c1).card + (ctx.A c1).card ≤ ctx.P.card := by
          have hsub : (ctx.A c0 \ ctx.A c1) ∪ ctx.A c1 ⊆ ctx.P := union_subset ((sdiff_subset).trans (ctx.hAsub c0)) (ctx.hAsub c1)
          have hd : Disjoint (ctx.A c0 \ ctx.A c1) (ctx.A c1) := sdiff_disjoint
          have hc := card_le_card hsub; rw [card_union_of_disjoint hd] at hc; exact hc
        have sR : ∑ v ∈ ctx.P \ ctx.A c0, ((ctx.Light \ UL).filter fun o => v ∈ ctx.A o).card ≤ 3 * (ctx.P \ ctx.A c0).card := by
          calc ∑ v ∈ ctx.P \ ctx.A c0, ((ctx.Light \ UL).filter fun o => v ∈ ctx.A o).card
              ≤ ∑ _v ∈ ctx.P \ ctx.A c0, 3 := sum_le_sum fun v _ => (card_le_card (filter_subset _ _)).trans (by omega)
            _ = 3 * (ctx.P \ ctx.A c0).card := by simp [mul_comm]
        rw [card_sdiff_of_subset (ctx.hAsub c0)] at sR; omega
    have hT1_1 := ctx.peel_WL_eq8_K0_T1 hP5 hHpos hno hall8 hK0 hc1UL hW1_8
    have hA1_ge4 : 4 ≤ (ctx.A c1).card := by dsimp only [W] at hW1_8; omega
    let U2 := ctx.A c0 ∪ ctx.A c1
    let I := ctx.A c0 ∩ ctx.A c1
    let D := (ctx.A c0 \ ctx.A c1) ∪ (ctx.A c1 \ ctx.A c0)
    have hU2_sub : U2 ⊆ ctx.P := union_subset (ctx.hAsub c0) (ctx.hAsub c1)
    have hUI_eq : U2.card + I.card = (ctx.A c0).card + (ctx.A c1).card := card_union_add_card_inter (ctx.A c0) (ctx.A c1)
    have hDI_eq : D.card + I.card = U2.card := by
      have hu : D ∪ I = U2 := by ext v; simp only [D, I, U2, mem_union, mem_sdiff, mem_inter]; tauto
      have hd : Disjoint D I := disjoint_left.mpr fun v hD hI => by
        simp only [D, I, mem_union, mem_sdiff, mem_inter] at hD hI; tauto
      rw [← card_union_of_disjoint hd, hu]
    let I0 := I.filter fun v => ctx.d4 v = 0
    let D1 := D.filter fun v => ctx.d4 v = 1
    have hD1_le : D1.card ≤ ctx.a cH1 * ctx.b cH2 + ctx.a cH2 * ctx.b cH1 := by
      refine ctx.card_117_sub_H2_le hHne fun v hv => ?_
      have hvD := (mem_filter.mp hv).1; have hd4 := (mem_filter.mp hv).2
      have h12 := ctx.deg12 v
      have hch : ∀ {c c' : Fin 7}, c ∈ UL → ctx.W c = 8 → c ≠ c' → c' ∈ U →
          v ∈ ctx.A c → v ∉ ctx.A c' →
          (∀ u ∈ ctx.A c, ctx.Hbonus u c + (if u ∈ ctx.F then 1 else 0) + ctx.saved U u ≤ 1 ∧ ctx.d2 u + ctx.Hbonus u c ≤ 8) →
          ctx.d3 v = 1 ∧ ∀ x : Fin 7, v ∈ ctx.S x → x = cH1 ∨ x = cH2 := fun {c c'} hcUL' _ hne' hc'U hvA hvnA' hT => by
        have ht := hT v hvA
        have hq := ctx.P_q_le3 (ctx.hAsub c hvA)
        have hd3_1 : ctx.d3 v = 1 := by omega
        have hp0 : ctx.pastA U c v = 0 := by
          rw [pastA, card_eq_zero, eq_empty_iff_forall_notMem]
          intro x hx; have hxU := (mem_filter.mp hx).1; rw [hUeq, mem_insert, mem_singleton] at hxU
          have hcU' := (mem_inter.mp hcUL').1; rw [hUeq, mem_insert, mem_singleton] at hcU'
          have hc'U' := hc'U; rw [hUeq, mem_insert, mem_singleton] at hc'U'
          have hxc : x = c' := by
            rcases hcU' with h1 | h1 <;> rcases hxU with h2 | h2 <;> rcases hc'U' with h3 | h3
            · exact absurd (h2.trans h1.symm) (mem_filter.mp hx).2.1
            · exact absurd (h2.trans h1.symm) (mem_filter.mp hx).2.1
            · exact absurd (h1.trans h3.symm) hne'
            · exact h2.trans h3.symm
            · exact h2.trans h3.symm
            · exact absurd (h1.trans h3.symm) hne'
            · exact absurd (h2.trans h1.symm) (mem_filter.mp hx).2.1
            · exact absurd (h2.trans h1.symm) (mem_filter.mp hx).2.1
          exact hvnA' (hxc ▸ (mem_filter.mp hx).2.2)
        have hps := ctx.pastA_add_saved (mem_inter.mp hcUL').1 hvA
        have hnd := ctx.hneed_def v; rw [if_pos (ctx.hAsub c hvA)] at hnd
        change ctx.need v = if v ∈ ctx.F then ctx.d2 v - 6 else ctx.d2 v - 5 at hnd
        have hHb0 : ctx.Hbonus v c = 0 := by split_ifs at hnd ht <;> omega
        refine ⟨hd3_1, fun x hx => ?_⟩
        rcases ctx.hw_split x with h4 | h6
        · exfalso; by_cases hxc : x = c
          · exact (ctx.hAval c v hvA).1 (hxc ▸ hx)
          · exact ctx.notMem_S_light_of_H0 hHb0 hxc h4 hx
        · have hxH : x ∈ ctx.Heavy := mem_filter.mpr ⟨mem_univ x, h6⟩
          rw [hHeq, mem_insert, mem_singleton] at hxH; exact hxH
      rcases mem_union.mp hvD with h01 | h10
      · have hres := hch hc0UL hW0_8 hc1ne.symm hc1U (mem_sdiff.mp h01).1 (mem_sdiff.mp h01).2 (fun u hu => by have := hT1_0 u hu; omega)
        exact ⟨hd4, hres.1, hres.2⟩
      · have hres := hch hc1UL hW1_8 hc1ne hc0U (mem_sdiff.mp h10).1 (mem_sdiff.mp h10).2 (fun u hu => by have := hT1_1 u hu; omega)
        exact ⟨hd4, hres.1, hres.2⟩
    have hU2_sav : ∑ v ∈ U2, ((ctx.Light \ UL).filter fun o => v ∈ ctx.A o).card ≤ I0.card + D1.card := by
      have hu : D ∪ I = U2 := by ext v; simp only [D, I, U2, mem_union, mem_sdiff, mem_inter]; tauto
      have hd : Disjoint D I := disjoint_left.mpr fun v hD hI => by
        simp only [D, I, mem_union, mem_sdiff, mem_inter] at hD hI; tauto
      rw [← hu, sum_union hd]
      have sI : ∑ v ∈ I, ((ctx.Light \ UL).filter fun o => v ∈ ctx.A o).card ≤ I0.card := by
        have hsp : ∑ v ∈ I, ((ctx.Light \ UL).filter fun o => v ∈ ctx.A o).card =
            ∑ v ∈ I0, ((ctx.Light \ UL).filter fun o => v ∈ ctx.A o).card +
            ∑ v ∈ I \ I0, ((ctx.Light \ UL).filter fun o => v ∈ ctx.A o).card :=
          (sum_sdiff (filter_subset _ _)).symm.trans (add_comm _ _)
        have s0 : ∑ v ∈ I0, ((ctx.Light \ UL).filter fun o => v ∈ ctx.A o).card ≤ I0.card := by
          calc ∑ v ∈ I0, ((ctx.Light \ UL).filter fun o => v ∈ ctx.A o).card
              ≤ ∑ _v ∈ I0, 1 := sum_le_sum fun v hv => by
                  have h1 := hSL v; have h2 := (hT1_0 v (mem_inter.mp (mem_filter.mp hv).1).1).1; omega
            _ = I0.card := by simp
        have s1 : ∑ v ∈ I \ I0, ((ctx.Light \ UL).filter fun o => v ∈ ctx.A o).card = 0 := sum_eq_zero fun v hv => by
          have hvI := (mem_sdiff.mp hv).1; have hv0 := (mem_inter.mp hvI).1; have hv1 := (mem_inter.mp hvI).2
          have hd4_1 : ctx.d4 v = 1 := by
            have hq := ctx.P_q_le3 (ctx.hAsub c0 hv0)
            by_contra hne1; exact (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨hvI, by omega⟩)
          have h12 := ctx.deg12 v; have ht := hT1_0 v hv0
          have hnd := ctx.hneed_def v; rw [if_pos (ctx.hAsub c0 hv0)] at hnd
          change ctx.need v = if v ∈ ctx.F then ctx.d2 v - 6 else ctx.d2 v - 5 at hnd
          have hps := ctx.pastA_add_saved hc0U hv0
          have hp1 : 1 ≤ ctx.pastA U c0 v := card_pos.mpr ⟨c1, mem_filter.mpr ⟨hc1U, hc1ne, hv1⟩⟩
          have h1 := hSL v; split_ifs at hnd <;> omega
        omega
      have sD : ∑ v ∈ D, ((ctx.Light \ UL).filter fun o => v ∈ ctx.A o).card ≤ D1.card := by
        have hsp : ∑ v ∈ D, ((ctx.Light \ UL).filter fun o => v ∈ ctx.A o).card =
            ∑ v ∈ D1, ((ctx.Light \ UL).filter fun o => v ∈ ctx.A o).card +
            ∑ v ∈ D \ D1, ((ctx.Light \ UL).filter fun o => v ∈ ctx.A o).card :=
          (sum_sdiff (filter_subset _ _)).symm.trans (add_comm _ _)
        have s1 : ∑ v ∈ D1, ((ctx.Light \ UL).filter fun o => v ∈ ctx.A o).card ≤ D1.card := by
          calc ∑ v ∈ D1, ((ctx.Light \ UL).filter fun o => v ∈ ctx.A o).card
              ≤ ∑ _v ∈ D1, 1 := sum_le_sum fun v hv => by
                  have h1 := hSL v
                  rcases mem_union.mp (mem_filter.mp hv).1 with h01 | h10
                  · have := (hT1_0 v (mem_sdiff.mp h01).1).1; omega
                  · have := (hT1_1 v (mem_sdiff.mp h10).1).1; omega
            _ = D1.card := by simp
        have s0 : ∑ v ∈ D \ D1, ((ctx.Light \ UL).filter fun o => v ∈ ctx.A o).card = 0 := sum_eq_zero fun v hv => by
          have hvD := (mem_sdiff.mp hv).1
          have hvP : v ∈ ctx.P := hU2_sub (by rcases mem_union.mp hvD with h01 | h10; exact mem_union_left _ (mem_sdiff.mp h01).1; exact mem_union_right _ (mem_sdiff.mp h10).1)
          have hd4_0 : ctx.d4 v = 0 := by
            have hq := ctx.P_q_le3 hvP; by_contra hne0; exact (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨hvD, by omega⟩)
          have h12 := ctx.deg12 v; have hq := ctx.P_q_le3 hvP
          have hkill : ∀ {c c' : Fin 7}, c ∈ UL → c ≠ c' → c' ∈ U → v ∈ ctx.A c → v ∉ ctx.A c' →
              (ctx.Hbonus v c + (if v ∈ ctx.F then 1 else 0) + ctx.saved U v ≤ 1 ∧ ctx.d2 v + ctx.Hbonus v c ≤ 8) →
              ctx.saved U v = 0 := fun {c c'} hcUL' hne' hc'U hvA hvnA' ht => by
            have hp0 : ctx.pastA U c v = 0 := by
              rw [pastA, card_eq_zero, eq_empty_iff_forall_notMem]
              intro x hx; have hxU := (mem_filter.mp hx).1; rw [hUeq, mem_insert, mem_singleton] at hxU
              have hcU' := (mem_inter.mp hcUL').1; rw [hUeq, mem_insert, mem_singleton] at hcU'
              have hc'U' := hc'U; rw [hUeq, mem_insert, mem_singleton] at hc'U'
              have hxc : x = c' := by
                rcases hcU' with h1 | h1 <;> rcases hxU with h2 | h2 <;> rcases hc'U' with h3 | h3
                · exact absurd (h2.trans h1.symm) (mem_filter.mp hx).2.1
                · exact absurd (h2.trans h1.symm) (mem_filter.mp hx).2.1
                · exact absurd (h1.trans h3.symm) hne'
                · exact h2.trans h3.symm
                · exact h2.trans h3.symm
                · exact absurd (h1.trans h3.symm) hne'
                · exact absurd (h2.trans h1.symm) (mem_filter.mp hx).2.1
                · exact absurd (h2.trans h1.symm) (mem_filter.mp hx).2.1
              exact hvnA' (hxc ▸ (mem_filter.mp hx).2.2)
            have hps := ctx.pastA_add_saved (mem_inter.mp hcUL').1 hvA
            have hnd := ctx.hneed_def v; rw [if_pos hvP] at hnd
            change ctx.need v = if v ∈ ctx.F then ctx.d2 v - 6 else ctx.d2 v - 5 at hnd
            have hHer : (ctx.Heavy.erase c).card = 2 := by
              rw [erase_eq_of_notMem (fun h => by have := (mem_filter.mp h).2; have := (mem_filter.mp (mem_inter.mp hcUL').2).2; omega), hH2]
            have hHb := ctx.Hbonus_ge_dL3_sub_heavy (ctx.hAval c v hvA).1
            split_ifs at hnd ht <;> omega
          have hs0 : ctx.saved U v = 0 := by
            rcases mem_union.mp hvD with h01 | h10
            · exact hkill hc0UL hc1ne.symm hc1U (mem_sdiff.mp h01).1 (mem_sdiff.mp h01).2 (by have := hT1_0 v (mem_sdiff.mp h01).1; omega)
            · exact hkill hc1UL hc1ne hc0U (mem_sdiff.mp h10).1 (mem_sdiff.mp h10).2 (by have := hT1_1 v (mem_sdiff.mp h10).1; omega)
          have h1 := hSL v; omega
        omega
      omega
    have hAL_le : ∑ o ∈ ctx.Light \ UL, (ctx.A o).card ≤ I0.card + D1.card + 3 * (ctx.P.card - U2.card) := by
      rw [hAL_eq]
      have hspP : ∑ v ∈ ctx.P, ((ctx.Light \ UL).filter fun o => v ∈ ctx.A o).card =
          ∑ v ∈ U2, ((ctx.Light \ UL).filter fun o => v ∈ ctx.A o).card +
          ∑ v ∈ ctx.P \ U2, ((ctx.Light \ UL).filter fun o => v ∈ ctx.A o).card :=
        (sum_sdiff hU2_sub).symm.trans (add_comm _ _)
      have sR : ∑ v ∈ ctx.P \ U2, ((ctx.Light \ UL).filter fun o => v ∈ ctx.A o).card ≤ 3 * (ctx.P \ U2).card := by
        calc ∑ v ∈ ctx.P \ U2, ((ctx.Light \ UL).filter fun o => v ∈ ctx.A o).card
            ≤ ∑ _v ∈ ctx.P \ U2, 3 := sum_le_sum fun v _ => (card_le_card (filter_subset _ _)).trans (by omega)
          _ = 3 * (ctx.P \ U2).card := by simp [mul_comm]
      rw [card_sdiff_of_subset hU2_sub] at sR; omega
    have hAL_ge9 : 9 ≤ ∑ o ∈ ctx.Light \ UL, (ctx.A o).card := by
      calc 9 = ∑ _o ∈ ctx.Light \ UL, 3 := by simp [hLout3]
        _ ≤ ∑ o ∈ ctx.Light \ UL, (ctx.A o).card := sum_le_sum fun o ho => by
            have hoL := (mem_sdiff.mp ho).1
            have hoU : o ∉ U := fun hU => (mem_sdiff.mp ho).2 (mem_inter.mpr ⟨hU, hoL⟩)
            have hWo7 := hK0 o hoL hoU; have := (mem_filter.mp hoL).2; dsimp only [W] at hWo7; omega
    have hAL_ge_w : ctx.w cH1 + ctx.w cH2 + ctx.w c0 + ctx.w c1 - 11 ≤ ∑ o ∈ ctx.Light \ UL, (ctx.A o).card := by
      have hWsum : 21 ≤ ∑ o ∈ ctx.Light \ UL, ctx.W o := by
        calc 21 = ∑ _o ∈ ctx.Light \ UL, 7 := by simp [hLout3]
          _ ≤ ∑ o ∈ ctx.Light \ UL, ctx.W o := sum_le_sum fun o ho =>
              hK0 o (mem_sdiff.mp ho).1 (fun hU => (mem_sdiff.mp ho).2 (mem_inter.mpr ⟨hU, (mem_sdiff.mp ho).1⟩))
      have hspW : ∑ o ∈ ctx.Light \ UL, ctx.W o = ∑ o ∈ ctx.Light \ UL, ctx.w o + ∑ o ∈ ctx.Light \ UL, (ctx.A o).card := by
        unfold W; exact sum_add_distrib
      have hUL_eq : UL = {c0, c1} := by
        ext x; simp only [UL, hUeq, mem_inter, mem_insert, mem_singleton]
        exact ⟨fun h => h.1, fun h => ⟨h, by rcases h with rfl | rfl; exact hc0L; exact hc1L⟩⟩
      have hspLw : ∑ o ∈ ctx.Light, ctx.w o = ∑ o ∈ UL, ctx.w o + ∑ o ∈ ctx.Light \ UL, ctx.w o :=
        (sum_sdiff inter_subset_right).symm.trans (add_comm _ _)
      have hsumLw32 : ∑ o ∈ ctx.Light, ctx.w o + ctx.w cH1 + ctx.w cH2 = 32 := by
        have h32 := ctx.sum_w_eq_32_of_H2 hH2
        have huLH : ctx.Light ∪ ctx.Heavy = univ := by
          ext c; simp only [Light, Heavy, mem_union, mem_filter, mem_univ, true_and, iff_true]; exact ctx.hw_split c
        have hdLH : Disjoint ctx.Light ctx.Heavy := disjoint_left.mpr fun c h1 h2 => by
          have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
        rw [← huLH, sum_union hdLH, hHeq, sum_pair hHne] at h32; omega
      have hULw : ∑ o ∈ UL, ctx.w o = ctx.w c0 + ctx.w c1 := by rw [hUL_eq, sum_pair hc1ne.symm]
      omega
    have hI0_leW0 : I0.card ≤ (ctx.P.filter fun v => ctx.d4 v = 0).card :=
      card_le_card fun v hv => mem_filter.mpr ⟨ctx.hAsub c0 (mem_inter.mp (mem_filter.mp hv).1).1, (mem_filter.mp hv).2⟩
    have hD1_leD : D1.card ≤ D.card := card_le_card (filter_subset _ _)
    have hP_ge7 : 7 ≤ ctx.P.card := by
      by_contra hlt
      have hU2_ge4 : 4 ≤ U2.card := hA0_ge4.trans (card_le_card subset_union_left)
      have hU2_leP : U2.card ≤ ctx.P.card := card_le_card hU2_sub
      omega
    have hsum50 := ctx.sumW_P7 hP_ge7
    have hHw_le13 : ctx.w cH1 + ctx.w cH2 ≤ 13 := by omega
    have hmul2 := ab_cross_le2 (ctx.hw_ab cH1) (ctx.hw_ab cH2) hwH1_ge6 hwH1_le8 hwH2_ge6 hwH2_le8 (Or.inl ⟨by omega, by omega⟩)
    have hD0 : D.card = 0 := by
      by_contra hne0
      have hU2_ge5 : 5 ≤ U2.card := by omega
      by_cases hHw12 : ctx.w cH1 + ctx.w cH2 = 12
      · have h66 := ctx.profile_66_facts hH2 (by omega)
        have ha10 := (h66.1 cH1 hcH1_H).2; have ha20 := (h66.1 cH2 hcH2_H).2
        rw [ha10, ha20] at hD1_le; simp only [zero_mul, mul_zero, add_zero, Nat.le_zero] at hD1_le
        by_cases hP8 : ctx.P.card = 8
        · have hW0_0 : (ctx.P.filter fun v => ctx.d4 v = 0).card = 0 := by omega
          have hD0_sub : D ⊆ ctx.P.filter fun v => ctx.d4 v = 0 := fun v hv => by
            have hvP := hU2_sub (by rcases mem_union.mp hv with h | h; exact mem_union_left _ (mem_sdiff.mp h).1; exact mem_union_right _ (mem_sdiff.mp h).1)
            have hq := ctx.P_q_le3 hvP; refine mem_filter.mpr ⟨hvP, ?_⟩
            by_contra hd; have : 1 ≤ D1.card := card_pos.mpr ⟨v, mem_filter.mpr ⟨hv, by omega⟩⟩; omega
          have := card_le_card hD0_sub; omega
        · have hP7eq : ctx.P.card = 7 := by have := ctx.hP_le8; omega
          omega
      · -- (7, 6): P.card = 7, sum_ALout >= 18 - (A0 + A1), while I0 + D1 + 3*(7 - U2) <= 17 - (A0 + A1)!
        have hP7eq : ctx.P.card = 7 := by by_contra hne7; have := ctx.sumW_P8 (by have := ctx.hP_le8; omega); omega
        dsimp only [W] at hW0_8 hW1_8; omega
    have hAeq : ctx.A c0 = ctx.A c1 := by
      have hD_e : D = ∅ := card_eq_zero.mp hD0
      ext v; constructor
      · intro h0; by_contra hn1; exact notMem_empty v (hD_e ▸ mem_union_left _ (mem_sdiff.mpr ⟨h0, hn1⟩))
      · intro h1; by_contra hn0; exact notMem_empty v (hD_e ▸ mem_union_right _ (mem_sdiff.mpr ⟨h1, hn0⟩))
    have hU2_eq : U2 = ctx.A c0 := by dsimp only [U2]; rw [← hAeq, union_idempotent]
    have hI_eq : I = ctx.A c0 := by dsimp only [I]; rw [← hAeq, inter_self]
    have hA0_4 : (ctx.A c0).card = 4 := by
      have h1 : ctx.w c0 + ctx.w c1 ≤ 8 := by omega
      have h2 : (ctx.A c0).card ≤ 5 := by have := ctx.hw_ge3 c0; dsimp only [W] at hW0_8; omega
      by_contra hne4
      have hA0_5 : (ctx.A c0).card = 5 := by omega
      have hU2_5 : U2.card = 5 := by rw [hU2_eq]; exact hA0_5
      have hD1_0 : D1.card = 0 := by omega
      by_cases hP8 : ctx.P.card = 8
      · have := ctx.sumW_P8 hP8; have hHw12 : ∑ x ∈ ctx.Heavy, ctx.w x = 12 := by omega
        have := (ctx.profile_66_facts hH2 hHw12).2 c0 hc0L; dsimp only [W] at hW0_8; omega
      · have hP7eq : ctx.P.card = 7 := by have := ctx.hP_le8; omega
        omega
    have hwc0_4eq : ctx.w c0 = 4 := by dsimp only [W] at hW0_8; omega
    have hwc1_4eq : ctx.w c1 = 4 := by dsimp only [W] at hW1_8; rw [← hAeq] at hW1_8; omega
    have hA0_P1_ch : ∀ v ∈ ctx.A c0, ctx.d4 v = 1 → v ∉ ctx.F ∧ ctx.saved U v = 0 := fun v hv hd4 => by
      have hv1 : v ∈ ctx.A c1 := hAeq ▸ hv
      have h12 := ctx.deg12 v; have ht := hT1_0 v hv
      have hnd := ctx.hneed_def v; rw [if_pos (ctx.hAsub c0 hv)] at hnd
      change ctx.need v = if v ∈ ctx.F then ctx.d2 v - 6 else ctx.d2 v - 5 at hnd
      have hps := ctx.pastA_add_saved hc0U hv
      have hp1 : 1 ≤ ctx.pastA U c0 v := card_pos.mpr ⟨c1, mem_filter.mpr ⟨hc1U, hc1ne, hv1⟩⟩
      split_ifs at hnd with hF
      · omega
      · exact ⟨hF, by omega⟩
    have hex_u : ∃ u ∈ ctx.A c0, ctx.d4 u = 1 := by
      by_contra hall; push Not at hall
      have hsub : ctx.A c0 ⊆ ctx.P.filter fun v => ctx.d4 v = 0 := fun v hv =>
        mem_filter.mpr ⟨ctx.hAsub c0 hv, by have := ctx.P_q_le3 (ctx.hAsub c0 hv); have := hall v hv; omega⟩
      have := (by omega : 4 ≤ (ctx.A c0).card).trans (card_le_card hsub); omega
    obtain ⟨u, huA, hud4⟩ := hex_u
    have hu_ch := hA0_P1_ch u huA hud4
    have hno_two_low : ¬ (2 ≤ ((ctx.Light \ UL).filter fun o => ctx.W o = 7 ∧ ctx.Wnf o + 2 ≤ ctx.Wnf c0).card) := fun h2 => by
      let Good := (ctx.Light \ UL).filter fun o => ctx.W o = 7 ∧ ctx.Wnf o + 2 ≤ ctx.Wnf c0
      have hsub : Good ⊆ univ.filter fun c' : Fin 7 => c' ≠ c0 ∧ u ∈ ctx.S c' ∧
          (ctx.w c' ≤ 4 ∨ ∃ A : ↑ctx.L3, ctx.c3 A = c' ∧ u ∈ A.1 ∧ ctx.w c0 + A.1.card < ctx.w c') := fun o ho => by
        have hoS := (mem_filter.mp ho).1; have hWo7 := (mem_filter.mp ho).2.1; have hWnf := (mem_filter.mp ho).2.2
        have hoL := (mem_sdiff.mp hoS).1
        have hoU : o ∉ U := fun hU => (mem_sdiff.mp hoS).2 (mem_inter.mpr ⟨hU, hoL⟩)
        have hne0 : o ≠ c0 := fun h => hoU (h ▸ hc0U)
        have hunA : u ∉ ctx.A o := fun hA => by
          have : 1 ≤ ctx.saved U u := card_pos.mpr ⟨o, mem_filter.mpr ⟨mem_univ o, hoU, hA⟩⟩; omega
        have huSo : u ∈ ctx.S o := by
          by_contra hnS
          have hav := ctx.avail_light_ge2 (ctx.hAsub c0 huA) (mem_filter.mp hoL).2 hnS
          have hm := ctx.moveNF huA hnS hunA (by omega) hwc0_4 (mem_filter.mp hoL).2 (by omega) hu_ch.1
          omega
        exact mem_filter.mpr ⟨mem_univ o, hne0, huSo, Or.inl (mem_filter.mp hoL).2⟩
      have hHb2 := h2.trans ((card_le_card hsub).trans (ctx.Hbonus_ge_light_and_heavy u c0))
      have := (hT1_0 u huA).1; omega
    by_cases hAF_empty : ctx.A c0 ∩ ctx.F = ∅
    · -- A c0 ∩ F = ∅ => Wnf c0 = 8, F ⊆ P \ A c0, |F| >= 2!
      have hWnf0_8 : ctx.Wnf c0 = 8 := by
        dsimp only [Wnf]; rw [sdiff_eq_self_of_disjoint (disjoint_iff_inter_eq_empty.mpr hAF_empty)]; omega
      have hF_subR : ctx.F ⊆ ctx.P \ ctx.A c0 := fun f hf =>
        mem_sdiff.mpr ⟨ctx.hFsub hf, fun hA => notMem_empty f (hAF_empty ▸ mem_inter.mpr ⟨hA, hf⟩)⟩
      have hWo7_low : ∀ o ∈ ctx.Light \ UL, ctx.W o = 7 → ctx.Wnf o + 2 ≤ ctx.Wnf c0 := fun o ho hWo7 => by
        have hoL := (mem_sdiff.mp ho).1
        have hAo_ge3 : 3 ≤ (ctx.A o).card := by have := (mem_filter.mp hoL).2; dsimp only [W] at hWo7; omega
        have hAo_inA0 : (ctx.A o ∩ ctx.A c0).card ≤ 1 := by
          have hsub : ctx.A o ∩ ctx.A c0 ⊆ ctx.P.filter fun v => ctx.d4 v = 0 := fun v hv => by
            have hv0 := (mem_inter.mp hv).2; have hvAo := (mem_inter.mp hv).1
            have hq := ctx.P_q_le3 (ctx.hAsub c0 hv0); refine mem_filter.mpr ⟨ctx.hAsub c0 hv0, ?_⟩
            by_contra hd0
            have hoU : o ∉ U := fun hU => (mem_sdiff.mp ho).2 (mem_inter.mpr ⟨hU, hoL⟩)
            have : 1 ≤ ctx.saved U v := card_pos.mpr ⟨o, mem_filter.mpr ⟨mem_univ o, hoU, hvAo⟩⟩
            have := (hA0_P1_ch v hv0 (by omega)).2; omega
          exact (card_le_card hsub).trans (by omega)
        have hAo_R : 2 ≤ (ctx.A o \ ctx.A c0).card := by
          have := card_sdiff_add_card_inter (ctx.A o) (ctx.A c0); omega
        have hAo_F_ne : (ctx.A o ∩ ctx.F).Nonempty := by
          by_cases hP7eq : ctx.P.card = 7
          · have hR3 : (ctx.P \ ctx.A c0).card = 3 := by rw [card_sdiff_of_subset (ctx.hAsub c0)]; omega
            have hsub1 : ctx.A o \ ctx.A c0 ⊆ ctx.P \ ctx.A c0 := fun v hv => mem_sdiff.mpr ⟨ctx.hAsub o (mem_sdiff.mp hv).1, (mem_sdiff.mp hv).2⟩
            have hu := card_le_card (union_subset hsub1 hF_subR)
            have := card_union_add_card_inter (ctx.A o \ ctx.A c0) ctx.F
            have hF2 := ctx.hF_ge2 hP4
            obtain ⟨f, hf⟩ := card_pos.mp (by omega : 0 < ((ctx.A o \ ctx.A c0) ∩ ctx.F).card)
            exact ⟨f, mem_inter.mpr ⟨(mem_sdiff.mp (mem_inter.mp hf).1).1, (mem_inter.mp hf).2⟩⟩
          · have hP8eq : ctx.P.card = 8 := by have := ctx.hP_le8; omega
            have hW0_0 : (ctx.P.filter fun v => ctx.d4 v = 0).card = 0 := by omega
            have hAo_inA0_0 : (ctx.A o ∩ ctx.A c0).card = 0 := by
              have hsub : ctx.A o ∩ ctx.A c0 ⊆ ctx.P.filter fun v => ctx.d4 v = 0 := fun v hv => by
                have hv0 := (mem_inter.mp hv).2; have hvAo := (mem_inter.mp hv).1
                have hq := ctx.P_q_le3 (ctx.hAsub c0 hv0); refine mem_filter.mpr ⟨ctx.hAsub c0 hv0, ?_⟩
                by_contra hd0
                have hoU : o ∉ U := fun hU => (mem_sdiff.mp ho).2 (mem_inter.mpr ⟨hU, hoL⟩)
                have : 1 ≤ ctx.saved U v := card_pos.mpr ⟨o, mem_filter.mpr ⟨mem_univ o, hoU, hvAo⟩⟩
                have := (hA0_P1_ch v hv0 (by omega)).2; omega
              have := card_le_card hsub; omega
            have hR4 : (ctx.P \ ctx.A c0).card = 4 := by rw [card_sdiff_of_subset (ctx.hAsub c0)]; omega
            have hAo_subR : ctx.A o ⊆ ctx.P \ ctx.A c0 := fun v hv =>
              mem_sdiff.mpr ⟨ctx.hAsub o hv, fun h0 => by have : 1 ≤ (ctx.A o ∩ ctx.A c0).card := card_pos.mpr ⟨v, mem_inter.mpr ⟨hv, h0⟩⟩; omega⟩
            have hu := card_le_card (union_subset hAo_subR hF_subR)
            have := card_union_add_card_inter (ctx.A o) ctx.F
            have hF2 := ctx.hF_ge2 hP4; exact card_pos.mp (by omega)
        have h1 : 1 ≤ (ctx.A o ∩ ctx.F).card := card_pos.mpr hAo_F_ne
        have hsd := card_sdiff_add_card_inter (ctx.A o) ctx.F
        rw [hWnf0_8]; dsimp only [W, Wnf] at hWo7 ⊢; omega
      have hge2_W7 : 2 ≤ ((ctx.Light \ UL).filter fun o => ctx.W o = 7).card := by
        by_contra hlt
        let S7 := (ctx.Light \ UL).filter fun o => ctx.W o = 7
        have hsp : ∑ o ∈ ctx.Light \ UL, ctx.W o = ∑ o ∈ S7, ctx.W o + ∑ o ∈ (ctx.Light \ UL) \ S7, ctx.W o :=
          (sum_sdiff (filter_subset _ _)).symm.trans (add_comm _ _)
        have s7 : 7 * S7.card ≤ ∑ o ∈ S7, ctx.W o := by
          calc 7 * S7.card = ∑ _o ∈ S7, 7 := by simp [mul_comm]
            _ ≤ ∑ o ∈ S7, ctx.W o := sum_le_sum fun o ho => by have := (mem_filter.mp ho).2; omega
        have s8 : 8 * ((ctx.Light \ UL) \ S7).card ≤ ∑ o ∈ (ctx.Light \ UL) \ S7, ctx.W o := by
          calc 8 * ((ctx.Light \ UL) \ S7).card = ∑ _o ∈ (ctx.Light \ UL) \ S7, 8 := by simp [mul_comm]
            _ ≤ ∑ o ∈ (ctx.Light \ UL) \ S7, ctx.W o := sum_le_sum fun o ho => by
                have hoS := (mem_sdiff.mp ho).1
                have hge7 := hK0 o (mem_sdiff.mp hoS).1 (fun hU => (mem_sdiff.mp hoS).2 (mem_inter.mpr ⟨hU, (mem_sdiff.mp hoS).1⟩))
                by_contra hlt8; exact (mem_sdiff.mp ho).2 (mem_filter.mpr ⟨hoS, by omega⟩)
        have hcs : S7.card + ((ctx.Light \ UL) \ S7).card = 3 := by
          have hS7_sub : S7 ⊆ ctx.Light \ UL := filter_subset _ _
          rw [card_sdiff_of_subset hS7_sub, hLout3]; have := card_le_card hS7_sub; omega
        have hUL_eq : UL = {c0, c1} := by
          ext x; simp only [UL, hUeq, mem_inter, mem_insert, mem_singleton]
          exact ⟨fun h => h.1, fun h => ⟨h, by rcases h with rfl | rfl; exact hc0L; exact hc1L⟩⟩
        have hU16 : ∑ x ∈ UL, ctx.W x = 16 := by rw [hUL_eq, sum_pair hc1ne.symm]; omega
        have hspL : ∑ x ∈ ctx.Light, ctx.W x = ∑ x ∈ UL, ctx.W x + ∑ x ∈ ctx.Light \ UL, ctx.W x :=
          (sum_sdiff inter_subset_right).symm.trans (add_comm _ _)
        change ¬ (2 ≤ S7.card) at hlt; omega
      refine hno_two_low (hge2_W7.trans (card_le_card fun o ho =>
        mem_filter.mpr ⟨(mem_filter.mp ho).1, (mem_filter.mp ho).2, hWo7_low o (mem_filter.mp ho).1 (mem_filter.mp ho).2⟩))
    · -- A c0 ∩ F is nonempty! Its unique vertex v0 has d4 v0 = 0 (W0 = 1), saved U v0 = 0 => P.card = 7, sum_ALout <= 9 => (6,6), W o = 7, A o = P \ A c0!
      obtain ⟨v0, hv0⟩ := nonempty_iff_ne_empty.mpr hAF_empty
      have hv0A := (mem_inter.mp hv0).1; have hv0F := (mem_inter.mp hv0).2
      have hv0_d4 : ctx.d4 v0 = 0 := by
        have hq := ctx.P_q_le3 (ctx.hAsub c0 hv0A); by_contra hne0; exact (hA0_P1_ch v0 hv0A (by omega)).1 hv0F
      have hW0_ge1 : 1 ≤ (ctx.P.filter fun v => ctx.d4 v = 0).card := card_pos.mpr ⟨v0, mem_filter.mpr ⟨ctx.hAsub c0 hv0A, hv0_d4⟩⟩
      have hP7eq : ctx.P.card = 7 := by omega
      have hW0_eq1 : (ctx.P.filter fun v => ctx.d4 v = 0).card = 1 := by omega
      have hP0_eq : ctx.P.filter (fun v => ctx.d4 v = 0) = {v0} :=
        eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_filter.mpr ⟨ctx.hAsub c0 hv0A, hv0_d4⟩)) (by simp [hW0_eq1]) |>.symm
      have hA0_sav0 : ∀ v ∈ ctx.A c0, ctx.saved U v = 0 := fun v hv => by
        by_cases hveq : v = v0
        · subst hveq; have := (hT1_0 v hv).1; rw [if_pos hv0F] at this; omega
        · have hd4_1 : ctx.d4 v = 1 := by
            have hq := ctx.P_q_le3 (ctx.hAsub c0 hv); by_contra hne1
            have : v ∈ ({v0} : Finset (Fin 13)) := hP0_eq ▸ mem_filter.mpr ⟨ctx.hAsub c0 hv, by omega⟩
            exact hveq (mem_singleton.mp this)
          exact (hA0_P1_ch v hv hd4_1).2
      have hAo_subR : ∀ o ∈ ctx.Light \ UL, ctx.A o ⊆ ctx.P \ ctx.A c0 := fun o ho v hv =>
        mem_sdiff.mpr ⟨ctx.hAsub o hv, fun hA => by
          have hoU : o ∉ U := fun hU => (mem_sdiff.mp ho).2 (mem_inter.mpr ⟨hU, (mem_sdiff.mp ho).1⟩)
          have : 1 ≤ ctx.saved U v := card_pos.mpr ⟨o, mem_filter.mpr ⟨mem_univ o, hoU, hv⟩⟩
          have := hA0_sav0 v hA; omega⟩
      have hR3 : (ctx.P \ ctx.A c0).card = 3 := by rw [card_sdiff_of_subset (ctx.hAsub c0)]; omega
      have hAL_le9 : ∑ o ∈ ctx.Light \ UL, (ctx.A o).card ≤ 9 := by
        calc ∑ o ∈ ctx.Light \ UL, (ctx.A o).card ≤ ∑ _o ∈ ctx.Light \ UL, 3 :=
              sum_le_sum fun o ho => (card_le_card (hAo_subR o ho)).trans (by omega)
          _ = 9 := by simp [hLout3]
      have hHw12 : ctx.w cH1 + ctx.w cH2 = 12 := by omega
      have h66 := ctx.profile_66_facts hH2 (by omega)
      have hAo_eqR : ∀ o ∈ ctx.Light \ UL, ctx.A o = ctx.P \ ctx.A c0 ∧ ctx.W o = 7 := fun o ho => by
        have hoL := (mem_sdiff.mp ho).1
        have hoU : o ∉ U := fun hU => (mem_sdiff.mp ho).2 (mem_inter.mpr ⟨hU, hoL⟩)
        have hw4 := h66.2 o hoL; have hWo7 := hK0 o hoL hoU
        have hEq : ctx.A o = ctx.P \ ctx.A c0 := eq_of_subset_of_card_le (hAo_subR o ho) (by dsimp only [W] at hWo7; omega)
        exact ⟨hEq, by dsimp only [W]; rw [hEq, hR3, hw4]⟩
      have hAF_eq : ctx.A c0 ∩ ctx.F = {v0} := by
        ext v; simp only [mem_inter, mem_singleton]; constructor
        · rintro ⟨hvA, hvF⟩; by_contra hne
          have hd4_1 : ctx.d4 v = 1 := by
            have hq := ctx.P_q_le3 (ctx.hAsub c0 hvA); by_contra hne1
            have : v ∈ ({v0} : Finset (Fin 13)) := hP0_eq ▸ mem_filter.mpr ⟨ctx.hAsub c0 hvA, by omega⟩
            exact hne (mem_singleton.mp this)
          exact (hA0_P1_ch v hvA hd4_1).1 hvF
        · rintro rfl; exact ⟨hv0A, hv0F⟩
      have hWnf0_7 : ctx.Wnf c0 = 7 := by
        have hsd := card_sdiff_add_card_inter (ctx.A c0) ctx.F; rw [hAF_eq, card_singleton] at hsd
        dsimp only [Wnf]; omega
      by_cases hRF_ge2 : 2 ≤ ((ctx.P \ ctx.A c0) ∩ ctx.F).card
      · -- Every o ∈ Light \ UL has A o = P \ A c0 => |A o ∩ F| >= 2 => Wnf o <= 5 = Wnf c0 - 2 => contradicts hno_two_low!
        refine hno_two_low ((by omega : 2 ≤ (ctx.Light \ UL).card).trans (card_le_card fun o ho => ?_))
        have ⟨hEqR, hWo7⟩ := hAo_eqR o ho
        have hsd := card_sdiff_add_card_inter (ctx.A o) ctx.F
        have hAoF : (ctx.A o ∩ ctx.F).card = ((ctx.P \ ctx.A c0) ∩ ctx.F).card := by rw [hEqR]
        refine mem_filter.mpr ⟨ho, hWo7, ?_⟩
        rw [hWnf0_7]; dsimp only [W, Wnf] at hWo7 ⊢; omega
      · -- |(P \ A c0) \ F| >= 2! Every x in (P \ A c0) \ F has d4 = 1 (since P0 = {v0} ⊆ A c0) => d2 odd => need even;
        have hRnf_ge2 : 2 ≤ ((ctx.P \ ctx.A c0) \ ctx.F).card := by
          have := card_sdiff_add_card_inter (ctx.P \ ctx.A c0) ctx.F; omega
        have hRnf_inH : ∀ x ∈ (ctx.P \ ctx.A c0) \ ctx.F, x ∈ ctx.A cH1 ∨ x ∈ ctx.A cH2 := fun x hx => by
          have hxR := (mem_sdiff.mp hx).1; have hxnF := (mem_sdiff.mp hx).2
          have hxP := (mem_sdiff.mp hxR).1; have hxn0 := (mem_sdiff.mp hxR).2
          have hd4_1 : ctx.d4 x = 1 := by
            have hq := ctx.P_q_le3 hxP; by_contra hne1
            have : x ∈ ({v0} : Finset (Fin 13)) := hP0_eq ▸ mem_filter.mpr ⟨hxP, by omega⟩
            exact hxn0 ((mem_singleton.mp this).symm ▸ hv0A)
          have hnd_ge3 : 3 ≤ ctx.need x := by
            rw [← ctx.hAdeg x hxP]
            exact (by omega : 3 ≤ (ctx.Light \ UL).card).trans
              (card_le_card fun o ho => mem_filter.mpr ⟨mem_univ o, (hAo_eqR o ho).1.symm ▸ hxR⟩)
          have h12 := ctx.deg12 x
          have hnd := ctx.hneed_def x; rw [if_pos hxP, if_neg hxnF] at hnd
          change ctx.need x = ctx.d2 x - 5 at hnd
          have hnd_ge4 : 4 ≤ ctx.need x := by omega
          by_contra hnotH; push Not at hnotH
          have hsub : (univ.filter fun c : Fin 7 => x ∈ ctx.A c) ⊆ ctx.Light \ UL := fun c hc => by
            have hxAc := (mem_filter.mp hc).2
            rcases ctx.hw_split c with h4 | h6
            · refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ c, h4⟩, fun hcUL' => ?_⟩
              have hcU' := (mem_inter.mp hcUL').1; rw [hUeq, mem_insert, mem_singleton] at hcU'
              rcases hcU' with rfl | rfl; exact hxn0 hxAc; exact hxn0 (hAeq.symm ▸ hxAc)
            · exfalso; have hcH : c ∈ ctx.Heavy := mem_filter.mpr ⟨mem_univ c, h6⟩
              rw [hHeq, mem_insert, mem_singleton] at hcH
              rcases hcH with rfl | rfl; exact hnotH.1 hxAc; exact hnotH.2 hxAc
          rw [← ctx.hAdeg x hxP] at hnd_ge4
          have := hnd_ge4.trans (card_le_card hsub); omega
        have hAH_ge2 : 2 ≤ (ctx.A cH1).card + (ctx.A cH2).card := by
          have hsub : (ctx.P \ ctx.A c0) \ ctx.F ⊆ ctx.A cH1 ∪ ctx.A cH2 := fun x hx =>
            by rcases hRnf_inH x hx with h1 | h2; exact mem_union_left _ h1; exact mem_union_right _ h2
          exact hRnf_ge2.trans ((card_le_card hsub).trans (card_union_le _ _))
        have hsumH_ge14 : 14 ≤ ∑ x ∈ ctx.Heavy, ctx.W x := by
          rw [hHeq, sum_pair hHne]; dsimp only [W]; omega
        omega

set_option maxHeartbeats 800000 in
lemma peel_WL_eq8_K0_H2_U34 (ctx : CtxH1) {U : Finset (Fin 7)} (hP5 : 5 ≤ ctx.P.card)
    (hH2 : ctx.Heavy.card = 2) (hU34 : 3 ≤ U.card) (hno : ∀ c ∈ U, ¬ ctx.CanLast U c)
    (hall8 : ∀ c ∈ U, 8 ≤ ctx.W c) {c0 : Fin 7} (hc0U : c0 ∈ U) (hc0L : c0 ∈ ctx.Light)
    (hW0_8 : ctx.W c0 = 8) (hK0 : ∀ c ∈ ctx.Light, c ∉ U → 7 ≤ ctx.W c) : False := by
  let UL := U ∩ ctx.Light
  let UH := U ∩ ctx.Heavy
  have hHpos : 1 ≤ ctx.Heavy.card := by omega
  have hL5 : ctx.Light.card = 5 := by have := ctx.light_add_heavy; omega
  have hP4 : 4 ≤ ctx.P.card := by omega
  obtain ⟨hU_split, hsum_all, hsumL_lb, hsumH_lb, hsumH_w⟩ := ctx.sumW_K0_bounds hall8 hK0
  change UL.card + UH.card = U.card at hU_split
  change 7 * ctx.Light.card + UL.card ≤ ∑ c ∈ ctx.Light, ctx.W c at hsumL_lb
  change 6 * ctx.Heavy.card + 2 * UH.card ≤ ∑ c ∈ ctx.Heavy, ctx.W c at hsumH_lb
  have hsum51 := ctx.sumW_P5 hP5
  have hsum32 := ctx.sum_w_eq_32_of_H2 hH2
  have huLH : ctx.Light ∪ ctx.Heavy = univ := by
    ext x; simp only [Light, Heavy, mem_union, mem_filter, mem_univ, true_and, iff_true]; exact ctx.hw_split x
  have hdLH : Disjoint ctx.Light ctx.Heavy := disjoint_left.mpr fun x h1 h2 => by
    have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  obtain ⟨cH1, cH2, hHne, hHeq⟩ := card_eq_two.mp hH2
  have hcH1_H : cH1 ∈ ctx.Heavy := hHeq ▸ mem_insert_self cH1 {cH2}
  have hcH2_H : cH2 ∈ ctx.Heavy := hHeq ▸ mem_insert_of_mem (mem_singleton_self cH2)
  have hsumH_w_eq : ∑ x ∈ ctx.Heavy, ctx.w x = ctx.w cH1 + ctx.w cH2 := by rw [hHeq, sum_pair hHne]
  have hc0UL : c0 ∈ UL := mem_inter.mpr ⟨hc0U, hc0L⟩
  have hT1_0 := ctx.peel_WL_eq8_K0_T1 hP5 hHpos hno hall8 hK0 hc0UL hW0_8
  have hA0_ge4 : 4 ≤ (ctx.A c0).card := by have := (mem_filter.mp hc0L).2; dsimp only [W] at hW0_8; omega
  have h2W0 := ctx.two_W0_add_P_le9
  have hF2 := ctx.hF_ge2 hP4
  have hsum_need_eq : ∑ v ∈ ctx.P, ctx.need v = ∑ x : Fin 7, ctx.W x - 32 := by
    have := ctx.sumW_eq_need; have hn3_4 : ctx.n3 = 4 := by have := ctx.heavy_le; have : ctx.n3 ≤ 4 := ctx.hn3_hi; omega
    omega
  by_cases hU4 : U.card = 4
  · -- Case U.card = 4: UH = 0, UL = 4, sumW = 51 tight, P.card <= 6, (6,6), W c = 8 for all c ∈ U, W co = 7 for unique co ∈ Light \ U!
    have hUH0 : UH.card = 0 := by omega
    have hUL4 : UL.card = 4 := by omega
    have hsum51eq : ∑ x : Fin 7, ctx.W x = 51 := by omega
    have hP6 : ctx.P.card ≤ 6 := by by_contra hgt; have := ctx.sumW_P7 (by omega); omega
    have hsumH12 : ∑ x ∈ ctx.Heavy, ctx.W x = 12 := by omega
    have hHw12 : ∑ x ∈ ctx.Heavy, ctx.w x = 12 := by
      have := (mem_filter.mp hcH1_H).2; have := (mem_filter.mp hcH2_H).2; omega
    have h66 := ctx.profile_66_facts hH2 hHw12
    have hLout1 : (ctx.Light \ UL).card = 1 := by rw [card_sdiff_of_subset inter_subset_right, hL5, hUL4]
    obtain ⟨co, hco_eq⟩ := card_eq_one.mp hLout1
    have hco_mem : co ∈ ctx.Light \ UL := hco_eq ▸ mem_singleton_self co
    have hcoL : co ∈ ctx.Light := (mem_sdiff.mp hco_mem).1
    have hcoU : co ∉ U := fun hU => (mem_sdiff.mp hco_mem).2 (mem_inter.mpr ⟨hU, hcoL⟩)
    have hAco_ge3 : 3 ≤ (ctx.A co).card := by have hWo := hK0 co hcoL hcoU; have := h66.2 co hcoL; dsimp only [W] at hWo; omega
    have hWc8_all : ∀ c ∈ UL, ctx.W c = 8 := fun c hc => by
      by_contra hne8; have hge9 : 9 ≤ ctx.W c := by have := hall8 c (mem_inter.mp hc).1; omega
      have hsp := (add_sum_erase UL ctx.W hc).symm
      have her : (UL.erase c).card = 3 := by rw [card_erase_of_mem hc, hUL4]
      have hrest : 24 ≤ ∑ x ∈ UL.erase c, ctx.W x := by
        calc 24 = ∑ _x ∈ UL.erase c, 8 := by simp [her]
          _ ≤ ∑ x ∈ UL.erase c, ctx.W x := sum_le_sum fun x hx => hall8 x (mem_inter.mp (mem_of_mem_erase hx)).1
      have hspL : ∑ x ∈ ctx.Light, ctx.W x = ∑ x ∈ UL, ctx.W x + ∑ x ∈ ctx.Light \ UL, ctx.W x :=
        (sum_sdiff inter_subset_right).symm.trans (add_comm _ _)
      rw [hco_eq, sum_singleton] at hspL; have := hK0 co hcoL hcoU; omega
    let P0 := ctx.P.filter fun v => ctx.d4 v = 0
    let P1 := ctx.P.filter fun v => ctx.d4 v = 1
    let Bad := (ctx.F ∩ ctx.A co) ∪ ((ctx.F ∪ ctx.A co) ∩ P1)
    have hBad_disj : ∀ c ∈ UL, Disjoint (ctx.A c) Bad := fun c hc => disjoint_left.mpr fun v hvA hvB => by
      have hTc := ctx.peel_WL_eq8_K0_T1 hP5 hHpos hno hall8 hK0 hc (hWc8_all c hc) v hvA
      rcases mem_union.mp hvB with hFA | hP1
      · have hs1 : 1 ≤ ctx.saved U v := card_pos.mpr ⟨co, mem_filter.mpr ⟨mem_univ co, hcoU, (mem_inter.mp hFA).2⟩⟩
        rw [if_pos (mem_inter.mp hFA).1] at hTc; omega
      · have hd4 := (mem_filter.mp (mem_inter.mp hP1).2).2
        have hHb1 : 1 ≤ ctx.Hbonus v c := by
          obtain ⟨b, hb⟩ := card_pos.mp (by omega : 0 < ctx.d4 v)
          obtain ⟨hbL, hb4, hvb⟩ := mem_filter.mp hb
          let A : ↑ctx.L3 := ⟨b, mem_filter.mpr ⟨hbL, by omega⟩⟩
          have hvSA : v ∈ ctx.S (ctx.c3 A) := by rw [ctx.hS_def]; exact mem_biUnion.mpr ⟨A, mem_filter.mpr ⟨mem_attach _ _, rfl⟩, hvb⟩
          have hcL' : ctx.w (ctx.c3 A) ≤ 4 := by
            rcases ctx.hw_split (ctx.c3 A) with h4 | h6; exact h4
            exfalso; have ha0 := (h66.1 (ctx.c3 A) (mem_filter.mpr ⟨mem_univ _, h6⟩)).2
            have h1 : 1 ≤ (ctx.L3.attach.filter fun B => ctx.c3 B = ctx.c3 A ∧ B.1.card = 4).card :=
              card_pos.mpr ⟨A, mem_filter.mpr ⟨mem_attach _ _, rfl, hb4⟩⟩
            rw [(ctx.card_B4_B3_eq_ab (ctx.c3 A)).1] at h1; omega
          have hne : ctx.c3 A ≠ c := fun h => (ctx.hAval c v hvA).1 (h ▸ hvSA)
          have h1 : 1 ≤ (univ.filter fun c' : Fin 7 => c' ≠ c ∧ v ∈ ctx.S c' ∧
              (ctx.w c' ≤ 4 ∨ ∃ B : ↑ctx.L3, ctx.c3 B = c' ∧ v ∈ B.1 ∧ ctx.w c + B.1.card < ctx.w c')).card :=
            card_pos.mpr ⟨ctx.c3 A, mem_filter.mpr ⟨mem_univ _, hne, hvSA, Or.inl hcL'⟩⟩
          exact h1.trans (ctx.Hbonus_ge_light_and_heavy v c)
        rcases mem_union.mp (mem_inter.mp hP1).1 with hvF | hvAo
        · rw [if_pos hvF] at hTc; omega
        · have hs1 : 1 ≤ ctx.saved U v := card_pos.mpr ⟨co, mem_filter.mpr ⟨mem_univ co, hcoU, hvAo⟩⟩; omega
    have hBad_subP : Bad ⊆ ctx.P := union_subset ((inter_subset_left).trans ctx.hFsub) ((inter_subset_right).trans (filter_subset _ _))
    have hBad_le : Bad.card ≤ ctx.P.card - 4 := by
      have hc := card_le_card (union_subset (ctx.hAsub c0) hBad_subP)
      rw [card_union_of_disjoint (hBad_disj c0 hc0UL)] at hc; omega
    have hcount : ctx.F.card + (ctx.A co).card ≤ P0.card + Bad.card + ((ctx.F ∩ ctx.A co) ∩ P1).card := by
      have hu1 : ctx.F ∪ ctx.A co ⊆ P0 ∪ Bad := fun v hv => by
        have hvP : v ∈ ctx.P := by rcases mem_union.mp hv with h | h; exact ctx.hFsub h; exact ctx.hAsub co h
        have hq := ctx.P_q_le3 hvP
        by_cases hd0 : ctx.d4 v = 0
        · exact mem_union_left _ (mem_filter.mpr ⟨hvP, hd0⟩)
        · exact mem_union_right _ (mem_union_right _ (mem_inter.mpr ⟨hv, mem_filter.mpr ⟨hvP, by omega⟩⟩))
      have h1 : (ctx.F ∪ ctx.A co).card ≤ P0.card + ((ctx.F ∪ ctx.A co) ∩ P1).card := by
        have hsub : ctx.F ∪ ctx.A co ⊆ P0 ∪ ((ctx.F ∪ ctx.A co) ∩ P1) := fun v hv => by
          have hvP : v ∈ ctx.P := by rcases mem_union.mp hv with h | h; exact ctx.hFsub h; exact ctx.hAsub co h
          have hq := ctx.P_q_le3 hvP
          by_cases hd0 : ctx.d4 v = 0
          · exact mem_union_left _ (mem_filter.mpr ⟨hvP, hd0⟩)
          · exact mem_union_right _ (mem_inter.mpr ⟨hv, mem_filter.mpr ⟨hvP, by omega⟩⟩)
        exact (card_le_card hsub).trans (card_union_le _ _)
      have h2 : (ctx.F ∩ ctx.A co).card = ((ctx.F ∩ ctx.A co) ∩ P0).card + ((ctx.F ∩ ctx.A co) ∩ P1).card := by
        have hu : ((ctx.F ∩ ctx.A co) ∩ P0) ∪ ((ctx.F ∩ ctx.A co) ∩ P1) = ctx.F ∩ ctx.A co := by
          ext v; simp only [P0, P1, mem_union, mem_inter, mem_filter]; constructor
          · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
          · intro h; have hvP := ctx.hFsub h.1; have hq := ctx.P_q_le3 hvP
            by_cases hd0 : ctx.d4 v = 0; exact Or.inl ⟨h, hvP, hd0⟩; exact Or.inr ⟨h, hvP, by omega⟩
        have hd : Disjoint ((ctx.F ∩ ctx.A co) ∩ P0) ((ctx.F ∩ ctx.A co) ∩ P1) := disjoint_left.mpr fun v h0 h1 => by
          have := (mem_filter.mp (mem_inter.mp h0).2).2; have := (mem_filter.mp (mem_inter.mp h1).2).2; omega
        rw [← card_union_of_disjoint hd, hu]
      have h3 : ((ctx.F ∪ ctx.A co) ∩ P1).card + ((ctx.F ∩ ctx.A co) ∩ P0).card ≤ Bad.card := by
        have hd : Disjoint ((ctx.F ∪ ctx.A co) ∩ P1) ((ctx.F ∩ ctx.A co) ∩ P0) := disjoint_left.mpr fun v h1 h0 => by
          have := (mem_filter.mp (mem_inter.mp h1).2).2; have := (mem_filter.mp (mem_inter.mp h0).2).2; omega
        have hsub : ((ctx.F ∪ ctx.A co) ∩ P1) ∪ ((ctx.F ∩ ctx.A co) ∩ P0) ⊆ Bad :=
          union_subset subset_union_right (inter_subset_left.trans subset_union_left)
        rw [← card_union_of_disjoint hd]; exact card_le_card hsub
      have h4 := card_union_add_card_inter ctx.F (ctx.A co); omega
    have hFAP1_le : ((ctx.F ∩ ctx.A co) ∩ P1).card ≤ Bad.card :=
      card_le_card (inter_subset_left.trans subset_union_left)
    have hP6eq : ctx.P.card = 6 := by change 2 * P0.card + ctx.P.card ≤ 9 at h2W0; omega
    have hP0_1 : P0.card = 1 := by change 2 * P0.card + ctx.P.card ≤ 9 at h2W0; omega
    have hBad_2 : Bad.card = 2 := by omega
    have hF_2 : ctx.F.card = 2 := by omega
    have hFAP1_2 : ((ctx.F ∩ ctx.A co) ∩ P1).card = 2 := by omega
    have hF_eq_Bad : ctx.F = Bad := by
      have h1 : (ctx.F ∩ ctx.A co) ∩ P1 = ctx.F :=
        eq_of_subset_of_card_le (inter_subset_left.trans inter_subset_left) (by omega)
      have h2 : (ctx.F ∩ ctx.A co) ∩ P1 = Bad :=
        eq_of_subset_of_card_le (inter_subset_left.trans subset_union_left) (by omega)
      exact h1.symm.trans h2
    have hAc_eq : ∀ c ∈ UL, ctx.A c = ctx.P \ ctx.F := fun c hc => by
      have hsub : ctx.A c ⊆ ctx.P \ ctx.F := fun v hv =>
        mem_sdiff.mpr ⟨ctx.hAsub c hv, fun hF => disjoint_left.mp (hBad_disj c hc) hv (hF_eq_Bad ▸ hF)⟩
      have hAc4 : (ctx.A c).card = 4 := by have hW8 := hWc8_all c hc; have := h66.2 c (mem_inter.mp hc).2; dsimp only [W] at hW8; omega
      exact eq_of_subset_of_card_le hsub (by rw [card_sdiff_of_subset ctx.hFsub]; omega)
    have hP1_sub : P1 \ ctx.F ⊆ ctx.P \ ctx.F := sdiff_subset_sdiff (filter_subset _ _) Subset.rfl
    have hP1F_card : (P1 \ ctx.F).card = 3 := by
      have hu : P0 ∪ P1 = ctx.P := by
        ext v; simp only [P0, P1, mem_union, mem_filter]; constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro hv; have := ctx.P_q_le3 hv; by_cases h0 : ctx.d4 v = 0; exact Or.inl ⟨hv, h0⟩; exact Or.inr ⟨hv, by omega⟩
      have hd : Disjoint P0 P1 := disjoint_left.mpr fun v h0 h1 => by
        have := (mem_filter.mp h0).2; have := (mem_filter.mp h1).2; omega
      have hP1_5 : P1.card = 5 := by
        have hc : P0.card + P1.card = ctx.P.card := by rw [← card_union_of_disjoint hd, hu]
        omega
      have hF_subP1 : ctx.F ⊆ P1 := by
        have h1 : (ctx.F ∩ ctx.A co) ∩ P1 = ctx.F :=
          eq_of_subset_of_card_le (inter_subset_left.trans inter_subset_left) (by omega)
        rw [← h1]; exact inter_subset_right
      rw [card_sdiff_of_subset hF_subP1, hP1_5, hF_2]
    have ha_co1 : ctx.a co = 1 := by have := ctx.hw_ab co; have := h66.2 co hcoL; omega
    obtain ⟨Aco, hAco_eq⟩ := card_eq_one.mp (by rw [(ctx.card_B4_B3_eq_ab co).1]; exact ha_co1)
    have hAco_mem : Aco ∈ ctx.L3.attach.filter fun A => ctx.c3 A = co ∧ A.1.card = 4 := hAco_eq ▸ mem_singleton_self Aco
    have hP1F_sub : P1 \ ctx.F ⊆ Aco.1 ∩ ctx.P := fun v hv => by
      have hvP1 := (mem_sdiff.mp hv).1; have hvnF := (mem_sdiff.mp hv).2
      have hvP := (mem_filter.mp hvP1).1; have hd4 := (mem_filter.mp hvP1).2
      obtain ⟨b, hb⟩ := card_pos.mp (by omega : 0 < ctx.d4 v)
      obtain ⟨hbL, hb4, hvb⟩ := mem_filter.mp hb
      let A : ↑ctx.L3 := ⟨b, mem_filter.mpr ⟨hbL, by omega⟩⟩
      have hvSA : v ∈ ctx.S (ctx.c3 A) := by rw [ctx.hS_def]; exact mem_biUnion.mpr ⟨A, mem_filter.mpr ⟨mem_attach _ _, rfl⟩, hvb⟩
      have hcA_co : ctx.c3 A = co := by
        rcases ctx.hw_split (ctx.c3 A) with h4 | h6
        · have hcL' : ctx.c3 A ∈ ctx.Light := mem_filter.mpr ⟨mem_univ _, h4⟩
          by_cases hcU' : ctx.c3 A ∈ UL
          · exfalso; exact (ctx.hAval (ctx.c3 A) v ((hAc_eq (ctx.c3 A) hcU').symm ▸ mem_sdiff.mpr ⟨hvP, hvnF⟩)).1 hvSA
          · exact mem_singleton.mp (hco_eq ▸ mem_sdiff.mpr ⟨hcL', hcU'⟩)
        · exfalso; have ha0 := (h66.1 (ctx.c3 A) (mem_filter.mpr ⟨mem_univ _, h6⟩)).2
          have h1 : 1 ≤ (ctx.L3.attach.filter fun B => ctx.c3 B = ctx.c3 A ∧ B.1.card = 4).card :=
            card_pos.mpr ⟨A, mem_filter.mpr ⟨mem_attach _ _, rfl, hb4⟩⟩
          rw [(ctx.card_B4_B3_eq_ab (ctx.c3 A)).1] at h1; omega
      have hAeq : A = Aco := mem_singleton.mp (hAco_eq ▸ mem_filter.mpr ⟨mem_attach _ _, hcA_co, hb4⟩)
      exact mem_inter.mpr ⟨hAeq ▸ hvb, hvP⟩
    have hAco_L4 : Aco.1 ∈ ctx.L.filter fun b => b.card = 4 := mem_filter.mpr ⟨(mem_filter.mp Aco.2).1, (mem_filter.mp hAco_mem).2.2⟩
    rcases ctx.hF_blk Aco.1 hAco_L4 (by have := card_le_card hP1F_sub; omega) with heq | hge
    · omega
    · have := card_le_card hP1F_sub; omega
  · -- Case U.card = 3! Split on UH = 1 (UL = 2) vs UH = 0 (UL = 3)!
    have hU3 : U.card = 3 := by omega
    by_cases hUH1 : UH.card = 1
    · -- Subcase UH = 1, UL = 2: sumW = 51 tight, P.card <= 6, W cH1 = 8, W cH2 = 6, |Light \ UL| = 3!
      have hUL2 : UL.card = 2 := by omega
      have hsum51eq : ∑ x : Fin 7, ctx.W x = 51 := by omega
      have hP6 : ctx.P.card ≤ 6 := by by_contra hgt; have := ctx.sumW_P7 (by omega); omega
      have hLout3 : (ctx.Light \ UL).card = 3 := by rw [card_sdiff_of_subset inter_subset_right, hL5, hUL2]
      obtain ⟨cH, hcHUH⟩ := card_pos.mp (by omega : 0 < UH.card)
      have hcHU := (mem_inter.mp hcHUH).1; have hcHH := (mem_inter.mp hcHUH).2
      let cHo := if cH = cH1 then cH2 else cH1
      have hHeq' : ctx.Heavy = {cH, cHo} := by
        rw [hHeq]; rw [hHeq, mem_insert, mem_singleton] at hcHH
        rcases hcHH with rfl | rfl; simp [cHo]; simp [cHo, hHne.symm]; exact pair_comm cH1 cH
      have hHne' : cH ≠ cHo := by
        dsimp only [cHo]; rw [hHeq, mem_insert, mem_singleton] at hcHH
        rcases hcHH with rfl | rfl
        · simp [hHne]
        · simp [hHne.symm]
      have hcHoH : cHo ∈ ctx.Heavy := hHeq' ▸ mem_insert_of_mem (mem_singleton_self cHo)
      have hsumH14 : ∑ x ∈ ctx.Heavy, ctx.W x = 14 := by omega
      have hW_cH_8 : ctx.W cH = 8 := by
        rw [hHeq', sum_pair hHne'] at hsumH14
        have := hall8 cH hcHU; have : 6 ≤ ctx.W cHo := by have := (mem_filter.mp hcHoH).2; dsimp only [W]; omega
        omega
      have hW_cHo_6 : ctx.W cHo = 6 := by rw [hHeq', sum_pair hHne'] at hsumH14; omega
      have hwcHo_6 : ctx.w cHo = 6 := by have := (mem_filter.mp hcHoH).2; dsimp only [W] at hW_cHo_6; omega
      have haHo_0 : ctx.a cHo = 0 := by have := ctx.hw_ab cHo; omega
      have hwcH_le8 : ctx.w cH ≤ 8 := by dsimp only [W] at hW_cH_8; omega
      have hwcH_ge6 : 6 ≤ ctx.w cH := (mem_filter.mp hcHH).2
      have hWc8_all : ∀ c ∈ UL, ctx.W c = 8 := fun c hc => by
        by_contra hne8; have hge9 : 9 ≤ ctx.W c := by have := hall8 c (mem_inter.mp hc).1; omega
        have hsp := (add_sum_erase UL ctx.W hc).symm
        have her : (UL.erase c).card = 1 := by rw [card_erase_of_mem hc, hUL2]
        have hrest : 8 ≤ ∑ x ∈ UL.erase c, ctx.W x := by
          calc 8 = ∑ _x ∈ UL.erase c, 8 := by simp [her]
            _ ≤ ∑ x ∈ UL.erase c, ctx.W x := sum_le_sum fun x hx => hall8 x (mem_inter.mp (mem_of_mem_erase hx)).1
        have hspL : ∑ x ∈ ctx.Light, ctx.W x = ∑ x ∈ UL, ctx.W x + ∑ x ∈ ctx.Light \ UL, ctx.W x :=
          (sum_sdiff inter_subset_right).symm.trans (add_comm _ _)
        have hO21 : 21 ≤ ∑ x ∈ ctx.Light \ UL, ctx.W x := by
          calc 21 = ∑ _x ∈ ctx.Light \ UL, 7 := by simp [hLout3]
            _ ≤ ∑ x ∈ ctx.Light \ UL, ctx.W x := sum_le_sum fun x hx =>
                hK0 x (mem_sdiff.mp hx).1 (fun hU => (mem_sdiff.mp hx).2 (mem_inter.mpr ⟨hU, (mem_sdiff.mp hx).1⟩))
        omega
      have hSL : ∀ v, ((ctx.Light \ UL).filter fun o => v ∈ ctx.A o).card ≤ ctx.saved U v := fun v => ctx.savedL_le_saved U v
      have hAL_eq : ∑ o ∈ ctx.Light \ UL, (ctx.A o).card = ∑ v ∈ ctx.P, ((ctx.Light \ UL).filter fun o => v ∈ ctx.A o).card := ctx.sum_ALout_eq_sum_savedL U
      have hAL_bound : ∀ c ∈ UL, ∑ o ∈ ctx.Light \ UL, (ctx.A o).card ≤ (ctx.A c).card + 3 * (ctx.P.card - (ctx.A c).card) := fun c hc => by
        have hTc := ctx.peel_WL_eq8_K0_T1 hP5 hHpos hno hall8 hK0 hc (hWc8_all c hc)
        rw [hAL_eq]
        have hspP : ∑ v ∈ ctx.P, ((ctx.Light \ UL).filter fun o => v ∈ ctx.A o).card =
            ∑ v ∈ ctx.A c, ((ctx.Light \ UL).filter fun o => v ∈ ctx.A o).card +
            ∑ v ∈ ctx.P \ ctx.A c, ((ctx.Light \ UL).filter fun o => v ∈ ctx.A o).card :=
          (sum_sdiff (ctx.hAsub c)).symm.trans (add_comm _ _)
        have sA : ∑ v ∈ ctx.A c, ((ctx.Light \ UL).filter fun o => v ∈ ctx.A o).card ≤ (ctx.A c).card := by
          calc ∑ v ∈ ctx.A c, ((ctx.Light \ UL).filter fun o => v ∈ ctx.A o).card
              ≤ ∑ _v ∈ ctx.A c, 1 := sum_le_sum fun v hv => by have h1 := hSL v; have h2 := (hTc v hv).1; omega
            _ = (ctx.A c).card := by simp
        have sR : ∑ v ∈ ctx.P \ ctx.A c, ((ctx.Light \ UL).filter fun o => v ∈ ctx.A o).card ≤ 3 * (ctx.P \ ctx.A c).card := by
          calc ∑ v ∈ ctx.P \ ctx.A c, ((ctx.Light \ UL).filter fun o => v ∈ ctx.A o).card
              ≤ ∑ _v ∈ ctx.P \ ctx.A c, 3 := sum_le_sum fun v _ => (card_le_card (filter_subset _ _)).trans (by omega)
            _ = 3 * (ctx.P \ ctx.A c).card := by simp [mul_comm]
        rw [card_sdiff_of_subset (ctx.hAsub c)] at sR; omega
      have hAL_ge9 : 9 ≤ ∑ o ∈ ctx.Light \ UL, (ctx.A o).card := by
        calc 9 = ∑ _o ∈ ctx.Light \ UL, 3 := by simp [hLout3]
          _ ≤ ∑ o ∈ ctx.Light \ UL, (ctx.A o).card := sum_le_sum fun o ho => by
              have hoL := (mem_sdiff.mp ho).1; have hoU : o ∉ U := fun hU => (mem_sdiff.mp ho).2 (mem_inter.mpr ⟨hU, hoL⟩)
              have hWo7 := hK0 o hoL hoU; have := (mem_filter.mp hoL).2; dsimp only [W] at hWo7; omega
      have hP6eq : ctx.P.card = 6 := by have := hAL_bound c0 hc0UL; have := card_le_card (ctx.hAsub c0); omega
      have hwUL4 : ∀ c ∈ UL, ctx.w c = 4 := fun c hc => by
        have h1 := hAL_bound c hc; have hWc8 := hWc8_all c hc; have := (mem_filter.mp (mem_inter.mp hc).2).2
        dsimp only [W] at hWc8; omega
      have hAL_ge_wH : ctx.w cH + 3 ≤ ∑ o ∈ ctx.Light \ UL, (ctx.A o).card := by
        have hO21 : 21 ≤ ∑ o ∈ ctx.Light \ UL, ctx.W o := by
          calc 21 = ∑ _o ∈ ctx.Light \ UL, 7 := by simp [hLout3]
            _ ≤ ∑ o ∈ ctx.Light \ UL, ctx.W o := sum_le_sum fun o ho =>
                hK0 o (mem_sdiff.mp ho).1 (fun hU => (mem_sdiff.mp ho).2 (mem_inter.mpr ⟨hU, (mem_sdiff.mp ho).1⟩))
        have hspW : ∑ o ∈ ctx.Light \ UL, ctx.W o = ∑ o ∈ ctx.Light \ UL, ctx.w o + ∑ o ∈ ctx.Light \ UL, (ctx.A o).card := by
          simp only [W]; rw [sum_add_distrib]
        have hUL_w8 : ∑ x ∈ UL, ctx.w x = 8 := by
          have h1 : ∑ x ∈ UL, ctx.w x = ∑ _x ∈ UL, 4 := sum_congr rfl fun x hx => hwUL4 x hx
          rw [h1]; simp [hUL2]
        have hspL : ∑ x ∈ ctx.Light, ctx.w x = ∑ x ∈ UL, ctx.w x + ∑ x ∈ ctx.Light \ UL, ctx.w x :=
          (sum_sdiff inter_subset_right).symm.trans (add_comm _ _)
        have hspAll : ∑ x : Fin 7, ctx.w x = ∑ x ∈ ctx.Light, ctx.w x + ∑ x ∈ ctx.Heavy, ctx.w x := by
          conv_lhs => rw [← huLH]; rw [sum_union hdLH]
        rw [hHeq', sum_pair hHne'] at hspAll; omega
      have hA0_4 : (ctx.A c0).card = 4 := by have := hwUL4 c0 hc0UL; dsimp only [W] at hW0_8; omega
      have hwcH_le7 : ctx.w cH ≤ 7 := by have := hAL_bound c0 hc0UL; omega
      let Asav := (ctx.A c0).filter fun v => 1 ≤ ctx.saved U v
      have hAsav_ge : ctx.w cH - 3 ≤ Asav.card := by
        rw [hAL_eq] at hAL_ge_wH
        have hspP : ∑ v ∈ ctx.P, ((ctx.Light \ UL).filter fun o => v ∈ ctx.A o).card =
            ∑ v ∈ ctx.A c0, ((ctx.Light \ UL).filter fun o => v ∈ ctx.A o).card +
            ∑ v ∈ ctx.P \ ctx.A c0, ((ctx.Light \ UL).filter fun o => v ∈ ctx.A o).card :=
          (sum_sdiff (ctx.hAsub c0)).symm.trans (add_comm _ _)
        have sA : ∑ v ∈ ctx.A c0, ((ctx.Light \ UL).filter fun o => v ∈ ctx.A o).card ≤ Asav.card := by
          have hspA : ∑ v ∈ ctx.A c0, ((ctx.Light \ UL).filter fun o => v ∈ ctx.A o).card =
              ∑ v ∈ Asav, ((ctx.Light \ UL).filter fun o => v ∈ ctx.A o).card +
              ∑ v ∈ ctx.A c0 \ Asav, ((ctx.Light \ UL).filter fun o => v ∈ ctx.A o).card :=
            (sum_sdiff (filter_subset _ _)).symm.trans (add_comm _ _)
          have s1 : ∑ v ∈ Asav, ((ctx.Light \ UL).filter fun o => v ∈ ctx.A o).card ≤ Asav.card := by
            calc ∑ v ∈ Asav, ((ctx.Light \ UL).filter fun o => v ∈ ctx.A o).card
                ≤ ∑ _v ∈ Asav, 1 := sum_le_sum fun v hv => by have h1 := hSL v; have h2 := (hT1_0 v (mem_filter.mp hv).1).1; omega
              _ = Asav.card := by simp
          have s0 : ∑ v ∈ ctx.A c0 \ Asav, ((ctx.Light \ UL).filter fun o => v ∈ ctx.A o).card = 0 := sum_eq_zero fun v hv => by
            have h1 := hSL v
            by_contra hpos; exact (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨(mem_sdiff.mp hv).1, by omega⟩)
          omega
        have sR : ∑ v ∈ ctx.P \ ctx.A c0, ((ctx.Light \ UL).filter fun o => v ∈ ctx.A o).card ≤ 6 := by
          calc ∑ v ∈ ctx.P \ ctx.A c0, ((ctx.Light \ UL).filter fun o => v ∈ ctx.A o).card
              ≤ ∑ _v ∈ ctx.P \ ctx.A c0, 3 := sum_le_sum fun v _ => (card_le_card (filter_subset _ _)).trans (by omega)
            _ = 3 * (ctx.P \ ctx.A c0).card := by simp [mul_comm]
            _ = 6 := by rw [card_sdiff_of_subset (ctx.hAsub c0)]; omega
        omega
      let Asav1 := Asav.filter fun v => ctx.d4 v = 1
      have hAsav1_ge : ctx.w cH - 4 ≤ Asav1.card := by
        have hsub : Asav \ Asav1 ⊆ ctx.P.filter fun v => ctx.d4 v = 0 := fun v hv => by
          have hvA := (mem_filter.mp (mem_sdiff.mp hv).1).1; have hq := ctx.P_q_le3 (ctx.hAsub c0 hvA)
          refine mem_filter.mpr ⟨ctx.hAsub c0 hvA, ?_⟩
          by_contra hd0; exact (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨(mem_sdiff.mp hv).1, by omega⟩)
        have hsub1 : Asav1 ⊆ Asav := filter_subset _ _
        have hsd := card_sdiff_of_subset hsub1
        have hc := card_le_card hsub; have := card_le_card hsub1; omega
      have hAsav1_inH : ∀ v ∈ Asav1, ∃ A : ↑ctx.L3, ctx.c3 A = cH ∧ A.1.card = 4 ∧ v ∈ A.1 := fun v hv => by
        have hvS := (mem_filter.mp hv).1; have hd4 := (mem_filter.mp hv).2
        have hvA := (mem_filter.mp hvS).1; have hs1 := (mem_filter.mp hvS).2
        have hHb0 : ctx.Hbonus v c0 = 0 := by have := (hT1_0 v hvA).1; omega
        obtain ⟨b, hb⟩ := card_pos.mp (by omega : 0 < ctx.d4 v)
        obtain ⟨hbL, hb4, hvb⟩ := mem_filter.mp hb
        let A : ↑ctx.L3 := ⟨b, mem_filter.mpr ⟨hbL, by omega⟩⟩
        have hvSA : v ∈ ctx.S (ctx.c3 A) := by rw [ctx.hS_def]; exact mem_biUnion.mpr ⟨A, mem_filter.mpr ⟨mem_attach _ _, rfl⟩, hvb⟩
        have hcH_eq : ctx.c3 A = cH := by
          rcases ctx.hw_split (ctx.c3 A) with h4 | h6
          · exfalso; by_cases hxc : ctx.c3 A = c0
            · exact (ctx.hAval c0 v hvA).1 (hxc ▸ hvSA)
            · exact ctx.notMem_S_light_of_H0 hHb0 hxc h4 hvSA
          · have hH : ctx.c3 A ∈ ctx.Heavy := mem_filter.mpr ⟨mem_univ _, h6⟩
            rw [hHeq', mem_insert, mem_singleton] at hH
            rcases hH with h1 | h2; exact h1
            exfalso; have h1 : 1 ≤ (ctx.L3.attach.filter fun B => ctx.c3 B = cHo ∧ B.1.card = 4).card :=
              card_pos.mpr ⟨A, mem_filter.mpr ⟨mem_attach _ _, h2, hb4⟩⟩
            rw [(ctx.card_B4_B3_eq_ab cHo).1] at h1; omega
        exact ⟨A, hcH_eq, hb4, hvb⟩
      by_cases hwcH_6 : ctx.w cH = 6
      · have haH0 : ctx.a cH = 0 := by have := ctx.hw_ab cH; omega
        obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < Asav1.card)
        obtain ⟨A, hcA, hb4, _⟩ := hAsav1_inH v hv
        have h1 : 1 ≤ (ctx.L3.attach.filter fun B => ctx.c3 B = cH ∧ B.1.card = 4).card :=
          card_pos.mpr ⟨A, mem_filter.mpr ⟨mem_attach _ _, hcA, hb4⟩⟩
        rw [(ctx.card_B4_B3_eq_ab cH).1] at h1; omega
      · have hwcH_7 : ctx.w cH = 7 := by omega
        have haH1 : ctx.a cH = 1 := by have := ctx.hw_ab cH; omega
        obtain ⟨A7, hA7_eq⟩ := card_eq_one.mp (by rw [(ctx.card_B4_B3_eq_ab cH).1]; exact haH1)
        have hA7_mem : A7 ∈ ctx.L3.attach.filter fun A => ctx.c3 A = cH ∧ A.1.card = 4 := hA7_eq ▸ mem_singleton_self A7
        have hsubA7 : Asav1 ⊆ A7.1 ∩ ctx.P := fun v hv => by
          obtain ⟨A, hcA, hb4, hvb⟩ := hAsav1_inH v hv
          have hAeq : A = A7 := mem_singleton.mp (hA7_eq ▸ mem_filter.mpr ⟨mem_attach _ _, hcA, hb4⟩)
          exact mem_inter.mpr ⟨hAeq ▸ hvb, ctx.hAsub c0 (mem_filter.mp (mem_filter.mp hv).1).1⟩
        have hA7_L4 : A7.1 ∈ ctx.L.filter fun b => b.card = 4 := mem_filter.mpr ⟨(mem_filter.mp A7.2).1, (mem_filter.mp hA7_mem).2.2⟩
        have hF_disjA0 : Disjoint ctx.F (ctx.A c0) := disjoint_left.mpr fun v hvF hvA => by
          have hEq : Asav = ctx.A c0 := eq_of_subset_of_card_le (filter_subset _ _) (by omega)
          have hs1 := (mem_filter.mp (hEq.symm ▸ hvA)).2
          have := (hT1_0 v hvA).1; rw [if_pos hvF] at this; omega
        have hF_le2 : ctx.F.card ≤ 2 := by
          have hc := card_le_card (union_subset ctx.hFsub (ctx.hAsub c0))
          rw [card_union_of_disjoint hF_disjA0] at hc; omega
        rcases ctx.hF_blk A7.1 hA7_L4 (by have := card_le_card hsubA7; omega) with heq | hge
        · omega
        · have := card_le_card hsubA7; omega
    · -- Subcase UH = 0, UL = 3: U ⊆ Light, |Light \ UL| = 2, w cH1 + w cH2 ∈ {12, 13}!
      have hUH0 : UH.card = 0 := by omega
      have hUL3 : UL.card = 3 := by omega
      have hLout2 : (ctx.Light \ UL).card = 2 := by rw [card_sdiff_of_subset inter_subset_right, hL5, hUL3]
      have hHw_le13 : ctx.w cH1 + ctx.w cH2 ≤ 13 := by omega
      have hHw_ge12 : 12 ≤ ctx.w cH1 + ctx.w cH2 := by have := (mem_filter.mp hcH1_H).2; have := (mem_filter.mp hcH2_H).2; omega
      by_cases hHw12 : ctx.w cH1 + ctx.w cH2 = 12
      · -- (6, 6): a cH1 = a cH2 = 0, all Light w = 4, sumW ∈ {50, 51}!
        have h66 := ctx.profile_66_facts hH2 (by omega)
        have hA0_4 : (ctx.A c0).card = 4 := by have := h66.2 c0 hc0L; dsimp only [W] at hW0_8; omega
        have hP_le7 : ctx.P.card ≤ 7 := by by_contra hgt; have := ctx.sumW_P8 (by have := ctx.hP_le8; omega); omega
        have hP1_Ac_nd2 : ∀ c ∈ UL, ctx.W c = 8 → ∀ v ∈ ctx.A c, ctx.d4 v = 1 → v ∉ ctx.F ∧ ctx.saved U v = 0 ∧ ctx.need v ≤ 2 := fun c hc hWc8 v hvA hd4 => by
          have hTc := ctx.peel_WL_eq8_K0_T1 hP5 hHpos hno hall8 hK0 hc hWc8 v hvA
          have hHb1 : 1 ≤ ctx.Hbonus v c := by
            obtain ⟨b, hb⟩ := card_pos.mp (by omega : 0 < ctx.d4 v)
            obtain ⟨hbL, hb4, hvb⟩ := mem_filter.mp hb
            let A : ↑ctx.L3 := ⟨b, mem_filter.mpr ⟨hbL, by omega⟩⟩
            have hvSA : v ∈ ctx.S (ctx.c3 A) := by rw [ctx.hS_def]; exact mem_biUnion.mpr ⟨A, mem_filter.mpr ⟨mem_attach _ _, rfl⟩, hvb⟩
            have hcL' : ctx.w (ctx.c3 A) ≤ 4 := by
              rcases ctx.hw_split (ctx.c3 A) with h4 | h6; exact h4
              exfalso; have ha0 := (h66.1 (ctx.c3 A) (mem_filter.mpr ⟨mem_univ _, h6⟩)).2
              have h1 : 1 ≤ (ctx.L3.attach.filter fun B => ctx.c3 B = ctx.c3 A ∧ B.1.card = 4).card :=
                card_pos.mpr ⟨A, mem_filter.mpr ⟨mem_attach _ _, rfl, hb4⟩⟩
              rw [(ctx.card_B4_B3_eq_ab (ctx.c3 A)).1] at h1; omega
            have hne : ctx.c3 A ≠ c := fun h => (ctx.hAval c v hvA).1 (h ▸ hvSA)
            have h1 : 1 ≤ (univ.filter fun c' : Fin 7 => c' ≠ c ∧ v ∈ ctx.S c' ∧
                (ctx.w c' ≤ 4 ∨ ∃ B : ↑ctx.L3, ctx.c3 B = c' ∧ v ∈ B.1 ∧ ctx.w c + B.1.card < ctx.w c')).card :=
              card_pos.mpr ⟨ctx.c3 A, mem_filter.mpr ⟨mem_univ _, hne, hvSA, Or.inl hcL'⟩⟩
            exact h1.trans (ctx.Hbonus_ge_light_and_heavy v c)
          have hnF : v ∉ ctx.F := fun hF => by rw [if_pos hF] at hTc; omega
          have hs0 : ctx.saved U v = 0 := by omega
          have hnd_le3 : ctx.need v ≤ 3 := by
            have hps := ctx.pastA_add_saved (mem_inter.mp hc).1 hvA
            have hp_le : ctx.pastA U c v ≤ (U.erase c).card :=
              card_le_card fun x hx => mem_erase.mpr ⟨(mem_filter.mp hx).2.1, (mem_filter.mp hx).1⟩
            rw [card_erase_of_mem (mem_inter.mp hc).1] at hp_le; omega
          have h12 := ctx.deg12 v
          have hnd := ctx.hneed_def v; rw [if_pos (ctx.hAsub c hvA), if_neg hnF] at hnd
          change ctx.need v = ctx.d2 v - 5 at hnd
          exact ⟨hnF, hs0, by omega⟩
        by_cases hP7eq : ctx.P.card = 7
        · -- P.card = 7: sumW = 50 tight => A cH1 = A cH2 = ∅, W c = 8 for ALL c ∈ UL, so ALL v ∈ P1 have need <= 2, P0 has need <= 5 => sum <= 2*7 + 3*W0 <= 17 < 18!
          have hsum50 := ctx.sumW_P7 (by omega)
          have hsum50eq : ∑ x : Fin 7, ctx.W x = 50 := by omega
          have hsumH12 : ∑ x ∈ ctx.Heavy, ctx.W x = 12 := by omega
          have hAH_empty : ∀ x ∈ ctx.Heavy, ctx.A x = ∅ := fun x hx => by
            by_contra hne; obtain ⟨u, hu⟩ := nonempty_iff_ne_empty.mpr hne
            have h1 : 1 ≤ (ctx.A x).card := card_pos.mpr ⟨u, hu⟩
            have hsp := (add_sum_erase ctx.Heavy ctx.W hx).symm
            have hrest : 6 ≤ ∑ y ∈ ctx.Heavy.erase x, ctx.W y := by
              have her : (ctx.Heavy.erase x).card = 1 := by rw [card_erase_of_mem hx, hH2]
              calc 6 = ∑ _y ∈ ctx.Heavy.erase x, 6 := by simp [her]
                _ ≤ ∑ y ∈ ctx.Heavy.erase x, ctx.W y := sum_le_sum fun y hy => by
                    have := (mem_filter.mp (mem_of_mem_erase hy)).2; dsimp only [W]; omega
            have := (mem_filter.mp hx).2; have hWx : ctx.W x = ctx.w x + (ctx.A x).card := rfl; omega
          have hWc8_all : ∀ c ∈ UL, ctx.W c = 8 := fun c hc => by
            by_contra hne8; have hge9 : 9 ≤ ctx.W c := by have := hall8 c (mem_inter.mp hc).1; omega
            have hsp := (add_sum_erase UL ctx.W hc).symm
            have her : (UL.erase c).card = 2 := by rw [card_erase_of_mem hc, hUL3]
            have hrest : 16 ≤ ∑ x ∈ UL.erase c, ctx.W x := by
              calc 16 = ∑ _x ∈ UL.erase c, 8 := by simp [her]
                _ ≤ ∑ x ∈ UL.erase c, ctx.W x := sum_le_sum fun x hx => hall8 x (mem_inter.mp (mem_of_mem_erase hx)).1
            have hspL : ∑ x ∈ ctx.Light, ctx.W x = ∑ x ∈ UL, ctx.W x + ∑ x ∈ ctx.Light \ UL, ctx.W x :=
              (sum_sdiff inter_subset_right).symm.trans (add_comm _ _)
            have hO14 : 14 ≤ ∑ x ∈ ctx.Light \ UL, ctx.W x := by
              calc 14 = ∑ _x ∈ ctx.Light \ UL, 7 := by simp [hLout2]
                _ ≤ ∑ x ∈ ctx.Light \ UL, ctx.W x := sum_le_sum fun x hx =>
                    hK0 x (mem_sdiff.mp hx).1 (fun hU => (mem_sdiff.mp hx).2 (mem_inter.mpr ⟨hU, (mem_sdiff.mp hx).1⟩))
            omega
          let P0 := ctx.P.filter fun v => ctx.d4 v = 0
          have hspP : ∑ v ∈ ctx.P, ctx.need v = ∑ v ∈ P0, ctx.need v + ∑ v ∈ ctx.P \ P0, ctx.need v :=
            (sum_sdiff (filter_subset _ _)).symm.trans (add_comm _ _)
          have s0 : ∑ v ∈ P0, ctx.need v ≤ 5 * P0.card := by
            calc ∑ v ∈ P0, ctx.need v ≤ ∑ _v ∈ P0, 5 := sum_le_sum fun v hv => by
                  rw [← ctx.hAdeg v (mem_filter.mp hv).1]
                  have hsub : (univ.filter fun x : Fin 7 => v ∈ ctx.A x) ⊆ ctx.Light := fun x hx => by
                    rcases ctx.hw_split x with h4 | h6; exact mem_filter.mpr ⟨mem_univ x, h4⟩
                    exfalso; have hA := (mem_filter.mp hx).2; rw [hAH_empty x (mem_filter.mpr ⟨mem_univ x, h6⟩)] at hA; exact notMem_empty v hA
                  exact (card_le_card hsub).trans (by omega)
              _ = 5 * P0.card := by simp [mul_comm]
          have s1 : ∑ v ∈ ctx.P \ P0, ctx.need v ≤ 2 * (ctx.P \ P0).card := by
            calc ∑ v ∈ ctx.P \ P0, ctx.need v ≤ ∑ _v ∈ ctx.P \ P0, 2 := sum_le_sum fun v hv => by
                  have hvP := (mem_sdiff.mp hv).1
                  have hd4_1 : ctx.d4 v = 1 := by
                    have hq := ctx.P_q_le3 hvP; by_contra hne1; exact (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨hvP, by omega⟩)
                  by_cases hex : ∃ c ∈ UL, v ∈ ctx.A c
                  · obtain ⟨c, hc, hvA⟩ := hex; exact (hP1_Ac_nd2 c hc (hWc8_all c hc) v hvA hd4_1).2.2
                  · push Not at hex; rw [← ctx.hAdeg v hvP]
                    have hsub : (univ.filter fun x : Fin 7 => v ∈ ctx.A x) ⊆ ctx.Light \ UL := fun x hx => by
                      rcases ctx.hw_split x with h4 | h6
                      · refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ x, h4⟩, fun hxU => hex x hxU (mem_filter.mp hx).2⟩
                      · exfalso; have hA := (mem_filter.mp hx).2; rw [hAH_empty x (mem_filter.mpr ⟨mem_univ x, h6⟩)] at hA; exact notMem_empty v hA
                    exact (card_le_card hsub).trans (by omega)
              _ = 2 * (ctx.P \ P0).card := by simp [mul_comm]
          have hP0_sub : P0 ⊆ ctx.P := filter_subset _ _
          rw [card_sdiff_of_subset hP0_sub] at s1
          have hP0_le : P0.card ≤ ctx.P.card := card_le_card hP0_sub
          change 2 * P0.card + ctx.P.card ≤ 9 at h2W0; omega
        · -- P.card <= 6! Use need v + 1_F <= 2 (A c0 ∩ P1), <= 4 (A c0 ∩ P0), <= 4 ((P \ A c0) ∩ P1), <= 6 ((P \ A c0) ∩ P0)!
          have hP6 : ctx.P.card ≤ 6 := by omega
          have hsum_add : ∑ v ∈ ctx.P, (ctx.need v + if v ∈ ctx.F then 1 else 0) = (∑ x : Fin 7, ctx.W x - 32) + ctx.F.card := by
            rw [sum_add_distrib, hsum_need_eq, sum_boole, Nat.cast_id]
            congr 2; ext v; simp only [mem_filter, and_iff_right_iff_imp]; exact fun h => ctx.hFsub h
          have hspP : ∑ v ∈ ctx.P, (ctx.need v + if v ∈ ctx.F then 1 else 0) =
              ∑ v ∈ ctx.A c0, (ctx.need v + if v ∈ ctx.F then 1 else 0) +
              ∑ v ∈ ctx.P \ ctx.A c0, (ctx.need v + if v ∈ ctx.F then 1 else 0) :=
            (sum_sdiff (ctx.hAsub c0)).symm.trans (add_comm _ _)
          let P0 := ctx.P.filter fun v => ctx.d4 v = 0
          let A0_0 := (ctx.A c0).filter fun v => ctx.d4 v = 0
          let R0 := (ctx.P \ ctx.A c0).filter fun v => ctx.d4 v = 0
          have sA : ∑ v ∈ ctx.A c0, (ctx.need v + if v ∈ ctx.F then 1 else 0) ≤ 2 * (ctx.A c0).card + 2 * A0_0.card := by
            have hsp : ∑ v ∈ ctx.A c0, (ctx.need v + if v ∈ ctx.F then 1 else 0) =
                ∑ v ∈ A0_0, (ctx.need v + if v ∈ ctx.F then 1 else 0) +
                ∑ v ∈ ctx.A c0 \ A0_0, (ctx.need v + if v ∈ ctx.F then 1 else 0) :=
              (sum_sdiff (filter_subset _ _)).symm.trans (add_comm _ _)
            have s0 : ∑ v ∈ A0_0, (ctx.need v + if v ∈ ctx.F then 1 else 0) ≤ 4 * A0_0.card := by
              calc ∑ v ∈ A0_0, (ctx.need v + if v ∈ ctx.F then 1 else 0) ≤ ∑ _v ∈ A0_0, 4 := sum_le_sum fun v hv => by
                    have hvA := (mem_filter.mp hv).1; have hps := ctx.pastA_add_saved hc0U hvA
                    have hp_le : ctx.pastA U c0 v ≤ (U.erase c0).card :=
                      card_le_card fun x hx => mem_erase.mpr ⟨(mem_filter.mp hx).2.1, (mem_filter.mp hx).1⟩
                    rw [card_erase_of_mem hc0U] at hp_le; have ht := (hT1_0 v hvA).1; omega
                _ = 4 * A0_0.card := by simp [mul_comm]
            have s1 : ∑ v ∈ ctx.A c0 \ A0_0, (ctx.need v + if v ∈ ctx.F then 1 else 0) ≤ 2 * (ctx.A c0 \ A0_0).card := by
              calc ∑ v ∈ ctx.A c0 \ A0_0, (ctx.need v + if v ∈ ctx.F then 1 else 0) ≤ ∑ _v ∈ ctx.A c0 \ A0_0, 2 := sum_le_sum fun v hv => by
                    have hvA := (mem_sdiff.mp hv).1
                    have hd4_1 : ctx.d4 v = 1 := by
                      have hq := ctx.P_q_le3 (ctx.hAsub c0 hvA); by_contra hne1; exact (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨hvA, by omega⟩)
                    have hch := hP1_Ac_nd2 c0 hc0UL hW0_8 v hvA hd4_1; rw [if_neg hch.1]; omega
                _ = 2 * (ctx.A c0 \ A0_0).card := by simp [mul_comm]
            have hA00_sub : A0_0 ⊆ ctx.A c0 := filter_subset _ _
            rw [card_sdiff_of_subset hA00_sub] at s1
            have := card_le_card hA00_sub; omega
          have sR : ∑ v ∈ ctx.P \ ctx.A c0, (ctx.need v + if v ∈ ctx.F then 1 else 0) ≤ 4 * (ctx.P \ ctx.A c0).card + 3 * R0.card := by
            have hsp : ∑ v ∈ ctx.P \ ctx.A c0, (ctx.need v + if v ∈ ctx.F then 1 else 0) =
                ∑ v ∈ R0, (ctx.need v + if v ∈ ctx.F then 1 else 0) +
                ∑ v ∈ (ctx.P \ ctx.A c0) \ R0, (ctx.need v + if v ∈ ctx.F then 1 else 0) :=
              (sum_sdiff (filter_subset _ _)).symm.trans (add_comm _ _)
            have s0 : ∑ v ∈ R0, (ctx.need v + if v ∈ ctx.F then 1 else 0) ≤ 7 * R0.card := by
              calc ∑ v ∈ R0, (ctx.need v + if v ∈ ctx.F then 1 else 0) ≤ ∑ _v ∈ R0, 7 := sum_le_sum fun v hv => by
                    have hvP := (mem_sdiff.mp (mem_filter.mp hv).1).1
                    have hnd := ctx.hneed_def v; rw [if_pos hvP] at hnd
                    change ctx.need v = if v ∈ ctx.F then ctx.d2 v - 6 else ctx.d2 v - 5 at hnd
                    have h12 := ctx.deg12 v; split_ifs at hnd ⊢ <;> omega
                _ = 7 * R0.card := by simp [mul_comm]
            have s1 : ∑ v ∈ (ctx.P \ ctx.A c0) \ R0, (ctx.need v + if v ∈ ctx.F then 1 else 0) ≤ 4 * ((ctx.P \ ctx.A c0) \ R0).card := by
              calc ∑ v ∈ (ctx.P \ ctx.A c0) \ R0, (ctx.need v + if v ∈ ctx.F then 1 else 0) ≤ ∑ _v ∈ (ctx.P \ ctx.A c0) \ R0, 4 := sum_le_sum fun v hv => by
                    have hvR := (mem_sdiff.mp hv).1; have hvP := (mem_sdiff.mp hvR).1
                    have hd4_1 : ctx.d4 v = 1 := by
                      have hq := ctx.P_q_le3 hvP; by_contra hne1; exact (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨hvR, by omega⟩)
                    have h12 := ctx.deg12 v; have hnd := ctx.hneed_def v; rw [if_pos hvP] at hnd
                    change ctx.need v = if v ∈ ctx.F then ctx.d2 v - 6 else ctx.d2 v - 5 at hnd
                    split_ifs at hnd ⊢ <;> omega
                _ = 4 * ((ctx.P \ ctx.A c0) \ R0).card := by simp [mul_comm]
            have hR0_sub : R0 ⊆ ctx.P \ ctx.A c0 := filter_subset _ _
            rw [card_sdiff_of_subset hR0_sub] at s1
            have := card_le_card hR0_sub; omega
          have hP0_sum : A0_0.card + R0.card = P0.card := by
            have hu : A0_0 ∪ R0 = P0 := by
              ext v; simp only [A0_0, R0, P0, mem_union, mem_filter, mem_sdiff]
              constructor
              · rintro (⟨hA, h0⟩ | ⟨⟨hP, _⟩, h0⟩); exact ⟨ctx.hAsub c0 hA, h0⟩; exact ⟨hP, h0⟩
              · rintro ⟨hP, h0⟩; by_cases hA : v ∈ ctx.A c0; exact Or.inl ⟨hA, h0⟩; exact Or.inr ⟨⟨hP, hA⟩, h0⟩
            have hd : Disjoint A0_0 R0 := disjoint_left.mpr fun v h1 h2 => (mem_sdiff.mp (mem_filter.mp h2).1).2 (mem_filter.mp h1).1
            rw [← card_union_of_disjoint hd, hu]
          rw [card_sdiff_of_subset (ctx.hAsub c0)] at sR
          change 2 * P0.card + ctx.P.card ≤ 9 at h2W0
          omega
      · -- (7, 6): sumW = 51 tight, P.card <= 6, A cH1 = A cH2 = ∅, W c = 8 for ALL c ∈ UL!
        have hHw13 : ctx.w cH1 + ctx.w cH2 = 13 := by omega
        have hsum51eq : ∑ x : Fin 7, ctx.W x = 51 := by omega
        have hP6 : ctx.P.card ≤ 6 := by by_contra hgt; have := ctx.sumW_P7 (by omega); omega
        have hsumH13 : ∑ x ∈ ctx.Heavy, ctx.W x = 13 := by omega
        have hAH_empty : ∀ x ∈ ctx.Heavy, ctx.A x = ∅ := fun x hx => by
          by_contra hne; obtain ⟨u, hu⟩ := nonempty_iff_ne_empty.mpr hne
          have h1 : 1 ≤ (ctx.A x).card := card_pos.mpr ⟨u, hu⟩
          have hsp := (add_sum_erase ctx.Heavy ctx.W hx).symm
          have hspw := (add_sum_erase ctx.Heavy ctx.w hx).symm
          have hrest : ∑ y ∈ ctx.Heavy.erase x, ctx.w y ≤ ∑ y ∈ ctx.Heavy.erase x, ctx.W y :=
            sum_le_sum fun y _ => by dsimp only [W]; omega
          have hWx : ctx.W x = ctx.w x + (ctx.A x).card := rfl; omega
        have hWc8_all : ∀ c ∈ UL, ctx.W c = 8 := fun c hc => by
          by_contra hne8; have hge9 : 9 ≤ ctx.W c := by have := hall8 c (mem_inter.mp hc).1; omega
          have hsp := (add_sum_erase UL ctx.W hc).symm
          have her : (UL.erase c).card = 2 := by rw [card_erase_of_mem hc, hUL3]
          have hrest : 16 ≤ ∑ x ∈ UL.erase c, ctx.W x := by
            calc 16 = ∑ _x ∈ UL.erase c, 8 := by simp [her]
              _ ≤ ∑ x ∈ UL.erase c, ctx.W x := sum_le_sum fun x hx => hall8 x (mem_inter.mp (mem_of_mem_erase hx)).1
          have hspL : ∑ x ∈ ctx.Light, ctx.W x = ∑ x ∈ UL, ctx.W x + ∑ x ∈ ctx.Light \ UL, ctx.W x :=
            (sum_sdiff inter_subset_right).symm.trans (add_comm _ _)
          have hO14 : 14 ≤ ∑ x ∈ ctx.Light \ UL, ctx.W x := by
            calc 14 = ∑ _x ∈ ctx.Light \ UL, 7 := by simp [hLout2]
              _ ≤ ∑ x ∈ ctx.Light \ UL, ctx.W x := sum_le_sum fun x hx =>
                  hK0 x (mem_sdiff.mp hx).1 (fun hU => (mem_sdiff.mp hx).2 (mem_inter.mpr ⟨hU, (mem_sdiff.mp hx).1⟩))
          omega
        let c7 := if ctx.w cH1 = 7 then cH1 else cH2
        have hw7 : ctx.w c7 = 7 := by
          have := (mem_filter.mp hcH1_H).2; have := (mem_filter.mp hcH2_H).2
          dsimp only [c7]; split_ifs <;> omega
        have ha7 : ctx.a c7 = 1 := by have := ctx.hw_ab c7; omega
        obtain ⟨A7, hA7_eq⟩ := card_eq_one.mp (by rw [(ctx.card_B4_B3_eq_ab c7).1]; exact ha7)
        have hA7_mem : A7 ∈ ctx.L3.attach.filter fun A => ctx.c3 A = c7 ∧ A.1.card = 4 := hA7_eq ▸ mem_singleton_self A7
        let P0 := ctx.P.filter fun v => ctx.d4 v = 0
        let B7P := A7.1 ∩ ctx.P
        have hB7P_subP : B7P ⊆ ctx.P := inter_subset_right
        have hB7P_d4 : ∀ v ∈ B7P, ctx.d4 v = 1 := fun v hv => by
          have hvP := (mem_inter.mp hv).2; have hq := ctx.P_q_le3 hvP
          have h1 : 1 ≤ ctx.d4 v := card_pos.mpr ⟨A7.1, mem_filter.mpr ⟨(mem_filter.mp A7.2).1, (mem_filter.mp hA7_mem).2.2, (mem_inter.mp hv).1⟩⟩
          omega
        have hd_P0_B7 : Disjoint P0 B7P := disjoint_left.mpr fun v h0 h7 => by
          have := (mem_filter.mp h0).2; have := hB7P_d4 v h7; omega
        have hsum_add : ∑ v ∈ ctx.P, (ctx.need v + if v ∈ ctx.F then 1 else 0) = 19 + ctx.F.card := by
          rw [sum_add_distrib, hsum_need_eq, hsum51eq, sum_boole, Nat.cast_id]
          congr 2; ext v; simp only [mem_filter, and_iff_right_iff_imp]; exact fun h => ctx.hFsub h
        have hsp1 : ∑ v ∈ ctx.P, (ctx.need v + if v ∈ ctx.F then 1 else 0) =
            ∑ v ∈ P0 ∪ B7P, (ctx.need v + if v ∈ ctx.F then 1 else 0) +
            ∑ v ∈ ctx.P \ (P0 ∪ B7P), (ctx.need v + if v ∈ ctx.F then 1 else 0) :=
          (sum_sdiff (union_subset (filter_subset _ _) hB7P_subP)).symm.trans (add_comm _ _)
        have s_hi : ∑ v ∈ P0 ∪ B7P, (ctx.need v + if v ∈ ctx.F then 1 else 0) ≤ 4 * (P0.card + B7P.card) := by
          rw [← card_union_of_disjoint hd_P0_B7]
          calc ∑ v ∈ P0 ∪ B7P, (ctx.need v + if v ∈ ctx.F then 1 else 0) ≤ ∑ _v ∈ P0 ∪ B7P, 4 := sum_le_sum fun v hv => by
                rcases mem_union.mp hv with h0 | h7
                · have hvP := (mem_filter.mp h0).1
                  by_cases hex : ∃ c ∈ UL, v ∈ ctx.A c
                  · obtain ⟨c, hc, hvA⟩ := hex
                    have hTc := ctx.peel_WL_eq8_K0_T1 hP5 hHpos hno hall8 hK0 hc (hWc8_all c hc) v hvA
                    have hps := ctx.pastA_add_saved (mem_inter.mp hc).1 hvA
                    have hp_le : ctx.pastA U c v ≤ (U.erase c).card :=
                      card_le_card fun x hx => mem_erase.mpr ⟨(mem_filter.mp hx).2.1, (mem_filter.mp hx).1⟩
                    rw [card_erase_of_mem (mem_inter.mp hc).1] at hp_le; omega
                  · push Not at hex
                    have hnd2 : ctx.need v ≤ 2 := by
                      rw [← ctx.hAdeg v hvP]
                      have hsub : (univ.filter fun x : Fin 7 => v ∈ ctx.A x) ⊆ ctx.Light \ UL := fun x hx => by
                        rcases ctx.hw_split x with h4 | h6
                        · exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ x, h4⟩, fun hxU => hex x hxU (mem_filter.mp hx).2⟩
                        · exfalso; have hA := (mem_filter.mp hx).2; rw [hAH_empty x (mem_filter.mpr ⟨mem_univ x, h6⟩)] at hA; exact notMem_empty v hA
                      exact (card_le_card hsub).trans (by omega)
                    split_ifs <;> omega
                · have hvP := (mem_inter.mp h7).2; have hd4 := hB7P_d4 v h7; have h12 := ctx.deg12 v
                  have hnd := ctx.hneed_def v; rw [if_pos hvP] at hnd
                  change ctx.need v = if v ∈ ctx.F then ctx.d2 v - 6 else ctx.d2 v - 5 at hnd
                  split_ifs at hnd ⊢ <;> omega
            _ = 4 * (P0 ∪ B7P).card := by simp [mul_comm]
        have s_lo : ∑ v ∈ ctx.P \ (P0 ∪ B7P), (ctx.need v + if v ∈ ctx.F then 1 else 0) ≤ 2 * (ctx.P \ (P0 ∪ B7P)).card := by
          calc ∑ v ∈ ctx.P \ (P0 ∪ B7P), (ctx.need v + if v ∈ ctx.F then 1 else 0) ≤ ∑ _v ∈ ctx.P \ (P0 ∪ B7P), 2 := sum_le_sum fun v hv => by
                have hvP := (mem_sdiff.mp hv).1; have hnot := (mem_sdiff.mp hv).2
                have hd4_1 : ctx.d4 v = 1 := by
                  have hq := ctx.P_q_le3 hvP; by_contra hne1; exact hnot (mem_union_left _ (mem_filter.mpr ⟨hvP, by omega⟩))
                have hvnA7 : v ∉ A7.1 := fun h => hnot (mem_union_right _ (mem_inter.mpr ⟨h, hvP⟩))
                have h12 := ctx.deg12 v; have hnd := ctx.hneed_def v; rw [if_pos hvP] at hnd
                change ctx.need v = if v ∈ ctx.F then ctx.d2 v - 6 else ctx.d2 v - 5 at hnd
                by_cases hex : ∃ c ∈ UL, v ∈ ctx.A c
                · obtain ⟨c, hc, hvA⟩ := hex
                  have hTc := ctx.peel_WL_eq8_K0_T1 hP5 hHpos hno hall8 hK0 hc (hWc8_all c hc) v hvA
                  have hHb1 : 1 ≤ ctx.Hbonus v c := by
                    obtain ⟨b, hb⟩ := card_pos.mp (by omega : 0 < ctx.d4 v)
                    obtain ⟨hbL, hb4, hvb⟩ := mem_filter.mp hb
                    let A : ↑ctx.L3 := ⟨b, mem_filter.mpr ⟨hbL, by omega⟩⟩
                    have hvSA : v ∈ ctx.S (ctx.c3 A) := by rw [ctx.hS_def]; exact mem_biUnion.mpr ⟨A, mem_filter.mpr ⟨mem_attach _ _, rfl⟩, hvb⟩
                    have hcL' : ctx.w (ctx.c3 A) ≤ 4 := by
                      rcases ctx.hw_split (ctx.c3 A) with h4 | h6; exact h4
                      exfalso; have hxH : ctx.c3 A ∈ ctx.Heavy := mem_filter.mpr ⟨mem_univ _, h6⟩
                      by_cases h7 : ctx.c3 A = c7
                      · have hAeq : A = A7 := mem_singleton.mp (hA7_eq ▸ mem_filter.mpr ⟨mem_attach _ _, h7, hb4⟩)
                        exact hvnA7 (hAeq ▸ hvb)
                      · have ha0 : ctx.a (ctx.c3 A) = 0 := by
                          rw [hHeq, mem_insert, mem_singleton] at hxH
                          have hw_c : ctx.w (ctx.c3 A) = 6 := by
                            have := (mem_filter.mp hcH1_H).2; have := (mem_filter.mp hcH2_H).2
                            dsimp only [c7] at h7
                            rcases hxH with h1 | h2
                            · rw [h1] at h7 ⊢; split_ifs at h7; exact absurd rfl h7; omega
                            · rw [h2] at h7 ⊢; split_ifs at h7; omega; exact absurd rfl h7
                          have := ctx.hw_ab (ctx.c3 A); omega
                        have h1 : 1 ≤ (ctx.L3.attach.filter fun B => ctx.c3 B = ctx.c3 A ∧ B.1.card = 4).card :=
                          card_pos.mpr ⟨A, mem_filter.mpr ⟨mem_attach _ _, rfl, hb4⟩⟩
                        rw [(ctx.card_B4_B3_eq_ab (ctx.c3 A)).1] at h1; omega
                    have hne : ctx.c3 A ≠ c := fun h => (ctx.hAval c v hvA).1 (h ▸ hvSA)
                    have h1 : 1 ≤ (univ.filter fun c' : Fin 7 => c' ≠ c ∧ v ∈ ctx.S c' ∧
                        (ctx.w c' ≤ 4 ∨ ∃ B : ↑ctx.L3, ctx.c3 B = c' ∧ v ∈ B.1 ∧ ctx.w c + B.1.card < ctx.w c')).card :=
                      card_pos.mpr ⟨ctx.c3 A, mem_filter.mpr ⟨mem_univ _, hne, hvSA, Or.inl hcL'⟩⟩
                    exact h1.trans (ctx.Hbonus_ge_light_and_heavy v c)
                  have hnF : v ∉ ctx.F := fun hF => by rw [if_pos hF] at hTc; omega
                  have hs0 : ctx.saved U v = 0 := by omega
                  have hps := ctx.pastA_add_saved (mem_inter.mp hc).1 hvA
                  have hp_le : ctx.pastA U c v ≤ (U.erase c).card :=
                    card_le_card fun x hx => mem_erase.mpr ⟨(mem_filter.mp hx).2.1, (mem_filter.mp hx).1⟩
                  rw [card_erase_of_mem (mem_inter.mp hc).1] at hp_le
                  rw [if_neg hnF] at hnd ⊢; omega
                · push Not at hex
                  have hnd2 : ctx.need v ≤ 2 := by
                    rw [← ctx.hAdeg v hvP]
                    have hsub : (univ.filter fun x : Fin 7 => v ∈ ctx.A x) ⊆ ctx.Light \ UL := fun x hx => by
                      rcases ctx.hw_split x with h4 | h6
                      · exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ x, h4⟩, fun hxU => hex x hxU (mem_filter.mp hx).2⟩
                      · exfalso; have hA := (mem_filter.mp hx).2; rw [hAH_empty x (mem_filter.mpr ⟨mem_univ x, h6⟩)] at hA; exact notMem_empty v hA
                    exact (card_le_card hsub).trans (by omega)
                  split_ifs at hnd ⊢ <;> omega
            _ = 2 * (ctx.P \ (P0 ∪ B7P)).card := by simp [mul_comm]
        have hsubU : P0 ∪ B7P ⊆ ctx.P := union_subset (filter_subset _ _) hB7P_subP
        have hUcard : (P0 ∪ B7P).card = P0.card + B7P.card := card_union_of_disjoint hd_P0_B7
        have hUleP : P0.card + B7P.card ≤ ctx.P.card := by rw [← hUcard]; exact card_le_card hsubU
        rw [card_sdiff_of_subset hsubU, hUcard] at s_lo
        change 2 * P0.card + ctx.P.card ≤ 9 at h2W0
        have hB7P_le4 : B7P.card ≤ 4 := (card_le_card inter_subset_left).trans (by have := (mem_filter.mp hA7_mem).2.2; omega)
        have hB7P_ge3 : 3 ≤ B7P.card := by omega
        have hA7_L4 : A7.1 ∈ ctx.L.filter fun b => b.card = 4 := mem_filter.mpr ⟨(mem_filter.mp A7.2).1, (mem_filter.mp hA7_mem).2.2⟩
        rcases ctx.hF_blk A7.1 hA7_L4 (by change 2 ≤ B7P.card; omega) with heq | hge
        · omega
        · change B7P.card + 1 ≤ ctx.F.card at hge; omega


lemma peel_WL_eq8_K0 (ctx : CtxH1) {U : Finset (Fin 7)} (hP5 : 5 ≤ ctx.P.card)
    (hHpos : 1 ≤ ctx.Heavy.card) (hno : ∀ c ∈ U, ¬ ctx.CanLast U c)
    (hall8 : ∀ c ∈ U, 8 ≤ ctx.W c) {c0 : Fin 7} (hc0U : c0 ∈ U) (hc0L : c0 ∈ ctx.Light)
    (hW0_8 : ctx.W c0 = 8) (hK0 : ∀ c ∈ ctx.Light, c ∉ U → 7 ≤ ctx.W c) : False := by
  by_cases hH1 : ctx.Heavy.card = 1
  · exact ctx.peel_WL_eq8_K0_H1 hP5 hH1 hno hall8 hc0U hc0L hW0_8 hK0
  · have hH2 : ctx.Heavy.card = 2 := by have := ctx.heavy_le; have : ctx.n3 ≤ 4 := ctx.hn3_hi; omega
    by_cases hU1 : U.card = 1
    · exact ctx.peel_WL_eq8_K0_H2_U1 hP5 hH2 hU1 hno hall8 hc0U hc0L hW0_8 hK0
    · by_cases hU2 : U.card = 2
      · exact ctx.peel_WL_eq8_K0_H2_U2 hP5 hH2 hU2 hno hall8 hc0U hc0L hW0_8 hK0
      · have hUpos : 1 ≤ U.card := card_pos.mpr ⟨c0, hc0U⟩
        exact ctx.peel_WL_eq8_K0_H2_U34 hP5 hH2 (by omega) hno hall8 hc0U hc0L hW0_8 hK0

lemma peel_step (ctx : CtxH1)
    (hHpos_in : 1 ≤ ctx.Heavy.card)
    (hP5_in : 5 ≤ ctx.P.card)
    (hnoW7_H1 : ∀ (U : Finset (Fin 7)) (c0 : Fin 7), U ⊆ ctx.Active → 4 ≤ ctx.P.card → ctx.Heavy.card = 1 →
      (∀ c ∈ U, ¬ ctx.CanLast U c) → c0 ∈ U → c0 ∈ ctx.Light → ctx.W c0 = 7 → False)
    (hnoW7_H2 : ∀ (U : Finset (Fin 7)) (c0 : Fin 7), U ⊆ ctx.Active → 4 ≤ ctx.P.card → ctx.Heavy.card = 2 →
      (∀ c ∈ U, ¬ ctx.CanLast U c) → c0 ∈ U → c0 ∈ ctx.Light → ctx.W c0 = 7 → False)
    (U : Finset (Fin 7)) (hUne : U.Nonempty) : ∃ c ∈ U, ctx.CanLast U c := by
  by_cases hUact : U ⊆ ctx.Active
  · have hP4 : 4 ≤ ctx.P.card := by omega
    by_contra hno; push Not at hno
    have hHpos : 1 ≤ ctx.Heavy.card := hHpos_in
    have hH_le2 : ctx.Heavy.card ≤ 2 := by have := ctx.heavy_le; have : ctx.n3 ≤ 4 := ctx.hn3_hi; omega
    have hnoW7_L : ∀ c0 ∈ U, c0 ∈ ctx.Light → ctx.W c0 = 7 → False := fun c0 hc0U hc0L hW0 => by
      by_cases hH1 : ctx.Heavy.card = 1
      · exact hnoW7_H1 U c0 hUact hP4 hH1 hno hc0U hc0L hW0
      · exact hnoW7_H2 U c0 hUact hP4 (by omega) hno hc0U hc0L hW0
    have hall8 : ∀ c ∈ U, 8 ≤ ctx.W c := fun c hcU => by
      have hge7 := ctx.all_W_ge7 hno c hcU
      by_contra hlt8
      have hW7 : ctx.W c = 7 := by omega
      rcases ctx.hw_split c with h4 | h6
      · exact hnoW7_L c hcU (mem_filter.mpr ⟨mem_univ c, h4⟩) hW7
      · obtain ⟨cL, hcLU, hwL4, hWL7⟩ := ctx.heavy_W7_to_light_W7 hUact hP4 hno hcU h6 hW7
        exact hnoW7_L cL hcLU (mem_filter.mpr ⟨mem_univ cL, hwL4⟩) hWL7
    by_cases hUL_empty : (U ∩ ctx.Light).Nonempty
    · by_cases hex8 : ∃ c0 ∈ U, c0 ∈ ctx.Light ∧ ctx.W c0 = 8
      · obtain ⟨c0, hc0U, hc0L, hW0_8⟩ := hex8
        by_cases hK1 : ∃ c ∈ ctx.Light, c ∉ U ∧ ctx.W c ≤ 6
        · obtain ⟨c1, hc1L, hc1U, hW1_6⟩ := hK1
          exact ctx.peel_WL_eq8_K1 hP4 hHpos hno hall8 hc0U hc0L hW0_8
            (card_pos.mpr ⟨c1, mem_filter.mpr ⟨hc1L, hc1U, hW1_6⟩⟩)
        · push Not at hK1
          exact ctx.peel_WL_eq8_K0 hP5_in hHpos hno hall8 hc0U hc0L hW0_8 (fun c hcL hcU => by have := hK1 c hcL hcU; omega)
      · push Not at hex8
        exact ctx.peel_WL_ge9 hP4 hHpos hno hall8 hUL_empty
          (fun c hc => by have := hall8 c (mem_inter.mp hc).1; have := hex8 c (mem_inter.mp hc).1 (mem_inter.mp hc).2; omega)
    · rw [not_nonempty_iff_eq_empty] at hUL_empty
      have hUsubH : U ⊆ ctx.Heavy := fun c hcU => by
        rcases ctx.hw_split c with h4 | h6
        · exfalso; exact notMem_empty c (hUL_empty ▸ mem_inter.mpr ⟨hcU, mem_filter.mpr ⟨mem_univ c, h4⟩⟩)
        · exact mem_filter.mpr ⟨mem_univ c, h6⟩
      exact ctx.peel_U_sub_heavy hUact hUne hP4 hno hall8 hUsubH
  · rw [subset_iff] at hUact; push Not at hUact
    obtain ⟨c, hcU, hcNA⟩ := hUact
    have hAe : ctx.A c = ∅ := by
      simp only [Active, mem_filter, mem_univ, true_and, not_nonempty_iff_eq_empty] at hcNA; exact hcNA
    exact ⟨c, hcU, Or.inl fun b => by rw [hAe, filter_empty, card_empty]; omega⟩

end CtxH1

private lemma heavy_pos_of_n3_4 (ctx : CtxH1) (hn3_4 : ctx.n3 = 4) : 1 ≤ ctx.Heavy.card := by
  by_contra h0
  have hH0 : ctx.Heavy.card = 0 := by omega
  have hall4 : ∀ c : Fin 7, ctx.w c ≤ 4 := fun c => by
    rcases ctx.hw_split c with h4 | h6; exact h4
    have : 1 ≤ ctx.Heavy.card := card_pos.mpr ⟨c, mem_filter.mpr ⟨mem_univ c, h6⟩⟩; omega
  have hsum_le28 : ∑ c : Fin 7, ctx.w c ≤ 28 := by
    calc ∑ c : Fin 7, ctx.w c ≤ ∑ _c : Fin 7, 4 := sum_le_sum fun c _ => hall4 c
      _ = 28 := by simp
  have hsum_32 : ∑ c : Fin 7, ctx.w c = 32 := by
    calc ∑ c : Fin 7, ctx.w c = ∑ c : Fin 7, (4 * ctx.a c + 3 * ctx.b c) := sum_congr rfl fun c _ => ctx.hw_ab c
      _ = 4 * ∑ c : Fin 7, ctx.a c + 3 * ∑ c : Fin 7, ctx.b c := by rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      _ = 32 := by rw [ctx.hsum_a, ctx.hsum_b]; change 4 * 5 + 3 * ctx.n3 = 32; omega
  omega

set_option maxHeartbeats 800000 in
private lemma no_light_W7_H1_n3_4 (ctx : CtxH1) {U : Finset (Fin 7)}
    (hP4 : 4 ≤ ctx.P.card) (hH1 : ctx.Heavy.card = 1) (hno : ∀ c ∈ U, ¬ ctx.CanLast U c)
    {c0 : Fin 7} (hc0U : c0 ∈ U) (hc0L : c0 ∈ ctx.Light) (hW0_7 : ctx.W c0 = 7) (hn3_4 : ctx.n3 = 4) : False := by
  let UL := U ∩ ctx.Light
  have hL6 : ctx.Light.card = 6 := by have := ctx.light_add_heavy; omega
  have hwc0_4 : ctx.w c0 ≤ 4 := (mem_filter.mp hc0L).2
  have hwc0_3 : 3 ≤ ctx.w c0 := ctx.hw_ge3 c0
  have hA0_ge3 : 3 ≤ (ctx.A c0).card := by dsimp only [CtxH1.W] at hW0_7; omega
  have hst := ctx.stuck_W7_char hc0U hW0_7 (hno c0 hc0U)
  have hA0_disjF : Disjoint (ctx.A c0) ctx.F := disjoint_left.mpr fun v hv hF => (hst v hv).2.1 hF
  have hF2 : 2 ≤ ctx.F.card := ctx.hF_ge2 hP4
  have hP5 : 5 ≤ ctx.P.card := by
    have hc := card_le_card (union_subset (ctx.hAsub c0) ctx.hFsub)
    rw [card_union_of_disjoint hA0_disjF] at hc; omega
  have hsum51 := ctx.sumW_P5 hP5
  obtain ⟨cH, hcH_eq⟩ := card_eq_one.mp hH1
  have hcH_H : cH ∈ ctx.Heavy := hcH_eq ▸ mem_singleton_self cH
  have hwcH_ge6 : 6 ≤ ctx.w cH := (mem_filter.mp hcH_H).2
  have hA0_notSL : ∀ v ∈ ctx.A c0, ∀ c ∈ ctx.Light, v ∉ ctx.S c := fun v hv c hc => by
    by_cases hcc : c = c0
    · exact hcc ▸ (ctx.hAval c0 v hv).1
    · exact ctx.notMem_S_light_of_H0 (hst v hv).1 hcc (mem_filter.mp hc).2
  have hA0_dL1 : ∀ v ∈ ctx.A c0, ctx.d4 v + ctx.d3 v = 1 ∧ v ∈ ctx.S cH := fun v hv => by
    have hsub : (univ.filter fun x : Fin 7 => v ∈ ctx.S x) ⊆ {cH} := fun x hx => by
      rcases ctx.hw_split x with h4 | h6
      · exact absurd (mem_filter.mp hx).2 (hA0_notSL v hv x (mem_filter.mpr ⟨mem_univ x, h4⟩))
      · rw [← hcH_eq]; exact mem_filter.mpr ⟨mem_univ x, h6⟩
    have hle1 : ctx.d4 v + ctx.d3 v ≤ 1 := by
      rw [← ctx.card_S_mem_eq_dL3 v]; exact (card_le_card hsub).trans (by simp)
    have hne0 : ctx.d4 v + ctx.d3 v ≠ 0 := fun h0 => by
      have h12 := ctx.deg12 v
      have := ctx.stuck_W7_no_d12 hP4 hno hc0U hW0_7 hv; omega
    have hEq : (univ.filter fun x : Fin 7 => v ∈ ctx.S x) = {cH} :=
      eq_of_subset_of_card_le hsub (by rw [ctx.card_S_mem_eq_dL3 v, card_singleton]; omega)
    have hm : cH ∈ univ.filter fun x : Fin 7 => v ∈ ctx.S x := hEq.symm ▸ mem_singleton_self cH
    exact ⟨by omega, (mem_filter.mp hm).2⟩
  have hA0_nd_leUL : ∀ v ∈ ctx.A c0, ctx.need v ≤ UL.card := fun v hv => by
    have hvP := ctx.hAsub c0 hv; have hs0 := (hst v hv).2.2.1; have hvSH := (hA0_dL1 v hv).2
    rw [← ctx.hAdeg v hvP]
    refine card_le_card fun c hc => ?_
    have hvAc := (mem_filter.mp hc).2
    have hcU : c ∈ U := by
      by_contra hnU; have : 1 ≤ ctx.saved U v := card_pos.mpr ⟨c, mem_filter.mpr ⟨mem_univ c, hnU, hvAc⟩⟩; omega
    refine mem_inter.mpr ⟨hcU, ?_⟩
    rcases ctx.hw_split c with h4 | h6
    · exact mem_filter.mpr ⟨mem_univ c, h4⟩
    · exfalso; have hcH' : c ∈ ctx.Heavy := mem_filter.mpr ⟨mem_univ c, h6⟩
      rw [hcH_eq, mem_singleton] at hcH'; exact (ctx.hAval cH v (hcH' ▸ hvAc)).1 hvSH
  obtain ⟨v1, hv1A, hv1_d4⟩ := ctx.exists_d4_1_of_card3_disjF (ctx.hAsub c0) hA0_ge3 hA0_disjF
  have hv1_dL := hA0_dL1 v1 hv1A
  have hv1_d2 : ctx.d2 v1 = 9 := by have := ctx.deg12 v1; omega
  have hv1_nF : v1 ∉ ctx.F := fun hF => disjoint_left.mp hA0_disjF hv1A hF
  have hv1_nd : ctx.need v1 = 4 := by
    have hnd := ctx.hneed_def v1; rw [if_pos (ctx.hAsub c0 hv1A), if_neg hv1_nF] at hnd
    change ctx.need v1 = ctx.d2 v1 - 5 at hnd; omega
  have hUL_ge4 : 4 ≤ UL.card := by have := hA0_nd_leUL v1 hv1A; omega
  have hs_d2 : 9 ≤ ctx.d2 ctx.s := by have := ctx.hsmax v1 (ctx.hAsub c0 hv1A); change ctx.d2 v1 ≤ ctx.d2 ctx.s at this; omega
  have hs_nd_ge3 : 3 ≤ ctx.need ctx.s := by
    have hnd := ctx.hneed_def ctx.s; rw [if_pos (ctx.hFsub ctx.hsF), if_pos ctx.hsF] at hnd
    change ctx.need ctx.s = ctx.d2 ctx.s - 6 at hnd; omega
  have haH_ge1 : 1 ≤ ctx.a cH := by
    obtain ⟨b, hb⟩ := card_pos.mp (by omega : 0 < ctx.d4 v1)
    obtain ⟨hbL, hb4, hvb⟩ := mem_filter.mp hb
    let A : ↑ctx.L3 := ⟨b, mem_filter.mpr ⟨hbL, by omega⟩⟩
    have hvSA : v1 ∈ ctx.S (ctx.c3 A) := by rw [ctx.hS_def]; exact mem_biUnion.mpr ⟨A, mem_filter.mpr ⟨mem_attach _ _, rfl⟩, hvb⟩
    have hcA_eq : ctx.c3 A = cH := by
      rcases ctx.hw_split (ctx.c3 A) with h4 | h6
      · exact absurd hvSA (hA0_notSL v1 hv1A (ctx.c3 A) (mem_filter.mpr ⟨mem_univ _, h4⟩))
      · have : ctx.c3 A ∈ ctx.Heavy := mem_filter.mpr ⟨mem_univ _, h6⟩; rw [hcH_eq, mem_singleton] at this; exact this
    have h1 : 1 ≤ (ctx.L3.attach.filter fun B => ctx.c3 B = cH ∧ B.1.card = 4).card :=
      card_pos.mpr ⟨A, mem_filter.mpr ⟨mem_attach _ _, hcA_eq, hb4⟩⟩
    rw [(ctx.card_B4_B3_eq_ab cH).1] at h1; exact h1
  have hwcH_ge7 : 7 ≤ ctx.w cH := by have := ctx.hw_ab cH; omega
  have hLight_W : ∀ c ∈ ctx.Light, 6 + (if c ∈ UL then 1 else 0) + (if ctx.s ∈ ctx.A c then 1 else 0) ≤ ctx.W c := fun c hcL => by
    have hwc4 := (mem_filter.mp hcL).2
    by_cases hcU : c ∈ U
    · have hcUL : c ∈ UL := mem_inter.mpr ⟨hcU, hcL⟩
      have hge7 := ctx.all_W_ge7 hno c hcU
      rw [if_pos hcUL]
      by_cases hsA : ctx.s ∈ ctx.A c
      · rw [if_pos hsA]
        by_contra hlt8
        have hW7 : ctx.W c = 7 := by omega
        exact (ctx.stuck_W7_char hcU hW7 (hno c hcU) ctx.s hsA).2.1 ctx.hsF
      · rw [if_neg hsA]; omega
    · have hcNUL : c ∉ UL := fun h => hcU (mem_inter.mp h).1
      rw [if_neg hcNUL]
      have hv1_nAc : v1 ∉ ctx.A c := fun hA => by
        have : 1 ≤ ctx.saved U v1 := card_pos.mpr ⟨c, mem_filter.mpr ⟨mem_univ c, hcU, hA⟩⟩
        have := (hst v1 hv1A).2.2.1; omega
      have hv1_nSc : v1 ∉ ctx.S c := hA0_notSL v1 hv1A c hcL
      have hav := ctx.avail_light_ge2 (ctx.hAsub c0 hv1A) hwc4 hv1_nSc
      have hge6 : 6 ≤ ctx.W c := by have := ctx.move1 hv1A hv1_nSc hv1_nAc (by omega); omega
      by_cases hsA : ctx.s ∈ ctx.A c
      · rw [if_pos hsA]
        by_contra hlt7
        have hW6 : ctx.W c = 6 := by omega
        have hmnf := ctx.moveNF hv1A hv1_nSc hv1_nAc (by omega) hwc0_4 hwc4 (by omega) hv1_nF
        have hWnf0 : ctx.Wnf c0 = 7 := by
          dsimp only [CtxH1.Wnf]; rw [sdiff_eq_self_of_disjoint hA0_disjF]; exact hW0_7
        have hWnf_lt : ctx.Wnf c + 1 ≤ ctx.W c := by
          have h1 : 1 ≤ (ctx.A c ∩ ctx.F).card := card_pos.mpr ⟨ctx.s, mem_inter.mpr ⟨hsA, ctx.hsF⟩⟩
          have hsd := card_sdiff_add_card_inter (ctx.A c) ctx.F
          dsimp only [CtxH1.W, CtxH1.Wnf]; omega
        omega
      · rw [if_neg hsA]; omega
  have hmaster : 36 + UL.card + ctx.w cH + ((ctx.A cH).erase ctx.s).card + ctx.need ctx.s ≤ ∑ c : Fin 7, ctx.W c := by
    have huLH : ctx.Light ∪ ctx.Heavy = univ := by
      ext c; simp only [CtxH1.Light, CtxH1.Heavy, mem_union, mem_filter, mem_univ, true_and, iff_true]; exact ctx.hw_split c
    have hdLH : Disjoint ctx.Light ctx.Heavy := disjoint_left.mpr fun c h1 h2 => by
      have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    have hsp : ∑ c : Fin 7, ctx.W c = ∑ c ∈ ctx.Light, ctx.W c + ∑ c ∈ ctx.Heavy, ctx.W c := by
      conv_lhs => rw [← huLH]; rw [sum_union hdLH]
    have hLsum : 36 + UL.card + ∑ c ∈ ctx.Light, (if ctx.s ∈ ctx.A c then 1 else 0) ≤ ∑ c ∈ ctx.Light, ctx.W c := by
      calc 36 + UL.card + ∑ c ∈ ctx.Light, (if ctx.s ∈ ctx.A c then 1 else 0)
          = ∑ c ∈ ctx.Light, (6 + (if c ∈ UL then 1 else 0) + (if ctx.s ∈ ctx.A c then 1 else 0)) := by
            rw [sum_add_distrib, sum_add_distrib, sum_const, hL6]
            have h1 : ∑ c ∈ ctx.Light, (if c ∈ UL then (1 : ℕ) else 0) = UL.card := by
              rw [sum_boole, Nat.cast_id]; congr 1; ext c; simp [UL]
            rw [h1]; rfl
        _ ≤ ∑ c ∈ ctx.Light, ctx.W c := sum_le_sum hLight_W
    have hHsum : ctx.w cH + ((ctx.A cH).erase ctx.s).card + ∑ c ∈ ctx.Heavy, (if ctx.s ∈ ctx.A c then 1 else 0) =
        ∑ c ∈ ctx.Heavy, ctx.W c := by
      rw [hcH_eq, sum_singleton, sum_singleton]; dsimp only [CtxH1.W]
      by_cases hsA : ctx.s ∈ ctx.A cH
      · rw [if_pos hsA, card_erase_of_mem hsA]; have := card_pos.mpr ⟨ctx.s, hsA⟩; omega
      · rw [if_neg hsA, erase_eq_of_notMem hsA]; omega
    have hs_tot : ∑ c ∈ ctx.Light, (if ctx.s ∈ ctx.A c then 1 else 0) + ∑ c ∈ ctx.Heavy, (if ctx.s ∈ ctx.A c then 1 else 0) = ctx.need ctx.s := by
      rw [← sum_union hdLH, huLH, sum_boole, Nat.cast_id]; exact ctx.hAdeg ctx.s (ctx.hFsub ctx.hsF)
    omega
  have hwcH_le8 : ctx.w cH ≤ 8 := by omega
  have hn3_3 : ctx.n3 = 3 := by
    have habH : ctx.a cH + ctx.b cH = 2 := by have := ctx.hw_ab cH; omega
    have habL : ∀ c ∈ ctx.Light, ctx.a c + ctx.b c = 1 := fun c hc => by
      have h1 := ctx.hlight_sing c (mem_filter.mp hc).2
      have h2 := ctx.hcnt_ab c; omega
    have huLH : ctx.Light ∪ ctx.Heavy = univ := by
      ext c; simp only [CtxH1.Light, CtxH1.Heavy, mem_union, mem_filter, mem_univ, true_and, iff_true]; exact ctx.hw_split c
    have hdLH : Disjoint ctx.Light ctx.Heavy := disjoint_left.mpr fun c h1 h2 => by
      have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    have htot : ∑ c : Fin 7, (ctx.a c + ctx.b c) = 8 := by
      conv_lhs => rw [← huLH]; rw [sum_union hdLH]
      have sL : ∑ c ∈ ctx.Light, (ctx.a c + ctx.b c) = 6 := by
        calc ∑ c ∈ ctx.Light, (ctx.a c + ctx.b c) = ∑ _c ∈ ctx.Light, 1 := sum_congr rfl habL
          _ = 6 := by simp [hL6]
      rw [sL, hcH_eq, sum_singleton, habH]
    rw [sum_add_distrib, ctx.hsum_a, ctx.hsum_b] at htot; change 5 + ctx.n3 = 8 at htot; omega
  omega
set_option maxHeartbeats 800000 in
private lemma master_W7_H2 (ctx : CtxH1) {U : Finset (Fin 7)} (hP4 : 4 ≤ ctx.P.card)
    {cH1 cH2 : Fin 7} (hHne : cH1 ≠ cH2) (hHeq : ctx.Heavy = {cH1, cH2})
    (hno : ∀ c ∈ U, ¬ ctx.CanLast U c) {c0 : Fin 7} (hc0U : c0 ∈ U) (hc0L : c0 ∈ ctx.Light)
    (hW0_7 : ctx.W c0 = 7) :
    let UL := U ∩ ctx.Light
    5 ≤ ctx.P.card ∧
    (∀ v ∈ ctx.A c0, ∀ c ∈ ctx.Light, v ∉ ctx.S c) ∧
    (∀ v ∈ ctx.A c0, 1 ≤ ctx.d4 v + ctx.d3 v ∧ ctx.d4 v + ctx.d3 v ≤ 2) ∧
    (∀ c ∈ ctx.Light, 6 + (if c ∈ UL then 1 else 0) + (if ctx.s ∈ ctx.A c then 1 else 0) ≤ ctx.W c) ∧
    30 + UL.card + (ctx.w cH1 + ctx.w cH2) + ((ctx.A cH1).erase ctx.s).card + ((ctx.A cH2).erase ctx.s).card + ctx.need ctx.s ≤ ∑ c : Fin 7, ctx.W c ∧
    (∀ v ∈ ctx.A c0, ctx.need v ≤ UL.card + ((ctx.A cH1).erase ctx.s).card + ((ctx.A cH2).erase ctx.s).card) ∧
    3 ≤ ctx.need ctx.s ∧
    13 ≤ ctx.w cH1 + ctx.w cH2 ∧
    (∀ c ∈ ctx.Light, ctx.W c = 6 → ctx.A c ⊆ ctx.P \ (ctx.A c0 ∪ ctx.F)) ∧
    (∀ f0 ∈ ctx.F, f0 ∉ ctx.S c0 → ∀ c ∈ ctx.Light, c ≠ c0 → f0 ∈ ctx.A c → 6 ≤ ctx.Wnf c) := by
  intro UL
  have hH2 : ctx.Heavy.card = 2 := by rw [hHeq, card_pair hHne]
  have hL5 : ctx.Light.card = 5 := by have := ctx.light_add_heavy; omega
  have hcH1_H : cH1 ∈ ctx.Heavy := hHeq ▸ mem_insert_self cH1 {cH2}
  have hcH2_H : cH2 ∈ ctx.Heavy := hHeq ▸ mem_insert_of_mem (mem_singleton_self cH2)
  have hwc0_4 : ctx.w c0 ≤ 4 := (mem_filter.mp hc0L).2
  have hA0_ge3 : 3 ≤ (ctx.A c0).card := by dsimp only [CtxH1.W] at hW0_7; omega
  have hst := ctx.stuck_W7_char hc0U hW0_7 (hno c0 hc0U)
  have hA0_disjF : Disjoint (ctx.A c0) ctx.F := disjoint_left.mpr fun v hv hF => (hst v hv).2.1 hF
  have hF2 : 2 ≤ ctx.F.card := ctx.hF_ge2 hP4
  have hP5 : 5 ≤ ctx.P.card := by
    have hc := card_le_card (union_subset (ctx.hAsub c0) ctx.hFsub)
    rw [card_union_of_disjoint hA0_disjF] at hc; omega
  have hA0_notSL : ∀ v ∈ ctx.A c0, ∀ c ∈ ctx.Light, v ∉ ctx.S c := fun v hv c hc => by
    by_cases hcc : c = c0
    · exact hcc ▸ (ctx.hAval c0 v hv).1
    · exact ctx.notMem_S_light_of_H0 (hst v hv).1 hcc (mem_filter.mp hc).2
  have hA0_dL : ∀ v ∈ ctx.A c0, 1 ≤ ctx.d4 v + ctx.d3 v ∧ ctx.d4 v + ctx.d3 v ≤ 2 := fun v hv => by
    have hsub : (univ.filter fun x : Fin 7 => v ∈ ctx.S x) ⊆ ctx.Heavy := fun x hx => by
      rcases ctx.hw_split x with h4 | h6
      · exact absurd (mem_filter.mp hx).2 (hA0_notSL v hv x (mem_filter.mpr ⟨mem_univ x, h4⟩))
      · exact mem_filter.mpr ⟨mem_univ x, h6⟩
    have hle2 : ctx.d4 v + ctx.d3 v ≤ 2 := by rw [← ctx.card_S_mem_eq_dL3 v]; exact (card_le_card hsub).trans (by omega)
    have hne0 : ctx.d4 v + ctx.d3 v ≠ 0 := fun h0 => by
      have h12 := ctx.deg12 v
      have := ctx.stuck_W7_no_d12 hP4 hno hc0U hW0_7 hv; omega
    exact ⟨by omega, hle2⟩
  obtain ⟨v1, hv1A, hv1_d4⟩ := ctx.exists_d4_1_of_card3_disjF (ctx.hAsub c0) hA0_ge3 hA0_disjF
  have hv1_nF : v1 ∉ ctx.F := fun hF => disjoint_left.mp hA0_disjF hv1A hF
  have hWnf0 : ctx.Wnf c0 = 7 := by dsimp only [CtxH1.Wnf]; rw [sdiff_eq_self_of_disjoint hA0_disjF]; exact hW0_7
  have hLight_W : ∀ c ∈ ctx.Light, 6 + (if c ∈ UL then 1 else 0) + (if ctx.s ∈ ctx.A c then 1 else 0) ≤ ctx.W c := fun c hcL => by
    have hwc4 := (mem_filter.mp hcL).2
    by_cases hcU : c ∈ U
    · have hcUL : c ∈ UL := mem_inter.mpr ⟨hcU, hcL⟩
      have hge7 := ctx.all_W_ge7 hno c hcU
      rw [if_pos hcUL]
      by_cases hsA : ctx.s ∈ ctx.A c
      · rw [if_pos hsA]; by_contra hlt8; have hW7 : ctx.W c = 7 := by omega
        exact (ctx.stuck_W7_char hcU hW7 (hno c hcU) ctx.s hsA).2.1 ctx.hsF
      · rw [if_neg hsA]; omega
    · have hcNUL : c ∉ UL := fun h => hcU (mem_inter.mp h).1
      rw [if_neg hcNUL]
      have hv1_nAc : v1 ∉ ctx.A c := fun hA => by
        have : 1 ≤ ctx.saved U v1 := card_pos.mpr ⟨c, mem_filter.mpr ⟨mem_univ c, hcU, hA⟩⟩
        have := (hst v1 hv1A).2.2.1; omega
      have hv1_nSc : v1 ∉ ctx.S c := hA0_notSL v1 hv1A c hcL
      have hav := ctx.avail_light_ge2 (ctx.hAsub c0 hv1A) hwc4 hv1_nSc
      have hge6 : 6 ≤ ctx.W c := by have := ctx.move1 hv1A hv1_nSc hv1_nAc (by omega); omega
      by_cases hsA : ctx.s ∈ ctx.A c
      · rw [if_pos hsA]; by_contra hlt7; have hW6 : ctx.W c = 6 := by omega
        have hmnf := ctx.moveNF hv1A hv1_nSc hv1_nAc (by omega) hwc0_4 hwc4 (by omega) hv1_nF
        have h1 : 1 ≤ (ctx.A c ∩ ctx.F).card := card_pos.mpr ⟨ctx.s, mem_inter.mpr ⟨hsA, ctx.hsF⟩⟩
        have hsd := card_sdiff_add_card_inter (ctx.A c) ctx.F
        rw [hWnf0] at hmnf; dsimp only [CtxH1.W, CtxH1.Wnf] at hW6 hmnf; omega
      · rw [if_neg hsA]; omega
  have huLH : ctx.Light ∪ ctx.Heavy = univ := by
    ext c; simp only [CtxH1.Light, CtxH1.Heavy, mem_union, mem_filter, mem_univ, true_and, iff_true]; exact ctx.hw_split c
  have hdLH : Disjoint ctx.Light ctx.Heavy := disjoint_left.mpr fun c h1 h2 => by
    have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hmaster : 30 + UL.card + (ctx.w cH1 + ctx.w cH2) + ((ctx.A cH1).erase ctx.s).card + ((ctx.A cH2).erase ctx.s).card + ctx.need ctx.s ≤ ∑ c : Fin 7, ctx.W c := by
    have hsp : ∑ c : Fin 7, ctx.W c = ∑ c ∈ ctx.Light, ctx.W c + ∑ c ∈ ctx.Heavy, ctx.W c := by
      conv_lhs => rw [← huLH]; rw [sum_union hdLH]
    have hLsum : 30 + UL.card + ∑ c ∈ ctx.Light, (if ctx.s ∈ ctx.A c then 1 else 0) ≤ ∑ c ∈ ctx.Light, ctx.W c := by
      calc 30 + UL.card + ∑ c ∈ ctx.Light, (if ctx.s ∈ ctx.A c then 1 else 0)
          = ∑ c ∈ ctx.Light, (6 + (if c ∈ UL then 1 else 0) + (if ctx.s ∈ ctx.A c then 1 else 0)) := by
            rw [sum_add_distrib, sum_add_distrib, sum_const, hL5]
            have h1 : ∑ c ∈ ctx.Light, (if c ∈ UL then (1 : ℕ) else 0) = UL.card := by
              rw [sum_boole, Nat.cast_id]; congr 1; ext c; simp [UL]
            rw [h1]; rfl
        _ ≤ ∑ c ∈ ctx.Light, ctx.W c := sum_le_sum hLight_W
    have hH1_eq : ∀ x : Fin 7, ctx.w x + ((ctx.A x).erase ctx.s).card + (if ctx.s ∈ ctx.A x then 1 else 0) = ctx.W x := fun x => by
      dsimp only [CtxH1.W]; by_cases hsA : ctx.s ∈ ctx.A x
      · rw [if_pos hsA, card_erase_of_mem hsA]; have := card_pos.mpr ⟨ctx.s, hsA⟩; omega
      · rw [if_neg hsA, erase_eq_of_notMem hsA]; omega
    have hHsum : (ctx.w cH1 + ctx.w cH2) + ((ctx.A cH1).erase ctx.s).card + ((ctx.A cH2).erase ctx.s).card +
        ∑ c ∈ ctx.Heavy, (if ctx.s ∈ ctx.A c then 1 else 0) = ∑ c ∈ ctx.Heavy, ctx.W c := by
      rw [hHeq, sum_pair hHne, sum_pair hHne]
      have := hH1_eq cH1; have := hH1_eq cH2; omega
    have hs_tot : ∑ c ∈ ctx.Light, (if ctx.s ∈ ctx.A c then 1 else 0) + ∑ c ∈ ctx.Heavy, (if ctx.s ∈ ctx.A c then 1 else 0) = ctx.need ctx.s := by
      rw [← sum_union hdLH, huLH, sum_boole, Nat.cast_id]; exact ctx.hAdeg ctx.s (ctx.hFsub ctx.hsF)
    omega
  have hA0_nd_le : ∀ v ∈ ctx.A c0, ctx.need v ≤ UL.card + ((ctx.A cH1).erase ctx.s).card + ((ctx.A cH2).erase ctx.s).card := fun v hv => by
    have hvP := ctx.hAsub c0 hv; have hs0 := (hst v hv).2.2.1
    have hvns : v ≠ ctx.s := fun h => disjoint_left.mp hA0_disjF hv (h ▸ ctx.hsF)
    rw [← ctx.hAdeg v hvP]
    let S_v := univ.filter fun c : Fin 7 => v ∈ ctx.A c
    have hsp : S_v.card = (S_v ∩ ctx.Light).card + (S_v ∩ ctx.Heavy).card := by
      have hu : (S_v ∩ ctx.Light) ∪ (S_v ∩ ctx.Heavy) = S_v := by
        ext c; simp only [mem_union, mem_inter]; constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h; rcases ctx.hw_split c with h4 | h6
          · exact Or.inl ⟨h, mem_filter.mpr ⟨mem_univ c, h4⟩⟩
          · exact Or.inr ⟨h, mem_filter.mpr ⟨mem_univ c, h6⟩⟩
      have hd : Disjoint (S_v ∩ ctx.Light) (S_v ∩ ctx.Heavy) := disjoint_left.mpr fun c h1 h2 =>
        disjoint_left.mp hdLH (mem_inter.mp h1).2 (mem_inter.mp h2).2
      rw [← card_union_of_disjoint hd, hu]
    have hL_le : (S_v ∩ ctx.Light).card ≤ UL.card := card_le_card fun c hc => by
      have hvAc := (mem_filter.mp (mem_inter.mp hc).1).2
      have hcU : c ∈ U := by
        by_contra hnU; have : 1 ≤ ctx.saved U v := card_pos.mpr ⟨c, mem_filter.mpr ⟨mem_univ c, hnU, hvAc⟩⟩; omega
      exact mem_inter.mpr ⟨hcU, (mem_inter.mp hc).2⟩
    have hH_le : (S_v ∩ ctx.Heavy).card ≤ ((ctx.A cH1).erase ctx.s).card + ((ctx.A cH2).erase ctx.s).card := by
      have hsub : S_v ∩ ctx.Heavy ⊆ (if v ∈ ctx.A cH1 then {cH1} else ∅) ∪ (if v ∈ ctx.A cH2 then {cH2} else ∅) := fun c hc => by
        have hvAc := (mem_filter.mp (mem_inter.mp hc).1).2
        have hcH := (mem_inter.mp hc).2; rw [hHeq, mem_insert, mem_singleton] at hcH
        rcases hcH with rfl | rfl
        · exact mem_union_left _ (by rw [if_pos hvAc]; exact mem_singleton_self c)
        · exact mem_union_right _ (by rw [if_pos hvAc]; exact mem_singleton_self c)
      have hc1 : (if v ∈ ctx.A cH1 then ({cH1} : Finset (Fin 7)) else ∅).card ≤ ((ctx.A cH1).erase ctx.s).card := by
        split_ifs with h; rw [card_singleton]; exact card_pos.mpr ⟨v, mem_erase.mpr ⟨hvns, h⟩⟩; simp
      have hc2 : (if v ∈ ctx.A cH2 then ({cH2} : Finset (Fin 7)) else ∅).card ≤ ((ctx.A cH2).erase ctx.s).card := by
        split_ifs with h; rw [card_singleton]; exact card_pos.mpr ⟨v, mem_erase.mpr ⟨hvns, h⟩⟩; simp
      exact (card_le_card hsub).trans ((card_union_le _ _).trans (by omega))
    change S_v.card ≤ _; omega
  have hHw_ge13 : 13 ≤ ctx.w cH1 + ctx.w cH2 := by
    obtain ⟨b, hb⟩ := card_pos.mp (by omega : 0 < ctx.d4 v1)
    obtain ⟨hbL, hb4, hvb⟩ := mem_filter.mp hb
    let A : ↑ctx.L3 := ⟨b, mem_filter.mpr ⟨hbL, by omega⟩⟩
    have hvSA : v1 ∈ ctx.S (ctx.c3 A) := by rw [ctx.hS_def]; exact mem_biUnion.mpr ⟨A, mem_filter.mpr ⟨mem_attach _ _, rfl⟩, hvb⟩
    have hcH : ctx.c3 A ∈ ctx.Heavy := by
      rcases ctx.hw_split (ctx.c3 A) with h4 | h6
      · exact absurd hvSA (hA0_notSL v1 hv1A (ctx.c3 A) (mem_filter.mpr ⟨mem_univ _, h4⟩))
      · exact mem_filter.mpr ⟨mem_univ _, h6⟩
    have ha_pos : 1 ≤ ctx.a (ctx.c3 A) := by
      have h1 : 1 ≤ (ctx.L3.attach.filter fun B => ctx.c3 B = ctx.c3 A ∧ B.1.card = 4).card :=
        card_pos.mpr ⟨A, mem_filter.mpr ⟨mem_attach _ _, rfl, hb4⟩⟩
      rw [(ctx.card_B4_B3_eq_ab (ctx.c3 A)).1] at h1; exact h1
    have hw1_6 : 6 ≤ ctx.w cH1 := (mem_filter.mp hcH1_H).2
    have hw2_6 : 6 ≤ ctx.w cH2 := (mem_filter.mp hcH2_H).2
    have hab1 := ctx.hw_ab cH1; have hab2 := ctx.hw_ab cH2
    rw [hHeq, mem_insert, mem_singleton] at hcH
    rcases hcH with h1 | h2
    · rw [h1] at ha_pos; have : 7 ≤ ctx.w cH1 := by omega
      omega
    · rw [h2] at ha_pos; have : 7 ≤ ctx.w cH2 := by omega
      omega
  have hs_nd3 : 3 ≤ ctx.need ctx.s := by
    have hnd_s := ctx.hneed_def ctx.s; rw [if_pos (ctx.hFsub ctx.hsF), if_pos ctx.hsF] at hnd_s
    change ctx.need ctx.s = ctx.d2 ctx.s - 6 at hnd_s
    have hv1_d2 : 7 ≤ ctx.d2 v1 := by have h12 := ctx.deg12 v1; have := (hA0_dL v1 hv1A).2; omega
    have hv1_nd : 2 ≤ ctx.need v1 := by
      have hnd1 := ctx.hneed_def v1; rw [if_pos (ctx.hAsub c0 hv1A), if_neg hv1_nF] at hnd1
      change ctx.need v1 = ctx.d2 v1 - 5 at hnd1; omega
    have hs_ge7 : 7 ≤ ctx.d2 ctx.s := by have := ctx.hsmax v1 (ctx.hAsub c0 hv1A); change ctx.d2 v1 ≤ ctx.d2 ctx.s at this; omega
    by_contra hlt3
    have hds8 : ctx.d2 ctx.s ≤ 8 := by omega
    have h46 := ctx.sumW_le_46_of_d2s_le8 hP4 hds8
    by_cases hds7 : ctx.d2 ctx.s = 7
    · have hsum_nd : ∑ v ∈ ctx.P, ctx.need v + ctx.F.card ≤ 2 * ctx.P.card := by
        have h1 : ∑ v ∈ ctx.P, (ctx.need v + if v ∈ ctx.F then 1 else 0) = ∑ v ∈ ctx.P, ctx.need v + ctx.F.card := by
          rw [sum_add_distrib, sum_boole, Nat.cast_id]
          congr 2; ext v; simp only [mem_filter, and_iff_right_iff_imp]; exact fun h => ctx.hFsub h
        rw [← h1]
        calc ∑ v ∈ ctx.P, (ctx.need v + if v ∈ ctx.F then 1 else 0) ≤ ∑ _v ∈ ctx.P, 2 := sum_le_sum fun v hv => by
              have hmax := ctx.hsmax v hv; change ctx.d2 v ≤ ctx.d2 ctx.s at hmax
              have hnd := ctx.hneed_def v; rw [if_pos hv] at hnd
              change ctx.need v = if v ∈ ctx.F then ctx.d2 v - 6 else ctx.d2 v - 5 at hnd
              split_ifs at hnd ⊢ <;> omega
          _ = 2 * ctx.P.card := by simp [mul_comm]
      have hsum_eq : ∑ c : Fin 7, ctx.W c = 32 + ∑ v ∈ ctx.P, ctx.need v := by
        have := ctx.sumW_eq_need; have hn3_4 : ctx.n3 = 4 := by have := ctx.heavy_le; have : ctx.n3 ≤ 4 := ctx.hn3_hi; omega
        omega
      have h46_lb : 46 ≤ ∑ c : Fin 7, ctx.W c := by have := hA0_nd_le v1 hv1A; omega
      have hP8 : ctx.P.card = 8 := by have := ctx.hP_le8; omega
      have hF2eq : ctx.F.card = 2 := by omega
      have hHw13 : ctx.w cH1 + ctx.w cH2 = 13 := by have := hA0_nd_le v1 hv1A; omega
      have h2W0 := ctx.two_W0_add_P_le9
      have hW0_0 : (ctx.P.filter fun v => ctx.d4 v = 0).card = 0 := by omega
      let c7 := if ctx.w cH1 = 7 then cH1 else cH2
      have hw7 : ctx.w c7 = 7 := by
        have := (mem_filter.mp hcH1_H).2; have := (mem_filter.mp hcH2_H).2; dsimp only [c7]; split_ifs <;> omega
      have ha7 : ctx.a c7 = 1 := by have := ctx.hw_ab c7; omega
      obtain ⟨A7, hA7_eq⟩ := card_eq_one.mp (by rw [(ctx.card_B4_B3_eq_ab c7).1]; exact ha7)
      have hA7_mem : A7 ∈ ctx.L3.attach.filter fun A => ctx.c3 A = c7 ∧ A.1.card = 4 := hA7_eq ▸ mem_singleton_self A7
      have hA0_subA7 : ctx.A c0 ⊆ A7.1 ∩ ctx.P := fun v hv => by
        have hd4_1 : ctx.d4 v = 1 := by
          have hq := ctx.P_q_le3 (ctx.hAsub c0 hv); by_contra hne1
          have : 1 ≤ (ctx.P.filter fun x => ctx.d4 x = 0).card := card_pos.mpr ⟨v, mem_filter.mpr ⟨ctx.hAsub c0 hv, by omega⟩⟩; omega
        obtain ⟨b, hb⟩ := card_pos.mp (by omega : 0 < ctx.d4 v)
        obtain ⟨hbL, hb4, hvb⟩ := mem_filter.mp hb
        let A : ↑ctx.L3 := ⟨b, mem_filter.mpr ⟨hbL, by omega⟩⟩
        have hvSA : v ∈ ctx.S (ctx.c3 A) := by rw [ctx.hS_def]; exact mem_biUnion.mpr ⟨A, mem_filter.mpr ⟨mem_attach _ _, rfl⟩, hvb⟩
        have hcH : ctx.c3 A ∈ ctx.Heavy := by
          rcases ctx.hw_split (ctx.c3 A) with h4 | h6
          · exact absurd hvSA (hA0_notSL v hv (ctx.c3 A) (mem_filter.mpr ⟨mem_univ _, h4⟩))
          · exact mem_filter.mpr ⟨mem_univ _, h6⟩
        have ha_pos : 1 ≤ ctx.a (ctx.c3 A) := by
          have h1 : 1 ≤ (ctx.L3.attach.filter fun B => ctx.c3 B = ctx.c3 A ∧ B.1.card = 4).card :=
            card_pos.mpr ⟨A, mem_filter.mpr ⟨mem_attach _ _, rfl, hb4⟩⟩
          rw [(ctx.card_B4_B3_eq_ab (ctx.c3 A)).1] at h1; exact h1
        have hc_eq : ctx.c3 A = c7 := by
          have := (mem_filter.mp hcH1_H).2; have := (mem_filter.mp hcH2_H).2
          have := ctx.hw_ab cH1; have := ctx.hw_ab cH2
          rw [hHeq, mem_insert, mem_singleton] at hcH; dsimp only [c7]
          rcases hcH with h1 | h2
          · rw [h1] at ha_pos ⊢; split_ifs; rfl; omega
          · rw [h2] at ha_pos ⊢; split_ifs; omega; rfl
        have hAeq : A = A7 := mem_singleton.mp (hA7_eq ▸ mem_filter.mpr ⟨mem_attach _ _, hc_eq, hb4⟩)
        exact mem_inter.mpr ⟨hAeq ▸ hvb, ctx.hAsub c0 hv⟩
      have hA7_L4 : A7.1 ∈ ctx.L.filter fun b => b.card = 4 := mem_filter.mpr ⟨(mem_filter.mp A7.2).1, (mem_filter.mp hA7_mem).2.2⟩
      rcases ctx.hF_blk A7.1 hA7_L4 (by have := card_le_card hA0_subA7; omega) with heq | hge
      · omega
      · have := card_le_card hA0_subA7; omega
    · have := hA0_nd_le v1 hv1A; omega
  have hW6_subR : ∀ c ∈ ctx.Light, ctx.W c = 6 → ctx.A c ⊆ ctx.P \ (ctx.A c0 ∪ ctx.F) := fun c hcL hW6 v hv => by
    have hcNU : c ∉ U := fun hcU => by have := ctx.all_W_ge7 hno c hcU; omega
    have hvn0 : v ∉ ctx.A c0 := fun h0 => by
      have : 1 ≤ ctx.saved U v := card_pos.mpr ⟨c, mem_filter.mpr ⟨mem_univ c, hcNU, hv⟩⟩
      have := (hst v h0).2.2.1; omega
    have hvnF : v ∉ ctx.F := fun hF => by
      have hv1_nAc : v1 ∉ ctx.A c := fun hA => by
        have : 1 ≤ ctx.saved U v1 := card_pos.mpr ⟨c, mem_filter.mpr ⟨mem_univ c, hcNU, hA⟩⟩
        have := (hst v1 hv1A).2.2.1; omega
      have hv1_nSc := hA0_notSL v1 hv1A c hcL
      have hwc4 := (mem_filter.mp hcL).2
      have hav := ctx.avail_light_ge2 (ctx.hAsub c0 hv1A) hwc4 hv1_nSc
      have hmnf := ctx.moveNF hv1A hv1_nSc hv1_nAc (by omega) hwc0_4 hwc4 (by omega) hv1_nF
      have h1 : 1 ≤ (ctx.A c ∩ ctx.F).card := card_pos.mpr ⟨v, mem_inter.mpr ⟨hv, hF⟩⟩
      have hsd := card_sdiff_add_card_inter (ctx.A c) ctx.F
      rw [hWnf0] at hmnf; dsimp only [CtxH1.W, CtxH1.Wnf] at hW6 hmnf; omega
    exact mem_sdiff.mpr ⟨ctx.hAsub c hv, fun hu => by rcases mem_union.mp hu with h0 | hF; exact hvn0 h0; exact hvnF hF⟩
  have hno_f0_Wnf5 : ∀ f0 ∈ ctx.F, f0 ∉ ctx.S c0 → ∀ c ∈ ctx.Light, c ≠ c0 → f0 ∈ ctx.A c → 6 ≤ ctx.Wnf c := fun f0 hf0F hf0_nS0 c hcL hne hf0A => by
    by_contra hlt6
    have hwc4 := (mem_filter.mp hcL).2
    have hwc3 := ctx.hw_ge3 c
    have hex_v : ∃ v ∈ ctx.A c0, v ∉ ctx.A c := by
      by_contra hall; push Not at hall
      have hsub : ctx.A c0 ⊆ ctx.A c \ ctx.F := fun v hv =>
        mem_sdiff.mpr ⟨hall v hv, fun hF => disjoint_left.mp hA0_disjF hv hF⟩
      have := hA0_ge3.trans (card_le_card hsub); dsimp only [CtxH1.Wnf] at hlt6; omega
    obtain ⟨v, hvA0, hvnAc⟩ := hex_v
    have hvnF : v ∉ ctx.F := fun hF => disjoint_left.mp hA0_disjF hvA0 hF
    have hvnSc := hA0_notSL v hvA0 c hcL
    have hav_v := ctx.avail_light_ge2 (ctx.hAsub c0 hvA0) hwc4 hvnSc
    have hf0_nA0 : f0 ∉ ctx.A c0 := fun h0 => disjoint_left.mp hA0_disjF h0 hf0F
    have hav_f := ctx.avail_light_ge2 (ctx.hFsub hf0F) hwc0_4 hf0_nS0
    have hsw := ctx.swap2NF hwc0_4 hwc4 hvA0 hvnF hvnSc hvnAc (by omega) hf0A hf0F hf0_nS0 hf0_nA0 (by omega)
    omega
  exact ⟨hP5, hA0_notSL, hA0_dL, hLight_W, hmaster, hA0_nd_le, hs_nd3, hHw_ge13, hW6_subR, hno_f0_Wnf5⟩

set_option maxHeartbeats 600000 in
private lemma no_w3_W7_H2 (ctx : CtxH1) {U : Finset (Fin 7)} (hP4 : 4 ≤ ctx.P.card)
    {cH1 cH2 : Fin 7} (hHne : cH1 ≠ cH2) (hHeq : ctx.Heavy = {cH1, cH2})
    (hno : ∀ c ∈ U, ¬ ctx.CanLast U c) {c0 : Fin 7} (hc0U : c0 ∈ U) (hc0L : c0 ∈ ctx.Light)
    (hW0_7 : ctx.W c0 = 7) (hwc0_3 : ctx.w c0 = 3) : False := by
  have hH2 : ctx.Heavy.card = 2 := by rw [hHeq, card_pair hHne]
  have hcH1_H : cH1 ∈ ctx.Heavy := hHeq ▸ mem_insert_self cH1 {cH2}
  have hcH2_H : cH2 ∈ ctx.Heavy := hHeq ▸ mem_insert_of_mem (mem_singleton_self cH2)
  have hwH1_le8 : ctx.w cH1 ≤ 8 := by by_contra hgt; have : ctx.Heavy.card = 1 := ctx.h9_H1 cH1 (by omega); omega
  have hwH2_le8 : ctx.w cH2 ≤ 8 := by by_contra hgt; have : ctx.Heavy.card = 1 := ctx.h9_H1 cH2 (by omega); omega
  have hwH1_ge6 : 6 ≤ ctx.w cH1 := (mem_filter.mp hcH1_H).2
  have hwH2_ge6 : 6 ≤ ctx.w cH2 := (mem_filter.mp hcH2_H).2
  obtain ⟨hP5, hA0_notSL, hA0_dL, _, hmaster, hA0_nd_le, hs_nd3, hHw_ge13, _, _⟩ :=
    master_W7_H2 ctx hP4 hHne hHeq hno hc0U hc0L hW0_7
  have hsum51 := ctx.sumW_P5 hP5
  have hA0_4 : (ctx.A c0).card = 4 := by dsimp only [CtxH1.W] at hW0_7; omega
  have hst := ctx.stuck_W7_char hc0U hW0_7 (hno c0 hc0U)
  have hA0_disjF : Disjoint (ctx.A c0) ctx.F := disjoint_left.mpr fun v hv hF => (hst v hv).2.1 hF
  have hA0_w_bound : ∀ v ∈ ctx.A c0, ∀ A : ↑ctx.L3, v ∈ A.1 → ctx.w (ctx.c3 A) ≤ 3 + A.1.card := fun v hv A hvA => by
    by_contra hlt
    have hvS : v ∈ ctx.S (ctx.c3 A) := by rw [ctx.hS_def]; exact mem_biUnion.mpr ⟨A, mem_filter.mpr ⟨mem_attach _ _, rfl⟩, hvA⟩
    have hne0 : ctx.c3 A ≠ c0 := fun h => (ctx.hAval c0 v hv).1 (h ▸ hvS)
    have h1 : 1 ≤ (univ.filter fun c' : Fin 7 => c' ≠ c0 ∧ v ∈ ctx.S c' ∧
        (ctx.w c' ≤ 4 ∨ ∃ B : ↑ctx.L3, ctx.c3 B = c' ∧ v ∈ B.1 ∧ ctx.w c0 + B.1.card < ctx.w c')).card :=
      card_pos.mpr ⟨ctx.c3 A, mem_filter.mpr ⟨mem_univ _, hne0, hvS, Or.inr ⟨A, rfl, hvA, by omega⟩⟩⟩
    have hHb := ctx.Hbonus_ge_light_and_heavy v c0
    have h0 := (hst v hv).1; omega
  have hA0_not_w8 : ∀ v ∈ ctx.A c0, ∀ x : Fin 7, ctx.w x = 8 → v ∉ ctx.S x := fun v hv x hw8 hvS => by
    rw [ctx.hS_def] at hvS; obtain ⟨A, hAF, hvA⟩ := mem_biUnion.mp hvS
    have hAc := (mem_filter.mp hAF).2; have h4 := ctx.hb4 A.1 (mem_filter.mp A.2).1
    have := hA0_w_bound v hv A hvA; rw [hAc] at this; omega
  by_cases h8 : ctx.w cH1 = 8 ∨ ctx.w cH2 = 8
  · obtain ⟨v1, hv1A, hv1_d4⟩ := ctx.exists_d4_1_of_card3_disjF (ctx.hAsub c0) (by omega) hA0_disjF
    have hv1_dL1 : ctx.d4 v1 + ctx.d3 v1 ≤ 1 := by
      have hsub : (univ.filter fun x : Fin 7 => v1 ∈ ctx.S x) ⊆ (if ctx.w cH1 = 8 then {cH2} else {cH1}) := fun x hx => by
        have hvSx := (mem_filter.mp hx).2
        rcases ctx.hw_split x with h4 | h6
        · exact absurd hvSx (hA0_notSL v1 hv1A x (mem_filter.mpr ⟨mem_univ x, h4⟩))
        · have hxH : x ∈ ctx.Heavy := mem_filter.mpr ⟨mem_univ x, h6⟩
          rw [hHeq, mem_insert, mem_singleton] at hxH
          split_ifs with h1
          · rcases hxH with rfl | rfl; exact absurd hvSx (hA0_not_w8 v1 hv1A x h1); exact mem_singleton_self x
          · rcases hxH with rfl | rfl; exact mem_singleton_self x; exact absurd hvSx (hA0_not_w8 v1 hv1A x (by omega))
      rw [← ctx.card_S_mem_eq_dL3 v1]; exact (card_le_card hsub).trans (by split_ifs <;> simp)
    have hv1_nF : v1 ∉ ctx.F := fun hF => disjoint_left.mp hA0_disjF hv1A hF
    have hv1_nd4 : ctx.need v1 = 4 := by
      have h12 := ctx.deg12 v1; have hnd := ctx.hneed_def v1
      rw [if_pos (ctx.hAsub c0 hv1A), if_neg hv1_nF] at hnd; change ctx.need v1 = ctx.d2 v1 - 5 at hnd; omega
    have hHw_ge15 : 15 ≤ ctx.w cH1 + ctx.w cH2 := by
      obtain ⟨b, hb⟩ := card_pos.mp (by omega : 0 < ctx.d4 v1)
      obtain ⟨hbL, hb4, hvb⟩ := mem_filter.mp hb
      let A : ↑ctx.L3 := ⟨b, mem_filter.mpr ⟨hbL, by omega⟩⟩
      have hvSA : v1 ∈ ctx.S (ctx.c3 A) := by rw [ctx.hS_def]; exact mem_biUnion.mpr ⟨A, mem_filter.mpr ⟨mem_attach _ _, rfl⟩, hvb⟩
      have hcH : ctx.c3 A ∈ ctx.Heavy := by
        rcases ctx.hw_split (ctx.c3 A) with h4 | h6
        · exact absurd hvSA (hA0_notSL v1 hv1A (ctx.c3 A) (mem_filter.mpr ⟨mem_univ _, h4⟩))
        · exact mem_filter.mpr ⟨mem_univ _, h6⟩
      have hw_ne8 : ctx.w (ctx.c3 A) ≠ 8 := fun hw8 => hA0_not_w8 v1 hv1A (ctx.c3 A) hw8 hvSA
      have ha_pos : 1 ≤ ctx.a (ctx.c3 A) := by
        have h1 : 1 ≤ (ctx.L3.attach.filter fun B => ctx.c3 B = ctx.c3 A ∧ B.1.card = 4).card :=
          card_pos.mpr ⟨A, mem_filter.mpr ⟨mem_attach _ _, rfl, hb4⟩⟩
        rw [(ctx.card_B4_B3_eq_ab (ctx.c3 A)).1] at h1; exact h1
      have hw_ge7 : 7 ≤ ctx.w (ctx.c3 A) := by have := ctx.hw_ab (ctx.c3 A); have := (mem_filter.mp hcH).2; omega
      rw [hHeq, mem_insert, mem_singleton] at hcH
      rcases hcH with h1 | h2
      · rw [h1] at hw_ne8 hw_ge7; omega
      · rw [h2] at hw_ne8 hw_ge7; omega
    have := hA0_nd_le v1 hv1A; omega
  have hwH1_le7 : ctx.w cH1 ≤ 7 := by omega
  have hwH2_le7 : ctx.w cH2 ≤ 7 := by omega
  have hno_0110 : ∀ v ∈ ctx.A c0, ctx.d2 v ≤ 9 := fun v hv => by
    by_contra hgt
    have hvnF : v ∉ ctx.F := fun hF => disjoint_left.mp hA0_disjF hv hF
    have hnd : 5 ≤ ctx.need v := by
      have h1 := ctx.hneed_def v; rw [if_pos (ctx.hAsub c0 hv), if_neg hvnF] at h1
      change ctx.need v = ctx.d2 v - 5 at h1; omega
    have hs4 : 4 ≤ ctx.need ctx.s := by
      have hmax := ctx.hsmax v (ctx.hAsub c0 hv); change ctx.d2 v ≤ ctx.d2 ctx.s at hmax
      have hns := ctx.hneed_def ctx.s; rw [if_pos (ctx.hFsub ctx.hsF), if_pos ctx.hsF] at hns
      change ctx.need ctx.s = ctx.d2 ctx.s - 6 at hns; omega
    have := hA0_nd_le v hv; omega
  have hA0_d4 : ∀ v ∈ ctx.A c0, ctx.d4 v = 1 := fun v hv => by
    have hq := ctx.P_q_le3 (ctx.hAsub c0 hv); have h12 := ctx.deg12 v; have hd9 := hno_0110 v hv
    by_contra hne1
    have hd4_0 : ctx.d4 v = 0 := by omega
    have hd3_2 : ctx.d3 v = 2 := by have := (hA0_dL v hv).2; omega
    have hS_eq : (univ.filter fun x : Fin 7 => v ∈ ctx.S x) = ctx.Heavy := by
      refine eq_of_subset_of_card_le (fun x hx => ?_) (by rw [ctx.card_S_mem_eq_dL3 v]; omega)
      rcases ctx.hw_split x with h4 | h6
      · exact absurd (mem_filter.mp hx).2 (hA0_notSL v hv x (mem_filter.mpr ⟨mem_univ x, h4⟩))
      · exact mem_filter.mpr ⟨mem_univ x, h6⟩
    have hle6 : ∀ x ∈ ctx.Heavy, ctx.w x ≤ 6 := fun x hx => by
      have hvS : v ∈ ctx.S x := (mem_filter.mp (show _ ∈ univ.filter fun x : Fin 7 => _ ∈ ctx.S x from hS_eq.symm ▸ hx)).2
      rw [ctx.hS_def] at hvS; obtain ⟨A, hAF, hvA⟩ := mem_biUnion.mp hvS
      have hAc := (mem_filter.mp hAF).2; have h3 := (mem_filter.mp A.2).2; have h4 := ctx.hb4 A.1 (mem_filter.mp A.2).1
      have hA3 : A.1.card = 3 := by
        by_contra hne3; have : 1 ≤ ctx.d4 v := card_pos.mpr ⟨A.1, mem_filter.mpr ⟨(mem_filter.mp A.2).1, by omega, hvA⟩⟩; omega
      have := hA0_w_bound v hv A hvA; rw [hAc] at this; omega
    have := hle6 cH1 hcH1_H; have := hle6 cH2 hcH2_H; omega
  by_cases h77 : ctx.w cH1 + ctx.w cH2 = 14
  · -- (7, 7): no 3-block of cH1 or cH2 can touch A c0 => all 4 of A c0 are (1,0,9) (need=4) in 2 4-blocks => |F| >= 3 => P >= 7 => sumW <= 50 < 51!
    have hw1_7 : ctx.w cH1 = 7 := by omega
    have hw2_7 : ctx.w cH2 = 7 := by omega
    have hA0_d3_0 : ∀ v ∈ ctx.A c0, ctx.d3 v = 0 := fun v hv => by
      by_contra hpos
      obtain ⟨b, hb⟩ := card_pos.mp (by omega : 0 < ctx.d3 v)
      obtain ⟨hbL, hb3, hvb⟩ := mem_filter.mp hb
      let A : ↑ctx.L3 := ⟨b, mem_filter.mpr ⟨hbL, by omega⟩⟩
      have hvSA : v ∈ ctx.S (ctx.c3 A) := by rw [ctx.hS_def]; exact mem_biUnion.mpr ⟨A, mem_filter.mpr ⟨mem_attach _ _, rfl⟩, hvb⟩
      have hcH : ctx.c3 A ∈ ctx.Heavy := by
        rcases ctx.hw_split (ctx.c3 A) with h4 | h6
        · exact absurd hvSA (hA0_notSL v hv (ctx.c3 A) (mem_filter.mpr ⟨mem_univ _, h4⟩))
        · exact mem_filter.mpr ⟨mem_univ _, h6⟩
      have hle6 : ctx.w (ctx.c3 A) ≤ 6 := by have := hA0_w_bound v hv A hvb; have hA3 : A.1.card = 3 := hb3; omega
      rw [hHeq, mem_insert, mem_singleton] at hcH; rcases hcH with h1 | h2
      · rw [h1] at hle6; omega
      · rw [h2] at hle6; omega
    let F4H := ctx.L3.attach.filter fun A => ctx.c3 A ∈ ctx.Heavy ∧ A.1.card = 4
    have hF4H_2 : F4H.card = 2 := by
      have ha1 : ctx.a cH1 = 1 := by have := ctx.hw_ab cH1; omega
      have ha2 : ctx.a cH2 = 1 := by have := ctx.hw_ab cH2; omega
      have hu : F4H = (ctx.L3.attach.filter fun A => ctx.c3 A = cH1 ∧ A.1.card = 4) ∪
          (ctx.L3.attach.filter fun A => ctx.c3 A = cH2 ∧ A.1.card = 4) := by
        ext A; simp only [F4H, hHeq, mem_filter, mem_union, mem_insert, mem_singleton, mem_attach, true_and]; tauto
      have hd : Disjoint (ctx.L3.attach.filter fun A => ctx.c3 A = cH1 ∧ A.1.card = 4)
          (ctx.L3.attach.filter fun A => ctx.c3 A = cH2 ∧ A.1.card = 4) := disjoint_left.mpr fun A h1 h2 =>
        hHne ((mem_filter.mp h1).2.1.symm.trans (mem_filter.mp h2).2.1)
      rw [hu, card_union_of_disjoint hd, (ctx.card_B4_B3_eq_ab cH1).1, (ctx.card_B4_B3_eq_ab cH2).1]; omega
    have hex2 : ∃ A ∈ F4H, 2 ≤ (A.1 ∩ ctx.A c0).card := by
      by_contra hall; push Not at hall
      have hsub : ctx.A c0 ⊆ F4H.biUnion fun A => A.1 ∩ ctx.A c0 := fun v hv => by
        have hd4 := hA0_d4 v hv
        obtain ⟨b, hb⟩ := card_pos.mp (by omega : 0 < ctx.d4 v)
        obtain ⟨hbL, hb4, hvb⟩ := mem_filter.mp hb
        let A : ↑ctx.L3 := ⟨b, mem_filter.mpr ⟨hbL, by omega⟩⟩
        have hvSA : v ∈ ctx.S (ctx.c3 A) := by rw [ctx.hS_def]; exact mem_biUnion.mpr ⟨A, mem_filter.mpr ⟨mem_attach _ _, rfl⟩, hvb⟩
        have hcH : ctx.c3 A ∈ ctx.Heavy := by
          rcases ctx.hw_split (ctx.c3 A) with h4 | h6
          · exact absurd hvSA (hA0_notSL v hv (ctx.c3 A) (mem_filter.mpr ⟨mem_univ _, h4⟩))
          · exact mem_filter.mpr ⟨mem_univ _, h6⟩
        exact mem_biUnion.mpr ⟨A, mem_filter.mpr ⟨mem_attach _ _, hcH, hb4⟩, mem_inter.mpr ⟨hvb, hv⟩⟩
      have h1 := (card_le_card hsub).trans card_biUnion_le
      have h2 : ∑ A ∈ F4H, (A.1 ∩ ctx.A c0).card ≤ ∑ _A ∈ F4H, 1 := sum_le_sum fun A hA => by have := hall A hA; omega
      simp only [sum_const, smul_eq_mul, mul_one, hF4H_2] at h2; omega
    obtain ⟨A, hAF, hA2⟩ := hex2
    have hA4L : A.1 ∈ ctx.L.filter fun b => b.card = 4 := mem_filter.mpr ⟨(mem_filter.mp A.2).1, (mem_filter.mp hAF).2.2⟩
    have hAP2 : 2 ≤ (A.1 ∩ ctx.P).card := hA2.trans (card_le_card fun v hv => mem_inter.mpr ⟨(mem_inter.mp hv).1, ctx.hAsub c0 (mem_inter.mp hv).2⟩)
    have hF3 : 3 ≤ ctx.F.card := by
      rcases ctx.hF_blk A.1 hA4L hAP2 with heq | hge
      · have hc := card_le_card (union_subset (ctx.hAsub c0) ctx.hFsub); rw [card_union_of_disjoint hA0_disjF] at hc; omega
      · omega
    have hP7 : 7 ≤ ctx.P.card := by
      have hc := card_le_card (union_subset (ctx.hAsub c0) ctx.hFsub); rw [card_union_of_disjoint hA0_disjF] at hc; omega
    have hsum50 := ctx.sumW_P7 hP7
    obtain ⟨v0, hv0⟩ := card_pos.mp (by omega : 0 < (ctx.A c0).card)
    have hv0_nd4 : ctx.need v0 = 4 := by
      have h12 := ctx.deg12 v0; have hd4 := hA0_d4 v0 hv0; have hd3 := hA0_d3_0 v0 hv0
      have hvnF : v0 ∉ ctx.F := fun hF => disjoint_left.mp hA0_disjF hv0 hF
      have hnd := ctx.hneed_def v0; rw [if_pos (ctx.hAsub c0 hv0), if_neg hvnF] at hnd
      change ctx.need v0 = ctx.d2 v0 - 5 at hnd; omega
    have := hA0_nd_le v0 hv0; omega
  · -- (7, 6): all 4 vertices of A c0 have d4 = 1, so ALL 4 lie in the SINGLE 4-block A7 of the w=7 Heavy color => |F| >= 5 => P >= 9 > 8!
    have hHw13 : ctx.w cH1 + ctx.w cH2 = 13 := by omega
    let c7 := if ctx.w cH1 = 7 then cH1 else cH2
    have hw7 : ctx.w c7 = 7 := by dsimp only [c7]; split_ifs <;> omega
    have ha7 : ctx.a c7 = 1 := by have := ctx.hw_ab c7; omega
    obtain ⟨A7, hA7_eq⟩ := card_eq_one.mp (by rw [(ctx.card_B4_B3_eq_ab c7).1]; exact ha7)
    have hA7_mem : A7 ∈ ctx.L3.attach.filter fun A => ctx.c3 A = c7 ∧ A.1.card = 4 := hA7_eq ▸ mem_singleton_self A7
    have hA0_subA7 : ctx.A c0 ⊆ A7.1 ∩ ctx.P := fun v hv => by
      have hd4 := hA0_d4 v hv
      obtain ⟨b, hb⟩ := card_pos.mp (by omega : 0 < ctx.d4 v)
      obtain ⟨hbL, hb4, hvb⟩ := mem_filter.mp hb
      let A : ↑ctx.L3 := ⟨b, mem_filter.mpr ⟨hbL, by omega⟩⟩
      have hvSA : v ∈ ctx.S (ctx.c3 A) := by rw [ctx.hS_def]; exact mem_biUnion.mpr ⟨A, mem_filter.mpr ⟨mem_attach _ _, rfl⟩, hvb⟩
      have hcH : ctx.c3 A ∈ ctx.Heavy := by
        rcases ctx.hw_split (ctx.c3 A) with h4 | h6
        · exact absurd hvSA (hA0_notSL v hv (ctx.c3 A) (mem_filter.mpr ⟨mem_univ _, h4⟩))
        · exact mem_filter.mpr ⟨mem_univ _, h6⟩
      have ha_pos : 1 ≤ ctx.a (ctx.c3 A) := by
        have h1 : 1 ≤ (ctx.L3.attach.filter fun B => ctx.c3 B = ctx.c3 A ∧ B.1.card = 4).card :=
          card_pos.mpr ⟨A, mem_filter.mpr ⟨mem_attach _ _, rfl, hb4⟩⟩
        rw [(ctx.card_B4_B3_eq_ab (ctx.c3 A)).1] at h1; exact h1
      have hc_eq : ctx.c3 A = c7 := by
        have := ctx.hw_ab cH1; have := ctx.hw_ab cH2
        rw [hHeq, mem_insert, mem_singleton] at hcH; dsimp only [c7]
        rcases hcH with h1 | h2
        · rw [h1] at ha_pos ⊢; split_ifs; rfl; omega
        · rw [h2] at ha_pos ⊢; split_ifs; omega; rfl
      have hAeq : A = A7 := mem_singleton.mp (hA7_eq ▸ mem_filter.mpr ⟨mem_attach _ _, hc_eq, hb4⟩)
      exact mem_inter.mpr ⟨hAeq ▸ hvb, ctx.hAsub c0 hv⟩
    have hA7_L4 : A7.1 ∈ ctx.L.filter fun b => b.card = 4 := mem_filter.mpr ⟨(mem_filter.mp A7.2).1, (mem_filter.mp hA7_mem).2.2⟩
    rcases ctx.hF_blk A7.1 hA7_L4 (by have := card_le_card hA0_subA7; omega) with heq | hge
    · have hc := card_le_card (union_subset (ctx.hAsub c0) ctx.hFsub); rw [card_union_of_disjoint hA0_disjF] at hc; omega
    · have hc := card_le_card (union_subset (ctx.hAsub c0) ctx.hFsub); rw [card_union_of_disjoint hA0_disjF] at hc
      have := card_le_card hA0_subA7; have := ctx.hP_le8; omega

set_option maxHeartbeats 800000 in
private lemma no_w4_W7_H2_77 (ctx : CtxH1) {U : Finset (Fin 7)} (hP4 : 4 ≤ ctx.P.card)
    {cH1 cH2 : Fin 7} (hHne : cH1 ≠ cH2) (hHeq : ctx.Heavy = {cH1, cH2})
    (hno : ∀ c ∈ U, ¬ ctx.CanLast U c) {c0 : Fin 7} (hc0U : c0 ∈ U) (hc0L : c0 ∈ ctx.Light)
    (hW0_7 : ctx.W c0 = 7) (hwc0_4 : ctx.w c0 = 4)
    (hw1_7 : ctx.w cH1 = 7) (hw2_7 : ctx.w cH2 = 7) (hP7 : ctx.P.card = 7) : False := by
  have hH2 : ctx.Heavy.card = 2 := by rw [hHeq, card_pair hHne]
  have hL5 : ctx.Light.card = 5 := by have := ctx.light_add_heavy; omega
  obtain ⟨hP5, hA0_notSL, hA0_dL, hLight_W, hmaster, hA0_nd_le, hs_nd3, _, hW6_subR, hno_f0_Wnf5⟩ :=
    master_W7_H2 ctx hP4 hHne hHeq hno hc0U hc0L hW0_7
  let UL := U ∩ ctx.Light
  change ∀ c ∈ ctx.Light, 6 + (if c ∈ UL then 1 else 0) + (if ctx.s ∈ ctx.A c then 1 else 0) ≤ ctx.W c at hLight_W
  change 30 + UL.card + _ + _ + _ + _ ≤ _ at hmaster
  change ∀ v ∈ ctx.A c0, ctx.need v ≤ UL.card + _ + _ at hA0_nd_le
  have hsum50 := ctx.sumW_P7 (by omega)
  have hA0_3 : (ctx.A c0).card = 3 := by dsimp only [CtxH1.W] at hW0_7; omega
  have hst := ctx.stuck_W7_char hc0U hW0_7 (hno c0 hc0U)
  have hA0_disjF : Disjoint (ctx.A c0) ctx.F := disjoint_left.mpr fun v hv hF => (hst v hv).2.1 hF
  have hF2 : 2 ≤ ctx.F.card := ctx.hF_ge2 hP4
  obtain ⟨f0, hf0F, hf0_nS0⟩ := ctx.exists_F_notMem_S_of_w4 hP4 hwc0_4 (card_pos.mp (by omega)) hA0_disjF
  have hA0_nd_le3 : ∀ v ∈ ctx.A c0, ctx.need v ≤ 3 := fun v hv => by
    have := hA0_nd_le v hv; omega
  have hA0_type : ∀ v ∈ ctx.A c0, (ctx.d4 v = 1 ∧ ctx.d3 v = 1 ∧ ctx.need v = 2) ∨ (ctx.d4 v = 0 ∧ ctx.d3 v = 2 ∧ ctx.need v = 3) := fun v hv => by
    have h12 := ctx.deg12 v; have hq := ctx.P_q_le3 (ctx.hAsub c0 hv)
    have hvnF : v ∉ ctx.F := fun hF => disjoint_left.mp hA0_disjF hv hF
    have hnd := ctx.hneed_def v; rw [if_pos (ctx.hAsub c0 hv), if_neg hvnF] at hnd
    change ctx.need v = ctx.d2 v - 5 at hnd
    have hle3 := hA0_nd_le3 v hv; have := hA0_dL v hv
    by_cases hd4 : ctx.d4 v = 1
    · left; omega
    · right; omega
  let B117 := (ctx.A c0).filter fun v => ctx.d4 v = 1
  have hB117_le2 : B117.card ≤ 2 := by
    have h1 := ctx.card_117_sub_H2_le hHne (T := B117) fun v hv => by
      obtain ⟨hvA, hd4⟩ := mem_filter.mp hv
      have hd3 : ctx.d3 v = 1 := by rcases hA0_type v hvA with ⟨_, h, _⟩ | ⟨h0, _, _⟩; exact h; omega
      refine ⟨hd4, hd3, fun c hvSc => ?_⟩
      rcases ctx.hw_split c with h4 | h6
      · exact absurd hvSc (hA0_notSL v hvA c (mem_filter.mpr ⟨mem_univ c, h4⟩))
      · have hcH : c ∈ ctx.Heavy := mem_filter.mpr ⟨mem_univ c, h6⟩
        rw [hHeq, mem_insert, mem_singleton] at hcH; exact hcH
    have h2 := ab_cross_le2 (ctx.hw_ab cH1) (ctx.hw_ab cH2) (by omega) (by omega) (by omega) (by omega) (Or.inl ⟨by omega, by omega⟩)
    omega
  obtain ⟨v0, hv0⟩ := card_pos.mp (by
    have hct := card_filter_add_card_filter_not (s := ctx.A c0) (p := fun v => ctx.d4 v = 1)
    change B117.card + _ = _ at hct; omega : 0 < ((ctx.A c0).filter fun v => ¬ ctx.d4 v = 1).card)
  have hv0A : v0 ∈ ctx.A c0 := (mem_filter.mp hv0).1
  have hv0_028 : ctx.d4 v0 = 0 ∧ ctx.d3 v0 = 2 ∧ ctx.need v0 = 3 := by
    rcases hA0_type v0 hv0A with ⟨h1, _, _⟩ | h; exact absurd h1 (mem_filter.mp hv0).2; exact h
  have hUL_ex3 : UL.card + ((ctx.A cH1).erase ctx.s).card + ((ctx.A cH2).erase ctx.s).card = 3 := by
    have := hA0_nd_le v0 hv0A; omega
  have hv0_inH : v0 ∈ ctx.S cH1 ∧ v0 ∈ ctx.S cH2 := by
    have hS_eq : (univ.filter fun x : Fin 7 => v0 ∈ ctx.S x) = ctx.Heavy := by
      refine eq_of_subset_of_card_le (fun x hx => ?_) (by rw [ctx.card_S_mem_eq_dL3 v0]; omega)
      rcases ctx.hw_split x with h4 | h6
      · exact absurd (mem_filter.mp hx).2 (hA0_notSL v0 hv0A x (mem_filter.mpr ⟨mem_univ x, h4⟩))
      · exact mem_filter.mpr ⟨mem_univ x, h6⟩
    have hm1 : cH1 ∈ univ.filter fun x : Fin 7 => v0 ∈ ctx.S x := hS_eq.symm ▸ (hHeq ▸ mem_insert_self cH1 {cH2})
    have hm2 : cH2 ∈ univ.filter fun x : Fin 7 => v0 ∈ ctx.S x := hS_eq.symm ▸ (hHeq ▸ mem_insert_of_mem (mem_singleton_self cH2))
    exact ⟨(mem_filter.mp hm1).2, (mem_filter.mp hm2).2⟩
  have hUL_ge3 : 3 ≤ UL.card := by
    have h1 := ctx.hAdeg v0 (ctx.hAsub c0 hv0A)
    have hsub : (univ.filter fun c : Fin 7 => v0 ∈ ctx.A c) ⊆ UL := fun c hc => by
      have hvAc := (mem_filter.mp hc).2
      have hcL : c ∈ ctx.Light := by
        rcases ctx.hw_split c with h4 | h6
        · exact mem_filter.mpr ⟨mem_univ c, h4⟩
        · have hcH : c ∈ ctx.Heavy := mem_filter.mpr ⟨mem_univ c, h6⟩
          rw [hHeq, mem_insert, mem_singleton] at hcH
          rcases hcH with rfl | rfl
          · exact absurd hv0_inH.1 (ctx.hAval c v0 hvAc).1
          · exact absurd hv0_inH.2 (ctx.hAval c v0 hvAc).1
      have hcU : c ∈ U := by
        by_contra hnU; have : 1 ≤ ctx.saved U v0 := card_pos.mpr ⟨c, mem_filter.mpr ⟨mem_univ c, hnU, hvAc⟩⟩
        have := (hst v0 hv0A).2.2.1; omega
      exact mem_inter.mpr ⟨hcU, hcL⟩
    have := card_le_card hsub; omega
  have hUL3 : UL.card = 3 := by omega
  have hH1_er0 : ((ctx.A cH1).erase ctx.s).card = 0 := by omega
  have hH2_er0 : ((ctx.A cH2).erase ctx.s).card = 0 := by omega
  have hs_nd_eq3 : ctx.need ctx.s = 3 := by omega
  have hsumW50 : ∑ c : Fin 7, ctx.W c = 50 := by omega
  have hLight_eq : ∀ c ∈ ctx.Light, ctx.W c = 6 + (if c ∈ UL then 1 else 0) + (if ctx.s ∈ ctx.A c then 1 else 0) := by
    have huLH : ctx.Light ∪ ctx.Heavy = univ := by
      ext c; simp only [CtxH1.Light, CtxH1.Heavy, mem_union, mem_filter, mem_univ, true_and, iff_true]; exact ctx.hw_split c
    have hdLH : Disjoint ctx.Light ctx.Heavy := disjoint_left.mpr fun c h1 h2 => by
      have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    have hLsum_eq : ∑ c ∈ ctx.Light, ctx.W c = ∑ c ∈ ctx.Light, (6 + (if c ∈ UL then 1 else 0) + (if ctx.s ∈ ctx.A c then 1 else 0)) := by
      have hsp : ∑ c : Fin 7, ctx.W c = ∑ c ∈ ctx.Light, ctx.W c + ∑ c ∈ ctx.Heavy, ctx.W c := by
        conv_lhs => rw [← huLH]; rw [sum_union hdLH]
      have hLlb : ∑ c ∈ ctx.Light, (6 + (if c ∈ UL then 1 else 0) + (if ctx.s ∈ ctx.A c then 1 else 0)) ≤ ∑ c ∈ ctx.Light, ctx.W c :=
        sum_le_sum hLight_W
      have hLval : ∑ c ∈ ctx.Light, (6 + (if c ∈ UL then 1 else 0) + (if ctx.s ∈ ctx.A c then 1 else 0)) =
          30 + UL.card + ∑ c ∈ ctx.Light, (if ctx.s ∈ ctx.A c then 1 else 0) := by
        rw [sum_add_distrib, sum_add_distrib, sum_const, hL5]
        have h1 : ∑ c ∈ ctx.Light, (if c ∈ UL then (1 : ℕ) else 0) = UL.card := by
          rw [sum_boole, Nat.cast_id]; congr 1; ext c; simp [UL]
        rw [h1]; rfl
      have hH1_eq : ∀ x : Fin 7, ctx.w x + ((ctx.A x).erase ctx.s).card + (if ctx.s ∈ ctx.A x then 1 else 0) = ctx.W x := fun x => by
        dsimp only [CtxH1.W]; by_cases hsA : ctx.s ∈ ctx.A x
        · rw [if_pos hsA, card_erase_of_mem hsA]; have := card_pos.mpr ⟨ctx.s, hsA⟩; omega
        · rw [if_neg hsA, erase_eq_of_notMem hsA]; omega
      have hHsum : ∑ c ∈ ctx.Heavy, ctx.W c = 14 + ∑ c ∈ ctx.Heavy, (if ctx.s ∈ ctx.A c then 1 else 0) := by
        rw [hHeq, sum_pair hHne, sum_pair hHne]
        have := hH1_eq cH1; have := hH1_eq cH2; omega
      have hs_tot : ∑ c ∈ ctx.Light, (if ctx.s ∈ ctx.A c then 1 else 0) + ∑ c ∈ ctx.Heavy, (if ctx.s ∈ ctx.A c then 1 else 0) = ctx.need ctx.s := by
        rw [← sum_union hdLH, huLH, sum_boole, Nat.cast_id]; exact ctx.hAdeg ctx.s (ctx.hFsub ctx.hsF)
      omega
    intro c hcL
    by_contra hne
    have hgt : 6 + (if c ∈ UL then 1 else 0) + (if ctx.s ∈ ctx.A c then 1 else 0) < ctx.W c := by
      have := hLight_W c hcL; omega
    have := Finset.sum_lt_sum hLight_W ⟨c, hcL, hgt⟩; omega
  have h2W0 := ctx.two_W0_add_P_le9
  have hW0_le1 : (ctx.P.filter fun v => ctx.d4 v = 0).card ≤ 1 := by omega
  have hPA0_d4 : ∀ v ∈ ctx.P \ ctx.A c0, ctx.d4 v = 1 := fun v hv => by
    obtain ⟨hvP, hvn0⟩ := mem_sdiff.mp hv
    have hq := ctx.P_q_le3 hvP; by_contra hne1
    have hsub : ({v0, v} : Finset (Fin 13)) ⊆ ctx.P.filter fun x => ctx.d4 x = 0 := by
      intro x hx; rw [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact mem_filter.mpr ⟨ctx.hAsub c0 hv0A, hv0_028.1⟩
      · exact mem_filter.mpr ⟨hvP, by omega⟩
    have hc := card_le_card hsub; have hne_v0v : v0 ≠ v := fun h => hvn0 (h ▸ hv0A)
    rw [card_pair hne_v0v] at hc; omega
  have hn3_4 : ctx.n3 = 4 := by have := ctx.heavy_le; have : ctx.n3 ≤ 4 := ctx.hn3_hi; omega
  have hsum_nd18 : ∑ v ∈ ctx.P, ctx.need v = 18 := by have := ctx.sumW_eq_need; omega
  have hB117_eq2 : B117.card = 2 := by
    have hct := card_filter_add_card_filter_not (s := ctx.A c0) (p := fun v => ctx.d4 v = 1)
    have h0_le1 : ((ctx.A c0).filter fun v => ¬ ctx.d4 v = 1).card ≤ 1 :=
      (card_le_card fun v hv => by
        obtain ⟨hvA, hne1⟩ := mem_filter.mp hv
        have := ctx.P_q_le3 (ctx.hAsub c0 hvA)
        exact mem_filter.mpr ⟨ctx.hAsub c0 hvA, by omega⟩).trans hW0_le1
    change B117.card + _ = _ at hct; omega
  have hsumA0_7 : ∑ v ∈ ctx.A c0, ctx.need v = 7 := by
    have hsp : ∑ v ∈ ctx.A c0, ctx.need v =
        ∑ v ∈ B117, ctx.need v + ∑ v ∈ (ctx.A c0).filter (fun v => ¬ ctx.d4 v = 1), ctx.need v :=
      (sum_filter_add_sum_filter_not _ _ _).symm
    have h1 : ∑ v ∈ B117, ctx.need v = 4 := by
      rw [sum_congr rfl fun v hv => by
        obtain ⟨hvA, hd4⟩ := mem_filter.mp hv
        rcases hA0_type v hvA with ⟨_, _, h2⟩ | ⟨h0, _, _⟩; exact h2; omega]
      simp [hB117_eq2]
    have h2 : ∑ v ∈ (ctx.A c0).filter (fun v => ¬ ctx.d4 v = 1), ctx.need v = 3 := by
      have hsing : (ctx.A c0).filter (fun v => ¬ ctx.d4 v = 1) = {v0} :=
        (eq_of_subset_of_card_le (singleton_subset_iff.mpr hv0) (by
          have hct := card_filter_add_card_filter_not (s := ctx.A c0) (p := fun v => ctx.d4 v = 1)
          change B117.card + _ = _ at hct; rw [card_singleton]; omega)).symm
      rw [hsing, sum_singleton]; exact hv0_028.2.2
    omega
  let R := ctx.P \ (ctx.A c0 ∪ ctx.F)
  have hF_odd_card : ctx.F.card % 2 = 1 := by
    have hu : ctx.P = ctx.A c0 ∪ (ctx.F ∪ R) := by
      ext v; simp only [R, mem_union, mem_sdiff]; constructor
      · intro hvP; by_cases h0 : v ∈ ctx.A c0; exact Or.inl h0
        by_cases hF : v ∈ ctx.F; exact Or.inr (Or.inl hF)
        exact Or.inr (Or.inr ⟨hvP, fun h => by rcases h with h | h; exact h0 h; exact hF h⟩)
      · rintro (h0 | hF | ⟨hvP, _⟩); exact ctx.hAsub c0 h0; exact ctx.hFsub hF; exact hvP
    have hd1 : Disjoint (ctx.A c0) (ctx.F ∪ R) := disjoint_left.mpr fun v hv0 hv => by
      rcases mem_union.mp hv with hF | hR
      · exact disjoint_left.mp hA0_disjF hv0 hF
      · exact (mem_sdiff.mp hR).2 (mem_union_left _ hv0)
    have hd2 : Disjoint ctx.F R := disjoint_left.mpr fun v hvF hvR => (mem_sdiff.mp hvR).2 (mem_union_right _ hvF)
    rw [hu, sum_union hd1, sum_union hd2] at hsum_nd18
    have hF_mod : (∑ f ∈ ctx.F, ctx.need f) % 2 = ctx.F.card % 2 := by
      have h1 : ∀ f ∈ ctx.F, ctx.need f % 2 = 1 := fun f hf => by
        have hd4 := hPA0_d4 f (mem_sdiff.mpr ⟨ctx.hFsub hf, fun h0 => disjoint_left.mp hA0_disjF h0 hf⟩)
        have h12 := ctx.deg12 f; have hd6 := ctx.P_d2_ge6 (ctx.hFsub hf); have hnd := ctx.hneed_def f; rw [if_pos (ctx.hFsub hf), if_pos hf] at hnd
        change ctx.need f = ctx.d2 f - 6 at hnd; omega
      rw [Finset.sum_nat_mod, sum_congr rfl h1]; simp
    have hR_mod : (∑ r ∈ R, ctx.need r) % 2 = 0 := by
      have h0 : ∀ r ∈ R, ctx.need r % 2 = 0 := fun r hr => by
        have hrP := (mem_sdiff.mp hr).1
        have hrn0 : r ∉ ctx.A c0 := fun h0 => (mem_sdiff.mp hr).2 (mem_union_left _ h0)
        have hrnF : r ∉ ctx.F := fun hF => (mem_sdiff.mp hr).2 (mem_union_right _ hF)
        have hd4 := hPA0_d4 r (mem_sdiff.mpr ⟨hrP, hrn0⟩)
        have h12 := ctx.deg12 r; have hd6 := ctx.P_d2_ge6 hrP; have hnd := ctx.hneed_def r; rw [if_pos hrP, if_neg hrnF] at hnd
        change ctx.need r = ctx.d2 r - 5 at hnd; omega
      rw [Finset.sum_nat_mod, sum_congr rfl h0]; simp
    omega
  have hF3eq : ctx.F.card = 3 := by
    have hc := card_le_card (union_subset (ctx.hAsub c0) ctx.hFsub); rw [card_union_of_disjoint hA0_disjF] at hc; omega
  have hR1 : R.card = 1 := by
    dsimp only [R]; rw [card_sdiff_of_subset (union_subset (ctx.hAsub c0) ctx.hFsub), card_union_of_disjoint hA0_disjF]; omega
  have hout_char : ∀ o ∈ ctx.Light \ UL, ctx.w o = 4 ∧ ctx.s ∈ ctx.A o := fun o ho => by
    obtain ⟨hoL, hoNUL⟩ := mem_sdiff.mp ho
    have hoNU : o ∉ U := fun h => hoNUL (mem_inter.mpr ⟨h, hoL⟩)
    have hne0 : o ≠ c0 := fun h => hoNU (h ▸ hc0U)
    have hwo4 : ctx.w o ≤ 4 := (mem_filter.mp hoL).2
    have hwo3 : 3 ≤ ctx.w o := ctx.hw_ge3 o
    have hWne6 : ctx.W o ≠ 6 := fun hW6 => by
      have hle : (ctx.A o).card ≤ R.card := card_le_card (hW6_subR o hoL hW6); dsimp only [CtxH1.W] at hW6; omega
    have hWeq := hLight_eq o hoL; rw [if_neg hoNUL] at hWeq
    have hsAo : ctx.s ∈ ctx.A o := by by_contra hns; rw [if_neg hns] at hWeq; omega
    have hW7 : ctx.W o = 7 := by rw [if_pos hsAo] at hWeq; omega
    have hAo_disj0 : Disjoint (ctx.A o) (ctx.A c0) := disjoint_left.mpr fun v hvO hv0 => by
      have : 1 ≤ ctx.saved U v := card_pos.mpr ⟨o, mem_filter.mpr ⟨mem_univ o, hoNU, hvO⟩⟩
      have := (hst v hv0).2.2.1; omega
    have hf0_nAo : f0 ∉ ctx.A o := fun hf0A => by
      have hsubR : ctx.A o \ ctx.F ⊆ R := fun v hv => by
        obtain ⟨hvA, hvnF⟩ := mem_sdiff.mp hv
        exact mem_sdiff.mpr ⟨ctx.hAsub o hvA, fun hu => by rcases mem_union.mp hu with h0 | hF; exact disjoint_left.mp hAo_disj0 hvA h0; exact hvnF hF⟩
      have hWnf_le5 : ctx.Wnf o ≤ 5 := by dsimp only [CtxH1.Wnf]; have := card_le_card hsubR; omega
      have := hno_f0_Wnf5 f0 hf0F hf0_nS0 o hoL hne0 hf0A; omega
    have hAo_sub : ctx.A o ⊆ (ctx.P \ ctx.A c0).erase f0 := fun v hv =>
      mem_erase.mpr ⟨fun h => hf0_nAo (h ▸ hv), mem_sdiff.mpr ⟨ctx.hAsub o hv, fun h0 => disjoint_left.mp hAo_disj0 hv h0⟩⟩
    have hf0_inPA : f0 ∈ ctx.P \ ctx.A c0 := mem_sdiff.mpr ⟨ctx.hFsub hf0F, fun h0 => disjoint_left.mp hA0_disjF h0 hf0F⟩
    have hcard_er : ((ctx.P \ ctx.A c0).erase f0).card = 3 := by
      rw [card_erase_of_mem hf0_inPA, card_sdiff_of_subset (ctx.hAsub c0)]; omega
    have hAo_le3 : (ctx.A o).card ≤ 3 := (card_le_card hAo_sub).trans (by omega)
    dsimp only [CtxH1.W] at hW7
    exact ⟨by omega, hsAo⟩
  have hsumL_18 : ∑ c ∈ ctx.Light, ctx.w c = 18 := by
    have h32 := ctx.sum_w_eq_32_of_H2 hH2
    have huLH : ctx.Light ∪ ctx.Heavy = univ := by
      ext c; simp only [CtxH1.Light, CtxH1.Heavy, mem_union, mem_filter, mem_univ, true_and, iff_true]; exact ctx.hw_split c
    have hdLH : Disjoint ctx.Light ctx.Heavy := disjoint_left.mpr fun c h1 h2 => by
      have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    rw [← huLH, sum_union hdLH, hHeq, sum_pair hHne] at h32; omega
  have hW3_card2 : (ctx.Light.filter fun c => ctx.w c = 3).card = 2 := by
    have hsp := (sum_filter_add_sum_filter_not (s := ctx.Light) (p := fun c => ctx.w c = 3) (f := ctx.w)).symm
    have hct := card_filter_add_card_filter_not (s := ctx.Light) (p := fun c => ctx.w c = 3)
    have h1 : ∑ c ∈ ctx.Light.filter (fun c => ctx.w c = 3), ctx.w c = 3 * (ctx.Light.filter fun c => ctx.w c = 3).card := by
      rw [sum_congr rfl fun c hc => (mem_filter.mp hc).2]; simp [mul_comm]
    have h2 : ∑ c ∈ ctx.Light.filter (fun c => ¬ ctx.w c = 3), ctx.w c = 4 * (ctx.Light.filter fun c => ¬ ctx.w c = 3).card := by
      have hw4 : ∀ c ∈ ctx.Light.filter (fun c => ¬ ctx.w c = 3), ctx.w c = 4 := fun c hc => by
        have := (mem_filter.mp (mem_filter.mp hc).1).2; have := ctx.hw_ge3 c; have := (mem_filter.mp hc).2; omega
      rw [sum_congr rfl hw4]; simp [mul_comm]
    omega
  have hW3_sub_UL : ctx.Light.filter (fun c => ctx.w c = 3) ⊆ UL := fun c hc => by
    obtain ⟨hcL, hw3⟩ := mem_filter.mp hc
    by_contra hNUL; have := (hout_char c (mem_sdiff.mpr ⟨hcL, hNUL⟩)).1; omega
  have hLout2 : (ctx.Light \ UL).card = 2 := by rw [card_sdiff_of_subset inter_subset_right, hL5, hUL3]
  have hW3_s_le1 : ((ctx.Light.filter fun c => ctx.w c = 3).filter fun c => ctx.s ∈ ctx.A c).card ≤ 1 := by
    have hsub : (ctx.Light \ UL) ∪ ((ctx.Light.filter fun c => ctx.w c = 3).filter fun c => ctx.s ∈ ctx.A c) ⊆
        univ.filter fun c : Fin 7 => ctx.s ∈ ctx.A c := by
      intro c hc; rcases mem_union.mp hc with h1 | h2
      · exact mem_filter.mpr ⟨mem_univ c, (hout_char c h1).2⟩
      · exact mem_filter.mpr ⟨mem_univ c, (mem_filter.mp h2).2⟩
    have hdisj : Disjoint (ctx.Light \ UL) ((ctx.Light.filter fun c => ctx.w c = 3).filter fun c => ctx.s ∈ ctx.A c) :=
      disjoint_left.mpr fun c h1 h2 => (mem_sdiff.mp h1).2 (hW3_sub_UL (mem_filter.mp h2).1)
    have hle := card_le_card hsub
    rw [card_union_of_disjoint hdisj, ctx.hAdeg ctx.s (ctx.hFsub ctx.hsF)] at hle; omega
  obtain ⟨c3, hc3⟩ := card_pos.mp (by
    have hct := card_filter_add_card_filter_not (s := ctx.Light.filter fun c => ctx.w c = 3) (p := fun c => ctx.s ∈ ctx.A c)
    omega : 0 < ((ctx.Light.filter fun c => ctx.w c = 3).filter fun c => ctx.s ∉ ctx.A c).card)
  obtain ⟨hc3_3, hsnA3⟩ := mem_filter.mp hc3
  have hc3L : c3 ∈ ctx.Light := (mem_filter.mp hc3_3).1
  have hwc3_3 : ctx.w c3 = 3 := (mem_filter.mp hc3_3).2
  have hc3UL : c3 ∈ UL := hW3_sub_UL hc3_3
  have hWc3_7 : ctx.W c3 = 7 := by have := hLight_eq c3 hc3L; rw [if_pos hc3UL, if_neg hsnA3] at this; exact this
  exact no_w3_W7_H2 ctx hP4 hHne hHeq hno (mem_inter.mp hc3UL).1 hc3L hWc3_7 hwc3_3

set_option maxHeartbeats 1200000 in
private lemma no_w4_W7_H2_86 (ctx : CtxH1) {U : Finset (Fin 7)} (hP4 : 4 ≤ ctx.P.card)
    {c8 c6 : Fin 7} (hHne : c8 ≠ c6) (hHeq : ctx.Heavy = {c8, c6})
    (hno : ∀ c ∈ U, ¬ ctx.CanLast U c) {c0 : Fin 7} (hc0U : c0 ∈ U) (hc0L : c0 ∈ ctx.Light)
    (hW0_7 : ctx.W c0 = 7) (hwc0_4 : ctx.w c0 = 4)
    (hw8 : ctx.w c8 = 8) (hw6 : ctx.w c6 = 6) (hP7_eq : ctx.P.card = 7) : False := by
  have hH2 : ctx.Heavy.card = 2 := by rw [hHeq, card_pair hHne]
  have hL5 : ctx.Light.card = 5 := by have := ctx.light_add_heavy; omega
  have ha8 : ctx.a c8 = 2 := by have := ctx.hw_ab c8; omega
  have hb8 : ctx.b c8 = 0 := by have := ctx.hw_ab c8; omega
  have ha6 : ctx.a c6 = 0 := by have := ctx.hw_ab c6; omega
  have hb6 : ctx.b c6 = 2 := by have := ctx.hw_ab c6; omega
  obtain ⟨hP5, hA0_notSL, hA0_dL, hLight_W, hmaster, hA0_nd_le, hs_nd3, _, hW6_subR, hno_f0_Wnf5⟩ :=
    master_W7_H2 ctx hP4 hHne hHeq hno hc0U hc0L hW0_7
  let UL := U ∩ ctx.Light
  change ∀ c ∈ ctx.Light, 6 + (if c ∈ UL then 1 else 0) + (if ctx.s ∈ ctx.A c then 1 else 0) ≤ ctx.W c at hLight_W
  change 30 + UL.card + _ + _ + _ + _ ≤ _ at hmaster
  change ∀ v ∈ ctx.A c0, ctx.need v ≤ UL.card + _ + _ at hA0_nd_le
  have hsum50 := ctx.sumW_P7 (by omega)
  have hA0_3 : (ctx.A c0).card = 3 := by dsimp only [CtxH1.W] at hW0_7; omega
  have hst := ctx.stuck_W7_char hc0U hW0_7 (hno c0 hc0U)
  have hA0_disjF : Disjoint (ctx.A c0) ctx.F := disjoint_left.mpr fun v hv hF => (hst v hv).2.1 hF
  have hF2 : 2 ≤ ctx.F.card := ctx.hF_ge2 hP4
  obtain ⟨f0, hf0F, hf0_nS0⟩ := ctx.exists_F_notMem_S_of_w4 hP4 hwc0_4 (card_pos.mp (by omega)) hA0_disjF
  have hA0_nd_le3 : ∀ v ∈ ctx.A c0, ctx.need v ≤ 3 := fun v hv => by
    have := hA0_nd_le v hv; omega
  have hA0_117 : ∀ v ∈ ctx.A c0, ctx.d4 v = 1 ∧ ctx.d3 v = 1 ∧ ctx.need v = 2 ∧ v ∈ ctx.S c8 ∧ v ∈ ctx.S c6 := fun v hv => by
    have h12 := ctx.deg12 v; have hq := ctx.P_q_le3 (ctx.hAsub c0 hv)
    have hvnF : v ∉ ctx.F := fun hF => disjoint_left.mp hA0_disjF hv hF
    have hnd := ctx.hneed_def v; rw [if_pos (ctx.hAsub c0 hv), if_neg hvnF] at hnd
    change ctx.need v = ctx.d2 v - 5 at hnd
    have hle3 := hA0_nd_le3 v hv; have hdL := hA0_dL v hv
    have hd4_1 : ctx.d4 v = 1 := by
      by_contra hne1
      have hd4_0 : ctx.d4 v = 0 := by omega
      have hd3_2 : ctx.d3 v = 2 := by omega
      have hS_eq : (univ.filter fun x : Fin 7 => v ∈ ctx.S x) = ctx.Heavy := by
        refine eq_of_subset_of_card_le (fun x hx => ?_) (by rw [ctx.card_S_mem_eq_dL3 v]; omega)
        rcases ctx.hw_split x with h4 | h6
        · exact absurd (mem_filter.mp hx).2 (hA0_notSL v hv x (mem_filter.mpr ⟨mem_univ x, h4⟩))
        · exact mem_filter.mpr ⟨mem_univ x, h6⟩
      have hm8 : c8 ∈ univ.filter fun x : Fin 7 => v ∈ ctx.S x := hS_eq.symm ▸ (hHeq ▸ mem_insert_self c8 {c6})
      have hvS8 : v ∈ ctx.S c8 := (mem_filter.mp hm8).2
      rw [ctx.hS_def] at hvS8; obtain ⟨A, hAF, hvA⟩ := mem_biUnion.mp hvS8
      have hAc := (mem_filter.mp hAF).2; have h3 := (mem_filter.mp A.2).2; have h4 := ctx.hb4 A.1 (mem_filter.mp A.2).1
      by_cases hA4 : A.1.card = 4
      · have : 1 ≤ ctx.d4 v := card_pos.mpr ⟨A.1, mem_filter.mpr ⟨(mem_filter.mp A.2).1, hA4, hvA⟩⟩; omega
      · have hA3 : A.1.card = 3 := by omega
        have : 1 ≤ ctx.b c8 := by rw [← (ctx.card_B4_B3_eq_ab c8).2]; exact card_pos.mpr ⟨A, mem_filter.mpr ⟨mem_attach _ _, hAc, hA3⟩⟩
        omega
    have hd3_1 : ctx.d3 v = 1 := by omega
    have hS_eq : (univ.filter fun x : Fin 7 => v ∈ ctx.S x) = ctx.Heavy := by
      refine eq_of_subset_of_card_le (fun x hx => ?_) (by rw [ctx.card_S_mem_eq_dL3 v]; omega)
      rcases ctx.hw_split x with h4 | h6
      · exact absurd (mem_filter.mp hx).2 (hA0_notSL v hv x (mem_filter.mpr ⟨mem_univ x, h4⟩))
      · exact mem_filter.mpr ⟨mem_univ x, h6⟩
    have hm8 : c8 ∈ univ.filter fun x : Fin 7 => v ∈ ctx.S x := hS_eq.symm ▸ (hHeq ▸ mem_insert_self c8 {c6})
    have hm6 : c6 ∈ univ.filter fun x : Fin 7 => v ∈ ctx.S x := hS_eq.symm ▸ (hHeq ▸ mem_insert_of_mem (mem_singleton_self c6))
    exact ⟨hd4_1, hd3_1, by omega, (mem_filter.mp hm8).2, (mem_filter.mp hm6).2⟩
  have hUL_ge2 : 2 ≤ UL.card := by
    obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < (ctx.A c0).card)
    have hch := hA0_117 v hv
    have h1 := ctx.hAdeg v (ctx.hAsub c0 hv)
    have hsub : (univ.filter fun c : Fin 7 => v ∈ ctx.A c) ⊆ UL := fun c hc => by
      have hvAc := (mem_filter.mp hc).2
      have hcL : c ∈ ctx.Light := by
        rcases ctx.hw_split c with h4 | h6
        · exact mem_filter.mpr ⟨mem_univ c, h4⟩
        · have hcH : c ∈ ctx.Heavy := mem_filter.mpr ⟨mem_univ c, h6⟩
          rw [hHeq, mem_insert, mem_singleton] at hcH
          rcases hcH with rfl | rfl
          · exact absurd hch.2.2.2.1 (ctx.hAval c v hvAc).1
          · exact absurd hch.2.2.2.2 (ctx.hAval c v hvAc).1
      have hcU : c ∈ U := by
        by_contra hnU; have : 1 ≤ ctx.saved U v := card_pos.mpr ⟨c, mem_filter.mpr ⟨mem_univ c, hnU, hvAc⟩⟩
        have := (hst v hv).2.2.1; omega
      exact mem_inter.mpr ⟨hcU, hcL⟩
    have := card_le_card hsub; omega
  have hF3 : 3 ≤ ctx.F.card := by
    let F4_8 := ctx.L3.attach.filter fun A => ctx.c3 A = c8 ∧ A.1.card = 4
    have hF4_2 : F4_8.card = 2 := by rw [(ctx.card_B4_B3_eq_ab c8).1]; exact ha8
    have hex2 : ∃ A ∈ F4_8, 2 ≤ (A.1 ∩ ctx.A c0).card := by
      by_contra hall; push Not at hall
      have hsub : ctx.A c0 ⊆ F4_8.biUnion fun A => A.1 ∩ ctx.A c0 := fun v hv => by
        have hd4 := (hA0_117 v hv).1
        obtain ⟨b, hb⟩ := card_pos.mp (by omega : 0 < ctx.d4 v)
        obtain ⟨hbL, hb4, hvb⟩ := mem_filter.mp hb
        let A : ↑ctx.L3 := ⟨b, mem_filter.mpr ⟨hbL, by omega⟩⟩
        have hvSA : v ∈ ctx.S (ctx.c3 A) := by rw [ctx.hS_def]; exact mem_biUnion.mpr ⟨A, mem_filter.mpr ⟨mem_attach _ _, rfl⟩, hvb⟩
        have hcH : ctx.c3 A ∈ ctx.Heavy := by
          rcases ctx.hw_split (ctx.c3 A) with h4 | h6
          · exact absurd hvSA (hA0_notSL v hv (ctx.c3 A) (mem_filter.mpr ⟨mem_univ _, h4⟩))
          · exact mem_filter.mpr ⟨mem_univ _, h6⟩
        have hc8 : ctx.c3 A = c8 := by
          rw [hHeq, mem_insert, mem_singleton] at hcH
          rcases hcH with h1 | h2; exact h1
          · have : 1 ≤ ctx.a c6 := by rw [← (ctx.card_B4_B3_eq_ab c6).1]; exact card_pos.mpr ⟨A, mem_filter.mpr ⟨mem_attach _ _, h2, hb4⟩⟩
            omega
        exact mem_biUnion.mpr ⟨A, mem_filter.mpr ⟨mem_attach _ _, hc8, hb4⟩, mem_inter.mpr ⟨hvb, hv⟩⟩
      have h1 := (card_le_card hsub).trans card_biUnion_le
      have h2 : ∑ A ∈ F4_8, (A.1 ∩ ctx.A c0).card ≤ ∑ _A ∈ F4_8, 1 := sum_le_sum fun A hA => by have := hall A hA; omega
      simp only [sum_const, smul_eq_mul, mul_one, hF4_2] at h2; omega
    obtain ⟨A, hAF, hA2⟩ := hex2
    have hA4L : A.1 ∈ ctx.L.filter fun b => b.card = 4 := mem_filter.mpr ⟨(mem_filter.mp A.2).1, (mem_filter.mp hAF).2.2⟩
    have hAP2 : 2 ≤ (A.1 ∩ ctx.P).card := hA2.trans (card_le_card fun v hv => mem_inter.mpr ⟨(mem_inter.mp hv).1, ctx.hAsub c0 (mem_inter.mp hv).2⟩)
    rcases ctx.hF_blk A.1 hA4L hAP2 with heq | hge
    · have hc := card_le_card (union_subset (ctx.hAsub c0) ctx.hFsub); rw [card_union_of_disjoint hA0_disjF] at hc; omega
    · omega
  have hW3_card2 : (ctx.Light.filter fun c => ctx.w c = 3).card = 2 := by
    have hsumL_18 : ∑ c ∈ ctx.Light, ctx.w c = 18 := by
      have h32 := ctx.sum_w_eq_32_of_H2 hH2
      have huLH : ctx.Light ∪ ctx.Heavy = univ := by
        ext c; simp only [CtxH1.Light, CtxH1.Heavy, mem_union, mem_filter, mem_univ, true_and, iff_true]; exact ctx.hw_split c
      have hdLH : Disjoint ctx.Light ctx.Heavy := disjoint_left.mpr fun c h1 h2 => by
        have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
      rw [← huLH, sum_union hdLH, hHeq, sum_pair hHne] at h32; omega
    have hsp := (sum_filter_add_sum_filter_not (s := ctx.Light) (p := fun c => ctx.w c = 3) (f := ctx.w)).symm
    have hct := card_filter_add_card_filter_not (s := ctx.Light) (p := fun c => ctx.w c = 3)
    have h1 : ∑ c ∈ ctx.Light.filter (fun c => ctx.w c = 3), ctx.w c = 3 * (ctx.Light.filter fun c => ctx.w c = 3).card := by
      rw [sum_congr rfl fun c hc => (mem_filter.mp hc).2]; simp [mul_comm]
    have h2 : ∑ c ∈ ctx.Light.filter (fun c => ¬ ctx.w c = 3), ctx.w c = 4 * (ctx.Light.filter fun c => ¬ ctx.w c = 3).card := by
      have hw4 : ∀ c ∈ ctx.Light.filter (fun c => ¬ ctx.w c = 3), ctx.w c = 4 := fun c hc => by
        have := (mem_filter.mp (mem_filter.mp hc).1).2; have := ctx.hw_ge3 c; have := (mem_filter.mp hc).2; omega
      rw [sum_congr rfl hw4]; simp [mul_comm]
    omega
  let R := ctx.P \ (ctx.A c0 ∪ ctx.F)
  by_cases hP7eq : ctx.P.card = 7
  · -- P = 7: |R| <= 1 => every o ∈ Light \ UL has W o >= 7, Wnf o <= 5 => f0 ∉ A o => w o = 4!
    have hR_le1 : R.card ≤ 1 := by
      dsimp only [R]; rw [card_sdiff_of_subset (union_subset (ctx.hAsub c0) ctx.hFsub), card_union_of_disjoint hA0_disjF]; omega
    have hout_w4 : ∀ o ∈ ctx.Light \ UL, ctx.w o = 4 := fun o ho => by
      obtain ⟨hoL, hoNUL⟩ := mem_sdiff.mp ho
      have hoNU : o ∉ U := fun h => hoNUL (mem_inter.mpr ⟨h, hoL⟩)
      have hne0 : o ≠ c0 := fun h => hoNU (h ▸ hc0U)
      have hwo4 : ctx.w o ≤ 4 := (mem_filter.mp hoL).2
      have hwo3 : 3 ≤ ctx.w o := ctx.hw_ge3 o
      have hWge6 : 6 ≤ ctx.W o := by have := hLight_W o hoL; omega
      have hWne6 : ctx.W o ≠ 6 := fun hW6 => by
        have hle : (ctx.A o).card ≤ R.card := card_le_card (hW6_subR o hoL hW6); dsimp only [CtxH1.W] at hW6; omega
      have hWge7 : 7 ≤ ctx.W o := by omega
      have hAo_disj0 : Disjoint (ctx.A o) (ctx.A c0) := disjoint_left.mpr fun v hvO hv0 => by
        have : 1 ≤ ctx.saved U v := card_pos.mpr ⟨o, mem_filter.mpr ⟨mem_univ o, hoNU, hvO⟩⟩
        have := (hst v hv0).2.2.1; omega
      have hf0_nAo : f0 ∉ ctx.A o := fun hf0A => by
        have hsubR : ctx.A o \ ctx.F ⊆ R := fun v hv => by
          obtain ⟨hvA, hvnF⟩ := mem_sdiff.mp hv
          exact mem_sdiff.mpr ⟨ctx.hAsub o hvA, fun hu => by rcases mem_union.mp hu with h0 | hF; exact disjoint_left.mp hAo_disj0 hvA h0; exact hvnF hF⟩
        have hWnf_le5 : ctx.Wnf o ≤ 5 := by dsimp only [CtxH1.Wnf]; have := card_le_card hsubR; omega
        have := hno_f0_Wnf5 f0 hf0F hf0_nS0 o hoL hne0 hf0A; omega
      have hAo_sub : ctx.A o ⊆ (ctx.P \ ctx.A c0).erase f0 := fun v hv =>
        mem_erase.mpr ⟨fun h => hf0_nAo (h ▸ hv), mem_sdiff.mpr ⟨ctx.hAsub o hv, fun h0 => disjoint_left.mp hAo_disj0 hv h0⟩⟩
      have hf0_inPA : f0 ∈ ctx.P \ ctx.A c0 := mem_sdiff.mpr ⟨ctx.hFsub hf0F, fun h0 => disjoint_left.mp hA0_disjF h0 hf0F⟩
      have hcard_er : ((ctx.P \ ctx.A c0).erase f0).card = 3 := by
        rw [card_erase_of_mem hf0_inPA, card_sdiff_of_subset (ctx.hAsub c0)]; omega
      have hAo_le3 : (ctx.A o).card ≤ 3 := (card_le_card hAo_sub).trans (by omega)
      dsimp only [CtxH1.W] at hWge7; omega
    have hW3_sub_UL : ctx.Light.filter (fun c => ctx.w c = 3) ⊆ UL := fun c hc => by
      obtain ⟨hcL, hw3⟩ := mem_filter.mp hc
      by_contra hNUL; have := hout_w4 c (mem_sdiff.mpr ⟨hcL, hNUL⟩); omega
    have hUL_ge3 : 3 ≤ UL.card := by
      have hsub : insert c0 (ctx.Light.filter fun c => ctx.w c = 3) ⊆ UL :=
        insert_subset (mem_inter.mpr ⟨hc0U, hc0L⟩) hW3_sub_UL
      have hc0n : c0 ∉ ctx.Light.filter fun c => ctx.w c = 3 := fun h => by have := (mem_filter.mp h).2; omega
      have hc := card_le_card hsub; rw [card_insert_of_notMem hc0n, hW3_card2] at hc; exact hc
    have hUL3 : UL.card = 3 := by omega
    have hH1_er0 : ((ctx.A c8).erase ctx.s).card = 0 := by omega
    have hH2_er0 : ((ctx.A c6).erase ctx.s).card = 0 := by omega
    have hs_nd_eq3 : ctx.need ctx.s = 3 := by omega
    have hsumW50 : ∑ c : Fin 7, ctx.W c = 50 := by omega
    have hLight_eq : ∀ c ∈ ctx.Light, ctx.W c = 6 + (if c ∈ UL then 1 else 0) + (if ctx.s ∈ ctx.A c then 1 else 0) := by
      have huLH : ctx.Light ∪ ctx.Heavy = univ := by
        ext c; simp only [CtxH1.Light, CtxH1.Heavy, mem_union, mem_filter, mem_univ, true_and, iff_true]; exact ctx.hw_split c
      have hdLH : Disjoint ctx.Light ctx.Heavy := disjoint_left.mpr fun c h1 h2 => by
        have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
      have hLsum_eq : ∑ c ∈ ctx.Light, ctx.W c = ∑ c ∈ ctx.Light, (6 + (if c ∈ UL then 1 else 0) + (if ctx.s ∈ ctx.A c then 1 else 0)) := by
        have hsp : ∑ c : Fin 7, ctx.W c = ∑ c ∈ ctx.Light, ctx.W c + ∑ c ∈ ctx.Heavy, ctx.W c := by
          conv_lhs => rw [← huLH]; rw [sum_union hdLH]
        have hLlb : ∑ c ∈ ctx.Light, (6 + (if c ∈ UL then 1 else 0) + (if ctx.s ∈ ctx.A c then 1 else 0)) ≤ ∑ c ∈ ctx.Light, ctx.W c :=
          sum_le_sum hLight_W
        have hLval : ∑ c ∈ ctx.Light, (6 + (if c ∈ UL then 1 else 0) + (if ctx.s ∈ ctx.A c then 1 else 0)) =
            30 + UL.card + ∑ c ∈ ctx.Light, (if ctx.s ∈ ctx.A c then 1 else 0) := by
          rw [sum_add_distrib, sum_add_distrib, sum_const, hL5]
          have h1 : ∑ c ∈ ctx.Light, (if c ∈ UL then (1 : ℕ) else 0) = UL.card := by
            rw [sum_boole, Nat.cast_id]; congr 1; ext c; simp [UL]
          rw [h1]; rfl
        have hH1_eq : ∀ x : Fin 7, ctx.w x + ((ctx.A x).erase ctx.s).card + (if ctx.s ∈ ctx.A x then 1 else 0) = ctx.W x := fun x => by
          dsimp only [CtxH1.W]; by_cases hsA : ctx.s ∈ ctx.A x
          · rw [if_pos hsA, card_erase_of_mem hsA]; have := card_pos.mpr ⟨ctx.s, hsA⟩; omega
          · rw [if_neg hsA, erase_eq_of_notMem hsA]; omega
        have hHsum : ∑ c ∈ ctx.Heavy, ctx.W c = 14 + ∑ c ∈ ctx.Heavy, (if ctx.s ∈ ctx.A c then 1 else 0) := by
          rw [hHeq, sum_pair hHne, sum_pair hHne]
          have := hH1_eq c8; have := hH1_eq c6; omega
        have hs_tot : ∑ c ∈ ctx.Light, (if ctx.s ∈ ctx.A c then 1 else 0) + ∑ c ∈ ctx.Heavy, (if ctx.s ∈ ctx.A c then 1 else 0) = ctx.need ctx.s := by
          rw [← sum_union hdLH, huLH, sum_boole, Nat.cast_id]; exact ctx.hAdeg ctx.s (ctx.hFsub ctx.hsF)
        omega
      intro c hcL; by_contra hne
      have hgt : 6 + (if c ∈ UL then 1 else 0) + (if ctx.s ∈ ctx.A c then 1 else 0) < ctx.W c := by have := hLight_W c hcL; omega
      have := Finset.sum_lt_sum hLight_W ⟨c, hcL, hgt⟩; omega
    have hout_s : ∀ o ∈ ctx.Light \ UL, ctx.s ∈ ctx.A o := fun o ho => by
      obtain ⟨hoL, hoNUL⟩ := mem_sdiff.mp ho
      have hWne6 : ctx.W o ≠ 6 := fun hW6 => by
        have hle : (ctx.A o).card ≤ R.card := card_le_card (hW6_subR o hoL hW6); have := (mem_filter.mp hoL).2; dsimp only [CtxH1.W] at hW6; omega
      have hWeq := hLight_eq o hoL; rw [if_neg hoNUL] at hWeq
      by_contra hns; rw [if_neg hns] at hWeq; omega
    have hLout2 : (ctx.Light \ UL).card = 2 := by rw [card_sdiff_of_subset inter_subset_right, hL5, hUL3]
    have hW3_s_le1 : ((ctx.Light.filter fun c => ctx.w c = 3).filter fun c => ctx.s ∈ ctx.A c).card ≤ 1 := by
      have hsub : (ctx.Light \ UL) ∪ ((ctx.Light.filter fun c => ctx.w c = 3).filter fun c => ctx.s ∈ ctx.A c) ⊆
          univ.filter fun c : Fin 7 => ctx.s ∈ ctx.A c := by
        intro c hc; rcases mem_union.mp hc with h1 | h2
        · exact mem_filter.mpr ⟨mem_univ c, hout_s c h1⟩
        · exact mem_filter.mpr ⟨mem_univ c, (mem_filter.mp h2).2⟩
      have hdisj : Disjoint (ctx.Light \ UL) ((ctx.Light.filter fun c => ctx.w c = 3).filter fun c => ctx.s ∈ ctx.A c) :=
        disjoint_left.mpr fun c h1 h2 => (mem_sdiff.mp h1).2 (hW3_sub_UL (mem_filter.mp h2).1)
      have hle := card_le_card hsub
      rw [card_union_of_disjoint hdisj, ctx.hAdeg ctx.s (ctx.hFsub ctx.hsF)] at hle; omega
    obtain ⟨c3, hc3⟩ := card_pos.mp (by
      have hct := card_filter_add_card_filter_not (s := ctx.Light.filter fun c => ctx.w c = 3) (p := fun c => ctx.s ∈ ctx.A c)
      omega : 0 < ((ctx.Light.filter fun c => ctx.w c = 3).filter fun c => ctx.s ∉ ctx.A c).card)
    obtain ⟨hc3_3, hsnA3⟩ := mem_filter.mp hc3
    have hc3L : c3 ∈ ctx.Light := (mem_filter.mp hc3_3).1
    have hwc3_3 : ctx.w c3 = 3 := (mem_filter.mp hc3_3).2
    have hc3UL : c3 ∈ UL := hW3_sub_UL hc3_3
    have hWc3_7 : ctx.W c3 = 7 := by have := hLight_eq c3 hc3L; rw [if_pos hc3UL, if_neg hsnA3] at this; exact this
    exact no_w3_W7_H2 ctx hP4 hHne hHeq hno (mem_inter.mp hc3UL).1 hc3L hWc3_7 hwc3_3
  · exact absurd hP7_eq hP7eq
set_option maxHeartbeats 1200000 in
private lemma no_w4_W7_H2_76 (ctx : CtxH1) {U : Finset (Fin 7)} (hP4 : 4 ≤ ctx.P.card)
    {c7 c6 : Fin 7} (hHne : c7 ≠ c6) (hHeq : ctx.Heavy = {c7, c6})
    (hno : ∀ c ∈ U, ¬ ctx.CanLast U c) {c0 : Fin 7} (hc0U : c0 ∈ U) (hc0L : c0 ∈ ctx.Light)
    (hW0_7 : ctx.W c0 = 7) (hwc0_4 : ctx.w c0 = 4)
    (hw7 : ctx.w c7 = 7) (hw6 : ctx.w c6 = 6) (hP7 : ctx.P.card = 7) : False := by
  have hH2 : ctx.Heavy.card = 2 := by rw [hHeq, card_pair hHne]
  have hL5 : ctx.Light.card = 5 := by have := ctx.light_add_heavy; omega
  have ha7 : ctx.a c7 = 1 := by have := ctx.hw_ab c7; omega
  have hb7 : ctx.b c7 = 1 := by have := ctx.hw_ab c7; omega
  have ha6 : ctx.a c6 = 0 := by have := ctx.hw_ab c6; omega
  have hb6 : ctx.b c6 = 2 := by have := ctx.hw_ab c6; omega
  obtain ⟨hP5, hA0_notSL, hA0_dL, hLight_W, hmaster, hA0_nd_le, hs_nd3, _, hW6_subR, hno_f0_Wnf5⟩ :=
    master_W7_H2 ctx hP4 hHne hHeq hno hc0U hc0L hW0_7
  let UL := U ∩ ctx.Light
  change ∀ c ∈ ctx.Light, 6 + (if c ∈ UL then 1 else 0) + (if ctx.s ∈ ctx.A c then 1 else 0) ≤ ctx.W c at hLight_W
  change 30 + UL.card + _ + _ + _ + _ ≤ _ at hmaster
  change ∀ v ∈ ctx.A c0, ctx.need v ≤ UL.card + _ + _ at hA0_nd_le
  have hsum50 := ctx.sumW_P7 (by omega)
  have hA0_3 : (ctx.A c0).card = 3 := by dsimp only [CtxH1.W] at hW0_7; omega
  have hst := ctx.stuck_W7_char hc0U hW0_7 (hno c0 hc0U)
  have hA0_disjF : Disjoint (ctx.A c0) ctx.F := disjoint_left.mpr fun v hv hF => (hst v hv).2.1 hF
  have hF2 : 2 ≤ ctx.F.card := ctx.hF_ge2 hP4
  obtain ⟨f0, hf0F, hf0_nS0⟩ := ctx.exists_F_notMem_S_of_w4 hP4 hwc0_4 (card_pos.mp (by omega)) hA0_disjF
  have h2W0 := ctx.two_W0_add_P_le9
  have hW0_le1 : (ctx.P.filter fun v => ctx.d4 v = 0).card ≤ 1 := by omega
  obtain ⟨A7, hA7_eq⟩ := card_eq_one.mp (by rw [(ctx.card_B4_B3_eq_ab c7).1]; exact ha7)
  have hA7_mem : A7 ∈ ctx.L3.attach.filter fun A => ctx.c3 A = c7 ∧ A.1.card = 4 := hA7_eq ▸ mem_singleton_self A7
  have hA7_L4 : A7.1 ∈ ctx.L.filter fun b => b.card = 4 := mem_filter.mpr ⟨(mem_filter.mp A7.2).1, (mem_filter.mp hA7_mem).2.2⟩
  have hA0_P1_sub : (ctx.A c0).filter (fun v => ctx.d4 v = 1) ⊆ A7.1 ∩ ctx.P := fun v hv => by
    obtain ⟨hvA, hd4⟩ := mem_filter.mp hv
    obtain ⟨b, hb⟩ := card_pos.mp (by omega : 0 < ctx.d4 v)
    obtain ⟨hbL, hb4, hvb⟩ := mem_filter.mp hb
    let A : ↑ctx.L3 := ⟨b, mem_filter.mpr ⟨hbL, by omega⟩⟩
    have hvSA : v ∈ ctx.S (ctx.c3 A) := by rw [ctx.hS_def]; exact mem_biUnion.mpr ⟨A, mem_filter.mpr ⟨mem_attach _ _, rfl⟩, hvb⟩
    have hcH : ctx.c3 A ∈ ctx.Heavy := by
      rcases ctx.hw_split (ctx.c3 A) with h4 | h6
      · exact absurd hvSA (hA0_notSL v hvA (ctx.c3 A) (mem_filter.mpr ⟨mem_univ _, h4⟩))
      · exact mem_filter.mpr ⟨mem_univ _, h6⟩
    have hc7 : ctx.c3 A = c7 := by
      rw [hHeq, mem_insert, mem_singleton] at hcH
      rcases hcH with h1 | h2; exact h1
      · have : 1 ≤ ctx.a c6 := by rw [← (ctx.card_B4_B3_eq_ab c6).1]; exact card_pos.mpr ⟨A, mem_filter.mpr ⟨mem_attach _ _, h2, hb4⟩⟩
        omega
    have hAeq : A = A7 := mem_singleton.mp (hA7_eq ▸ mem_filter.mpr ⟨mem_attach _ _, hc7, hb4⟩)
    exact mem_inter.mpr ⟨hAeq ▸ hvb, ctx.hAsub c0 hvA⟩
  have hA0_P1_ge2 : 2 ≤ ((ctx.A c0).filter fun v => ctx.d4 v = 1).card := by
    have hct := card_filter_add_card_filter_not (s := ctx.A c0) (p := fun v => ctx.d4 v = 0)
    have hEq : (ctx.A c0).filter (fun v => ¬ ctx.d4 v = 0) = (ctx.A c0).filter (fun v => ctx.d4 v = 1) := by
      ext v; simp only [mem_filter]; refine and_congr_right fun hv => ?_
      have := ctx.P_q_le3 (ctx.hAsub c0 hv); omega
    have h0le1 : ((ctx.A c0).filter fun v => ctx.d4 v = 0).card ≤ 1 :=
      (card_le_card fun v hv => mem_filter.mpr ⟨ctx.hAsub c0 (mem_filter.mp hv).1, (mem_filter.mp hv).2⟩).trans hW0_le1
    rw [hEq] at hct; omega
  have hF3 : 3 ≤ ctx.F.card := by
    have hA7_2 : 2 ≤ (A7.1 ∩ ctx.P).card := hA0_P1_ge2.trans (card_le_card hA0_P1_sub)
    rcases ctx.hF_blk A7.1 hA7_L4 hA7_2 with heq | hge
    · have hc := card_le_card (union_subset (ctx.hAsub c0) ctx.hFsub); rw [card_union_of_disjoint hA0_disjF] at hc; omega
    · omega
  let R := ctx.P \ (ctx.A c0 ∪ ctx.F)
  have hR_le1 : R.card ≤ 1 := by
    dsimp only [R]; rw [card_sdiff_of_subset (union_subset (ctx.hAsub c0) ctx.hFsub), card_union_of_disjoint hA0_disjF]; omega
  have hout_char : ∀ o ∈ ctx.Light \ UL, ctx.w o = 4 ∧ ctx.W o = 7 ∧ ctx.A o = (ctx.P \ ctx.A c0).erase f0 := fun o ho => by
    obtain ⟨hoL, hoNUL⟩ := mem_sdiff.mp ho
    have hoNU : o ∉ U := fun h => hoNUL (mem_inter.mpr ⟨h, hoL⟩)
    have hne0 : o ≠ c0 := fun h => hoNU (h ▸ hc0U)
    have hwo4 : ctx.w o ≤ 4 := (mem_filter.mp hoL).2
    have hwo3 : 3 ≤ ctx.w o := ctx.hw_ge3 o
    have hWge6 : 6 ≤ ctx.W o := by have := hLight_W o hoL; omega
    have hWne6 : ctx.W o ≠ 6 := fun hW6 => by
      have hle : (ctx.A o).card ≤ R.card := card_le_card (hW6_subR o hoL hW6); dsimp only [CtxH1.W] at hW6; omega
    have hWge7 : 7 ≤ ctx.W o := by omega
    have hAo_disj0 : Disjoint (ctx.A o) (ctx.A c0) := disjoint_left.mpr fun v hvO hv0 => by
      have : 1 ≤ ctx.saved U v := card_pos.mpr ⟨o, mem_filter.mpr ⟨mem_univ o, hoNU, hvO⟩⟩
      have := (hst v hv0).2.2.1; omega
    have hf0_nAo : f0 ∉ ctx.A o := fun hf0A => by
      have hsubR : ctx.A o \ ctx.F ⊆ R := fun v hv => by
        obtain ⟨hvA, hvnF⟩ := mem_sdiff.mp hv
        exact mem_sdiff.mpr ⟨ctx.hAsub o hvA, fun hu => by rcases mem_union.mp hu with h0 | hF; exact disjoint_left.mp hAo_disj0 hvA h0; exact hvnF hF⟩
      have hWnf_le5 : ctx.Wnf o ≤ 5 := by dsimp only [CtxH1.Wnf]; have := card_le_card hsubR; omega
      have := hno_f0_Wnf5 f0 hf0F hf0_nS0 o hoL hne0 hf0A; omega
    have hAo_sub : ctx.A o ⊆ (ctx.P \ ctx.A c0).erase f0 := fun v hv =>
      mem_erase.mpr ⟨fun h => hf0_nAo (h ▸ hv), mem_sdiff.mpr ⟨ctx.hAsub o hv, fun h0 => disjoint_left.mp hAo_disj0 hv h0⟩⟩
    have hf0_inPA : f0 ∈ ctx.P \ ctx.A c0 := mem_sdiff.mpr ⟨ctx.hFsub hf0F, fun h0 => disjoint_left.mp hA0_disjF h0 hf0F⟩
    have hcard_er : ((ctx.P \ ctx.A c0).erase f0).card = 3 := by
      rw [card_erase_of_mem hf0_inPA, card_sdiff_of_subset (ctx.hAsub c0)]; omega
    have hAo_le3 : (ctx.A o).card ≤ 3 := (card_le_card hAo_sub).trans (by omega)
    dsimp only [CtxH1.W] at hWge7
    have hAo_eq : ctx.A o = (ctx.P \ ctx.A c0).erase f0 := eq_of_subset_of_card_le hAo_sub (by omega)
    exact ⟨by omega, by dsimp only [CtxH1.W]; omega, hAo_eq⟩
  have hW3_card1 : (ctx.Light.filter fun c => ctx.w c = 3).card = 1 := by
    have hsumL_19 : ∑ c ∈ ctx.Light, ctx.w c = 19 := by
      have h32 := ctx.sum_w_eq_32_of_H2 hH2
      have huLH : ctx.Light ∪ ctx.Heavy = univ := by
        ext c; simp only [CtxH1.Light, CtxH1.Heavy, mem_union, mem_filter, mem_univ, true_and, iff_true]; exact ctx.hw_split c
      have hdLH : Disjoint ctx.Light ctx.Heavy := disjoint_left.mpr fun c h1 h2 => by
        have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
      rw [← huLH, sum_union hdLH, hHeq, sum_pair hHne] at h32; omega
    have hsp := (sum_filter_add_sum_filter_not (s := ctx.Light) (p := fun c => ctx.w c = 3) (f := ctx.w)).symm
    have hct := card_filter_add_card_filter_not (s := ctx.Light) (p := fun c => ctx.w c = 3)
    have h1 : ∑ c ∈ ctx.Light.filter (fun c => ctx.w c = 3), ctx.w c = 3 * (ctx.Light.filter fun c => ctx.w c = 3).card := by
      rw [sum_congr rfl fun c hc => (mem_filter.mp hc).2]; simp [mul_comm]
    have h2 : ∑ c ∈ ctx.Light.filter (fun c => ¬ ctx.w c = 3), ctx.w c = 4 * (ctx.Light.filter fun c => ¬ ctx.w c = 3).card := by
      have hw4 : ∀ c ∈ ctx.Light.filter (fun c => ¬ ctx.w c = 3), ctx.w c = 4 := fun c hc => by
        have := (mem_filter.mp (mem_filter.mp hc).1).2; have := ctx.hw_ge3 c; have := (mem_filter.mp hc).2; omega
      rw [sum_congr rfl hw4]; simp [mul_comm]
    omega
  obtain ⟨c3, hc3f⟩ := card_pos.mp (by omega : 0 < (ctx.Light.filter fun c => ctx.w c = 3).card)
  have hc3L : c3 ∈ ctx.Light := (mem_filter.mp hc3f).1
  have hwc3_3 : ctx.w c3 = 3 := (mem_filter.mp hc3f).2
  have hc3UL : c3 ∈ UL := by by_contra hNUL; have := (hout_char c3 (mem_sdiff.mpr ⟨hc3L, hNUL⟩)).1; omega
  have hc3U : c3 ∈ U := (mem_inter.mp hc3UL).1
  have hWc3_ge8 : 8 ≤ ctx.W c3 := by
    have h7 := ctx.all_W_ge7 hno c3 hc3U
    by_contra hlt8; exact no_w3_W7_H2 ctx hP4 hHne hHeq hno hc3U hc3L (by omega) hwc3_3
  have hUL_le4 : UL.card ≤ 4 := by omega
  have hUL_ge3 : 3 ≤ UL.card := by
    by_cases h0 : ∃ v ∈ ctx.A c0, ctx.d4 v = 0
    · obtain ⟨v, hv, hd4⟩ := h0
      have h12 := ctx.deg12 v; have hdL := hA0_dL v hv
      have hvnF : v ∉ ctx.F := fun hF => disjoint_left.mp hA0_disjF hv hF
      have hnd := ctx.hneed_def v; rw [if_pos (ctx.hAsub c0 hv), if_neg hvnF] at hnd
      change ctx.need v = ctx.d2 v - 5 at hnd
      by_cases hd3_2 : ctx.d3 v = 2
      · -- (0, 2, 8): v ∈ S c7 ∩ S c6 => v ∉ A c7, A c6 => 3 = need v <= UL.card!
        have hS_eq : (univ.filter fun x : Fin 7 => v ∈ ctx.S x) = ctx.Heavy := by
          refine eq_of_subset_of_card_le (fun x hx => ?_) (by rw [ctx.card_S_mem_eq_dL3 v]; omega)
          rcases ctx.hw_split x with h4 | h6
          · exact absurd (mem_filter.mp hx).2 (hA0_notSL v hv x (mem_filter.mpr ⟨mem_univ x, h4⟩))
          · exact mem_filter.mpr ⟨mem_univ x, h6⟩
        have hvS7 : v ∈ ctx.S c7 := (mem_filter.mp (show c7 ∈ univ.filter fun x : Fin 7 => v ∈ ctx.S x from hS_eq.symm ▸ (hHeq ▸ mem_insert_self c7 {c6}))).2
        have hvS6 : v ∈ ctx.S c6 := (mem_filter.mp (show c6 ∈ univ.filter fun x : Fin 7 => v ∈ ctx.S x from hS_eq.symm ▸ (hHeq ▸ mem_insert_of_mem (mem_singleton_self c6)))).2
        have hsub : (univ.filter fun c : Fin 7 => v ∈ ctx.A c) ⊆ UL := fun c hc => by
          have hvAc := (mem_filter.mp hc).2
          have hcL : c ∈ ctx.Light := by
            rcases ctx.hw_split c with h4 | h6
            · exact mem_filter.mpr ⟨mem_univ c, h4⟩
            · have hcH : c ∈ ctx.Heavy := mem_filter.mpr ⟨mem_univ c, h6⟩
              rw [hHeq, mem_insert, mem_singleton] at hcH
              rcases hcH with rfl | rfl; exact absurd hvS7 (ctx.hAval c v hvAc).1; exact absurd hvS6 (ctx.hAval c v hvAc).1
          have hcU : c ∈ U := by
            by_contra hnU; have : 1 ≤ ctx.saved U v := card_pos.mpr ⟨c, mem_filter.mpr ⟨mem_univ c, hnU, hvAc⟩⟩
            have := (hst v hv).2.2.1; omega
          exact mem_inter.mpr ⟨hcU, hcL⟩
        have := card_le_card hsub; rw [ctx.hAdeg v (ctx.hAsub c0 hv)] at this; omega
      · -- (0, 1, 10): need v = 5, d2 s >= 10 => need s >= 4 => 30 + 5 + 13 + 4 = 52 > 50!
        have hmax := ctx.hsmax v (ctx.hAsub c0 hv); change ctx.d2 v ≤ ctx.d2 ctx.s at hmax
        have hns := ctx.hneed_def ctx.s; rw [if_pos (ctx.hFsub ctx.hsF), if_pos ctx.hsF] at hns
        change ctx.need ctx.s = ctx.d2 ctx.s - 6 at hns
        have := hA0_nd_le v hv; omega
    · push Not at h0
      let B117 := (ctx.A c0).filter fun v => ctx.d3 v = 1
      have hB117_le2 : B117.card ≤ 2 := by
        have h1 := ctx.card_117_sub_H2_le hHne (T := B117) fun v hv => by
          obtain ⟨hvA, hd3⟩ := mem_filter.mp hv
          have hd4 : ctx.d4 v = 1 := by have := ctx.P_q_le3 (ctx.hAsub c0 hvA); have := h0 v hvA; omega
          refine ⟨hd4, hd3, fun c hvSc => ?_⟩
          rcases ctx.hw_split c with h4 | h6
          · exact absurd hvSc (hA0_notSL v hvA c (mem_filter.mpr ⟨mem_univ c, h4⟩))
          · have hcH : c ∈ ctx.Heavy := mem_filter.mpr ⟨mem_univ c, h6⟩
            rw [hHeq, mem_insert, mem_singleton] at hcH; exact hcH
        rw [ha7, hb6, ha6, hb7] at h1; omega
      obtain ⟨v, hv⟩ := card_pos.mp (by
        have hct := card_filter_add_card_filter_not (s := ctx.A c0) (p := fun v => ctx.d3 v = 1)
        change B117.card + _ = _ at hct; omega : 0 < ((ctx.A c0).filter fun v => ¬ ctx.d3 v = 1).card)
      obtain ⟨hvA, hd3ne1⟩ := mem_filter.mp hv
      have hd4 : ctx.d4 v = 1 := by have := ctx.P_q_le3 (ctx.hAsub c0 hvA); have := h0 v hvA; omega
      have hq := ctx.P_q_le3 (ctx.hAsub c0 hvA); have h12 := ctx.deg12 v
      have hvnF : v ∉ ctx.F := fun hF => disjoint_left.mp hA0_disjF hvA hF
      have hnd4 : ctx.need v = 4 := by
        have hnd := ctx.hneed_def v; rw [if_pos (ctx.hAsub c0 hvA), if_neg hvnF] at hnd
        change ctx.need v = ctx.d2 v - 5 at hnd; omega
      have hvS7 : v ∈ ctx.S c7 := by
        have hvA7 : v ∈ A7.1 := (mem_inter.mp (hA0_P1_sub (mem_filter.mpr ⟨hvA, hd4⟩))).1
        rw [ctx.hS_def]; exact mem_biUnion.mpr ⟨A7, mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp hA7_mem).2.1⟩, hvA7⟩
      have hsub : (univ.filter fun c : Fin 7 => v ∈ ctx.A c) ⊆ insert c6 UL := fun c hc => by
        have hvAc := (mem_filter.mp hc).2
        rcases ctx.hw_split c with h4 | h6
        · have hcL : c ∈ ctx.Light := mem_filter.mpr ⟨mem_univ c, h4⟩
          have hcU : c ∈ U := by
            by_contra hnU; have : 1 ≤ ctx.saved U v := card_pos.mpr ⟨c, mem_filter.mpr ⟨mem_univ c, hnU, hvAc⟩⟩
            have := (hst v hvA).2.2.1; omega
          exact mem_insert_of_mem (mem_inter.mpr ⟨hcU, hcL⟩)
        · have hcH : c ∈ ctx.Heavy := mem_filter.mpr ⟨mem_univ c, h6⟩
          rw [hHeq, mem_insert, mem_singleton] at hcH
          rcases hcH with rfl | rfl
          · exact absurd hvS7 (ctx.hAval c v hvAc).1
          · exact mem_insert_self c UL
      have hle := card_le_card hsub; rw [ctx.hAdeg v (ctx.hAsub c0 hvA)] at hle
      have := card_insert_le c6 UL; omega
  have hLout_card : (ctx.Light \ UL).card = 5 - UL.card := by rw [card_sdiff_of_subset inter_subset_right, hL5]
  have hsaved_out : ∀ v ∈ (ctx.P \ ctx.A c0).erase f0, (ctx.Light \ UL).card ≤ ctx.saved U v := fun v hv => by
    refine card_le_card fun o ho => ?_
    obtain ⟨hoL, hoNUL⟩ := mem_sdiff.mp ho
    have hoNU : o ∉ U := fun h => hoNUL (mem_inter.mpr ⟨h, hoL⟩)
    exact mem_filter.mpr ⟨mem_univ o, hoNU, (hout_char o ho).2.2.symm ▸ hv⟩
  have hs_ne_f0 : ctx.s ≠ f0 := fun hsf => by
    have hLsum_35 : 35 + ∑ c ∈ ctx.Light, (if ctx.s ∈ ctx.A c then 1 else 0) ≤ ∑ c ∈ ctx.Light, ctx.W c := by
      have hge7 : ∀ c ∈ ctx.Light, 7 + (if ctx.s ∈ ctx.A c then 1 else 0) ≤ ctx.W c := fun c hcL => by
        by_cases hcUL : c ∈ UL
        · have := hLight_W c hcL; rw [if_pos hcUL] at this; omega
        · have h7 := (hout_char c (mem_sdiff.mpr ⟨hcL, hcUL⟩)).2.1
          have hns : ctx.s ∉ ctx.A c := by
            rw [(hout_char c (mem_sdiff.mpr ⟨hcL, hcUL⟩)).2.2, hsf]; exact notMem_erase f0 _
          rw [if_neg hns]; omega
      calc 35 + ∑ c ∈ ctx.Light, (if ctx.s ∈ ctx.A c then 1 else 0)
          = ∑ c ∈ ctx.Light, (7 + (if ctx.s ∈ ctx.A c then 1 else 0)) := by rw [sum_add_distrib, sum_const, hL5]; rfl
        _ ≤ ∑ c ∈ ctx.Light, ctx.W c := sum_le_sum hge7
    have huLH : ctx.Light ∪ ctx.Heavy = univ := by
      ext c; simp only [CtxH1.Light, CtxH1.Heavy, mem_union, mem_filter, mem_univ, true_and, iff_true]; exact ctx.hw_split c
    have hdLH : Disjoint ctx.Light ctx.Heavy := disjoint_left.mpr fun c h1 h2 => by
      have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    have hsp : ∑ c : Fin 7, ctx.W c = ∑ c ∈ ctx.Light, ctx.W c + ∑ c ∈ ctx.Heavy, ctx.W c := by
      conv_lhs => rw [← huLH]; rw [sum_union hdLH]
    have hH1_eq : ∀ x : Fin 7, ctx.w x + (if ctx.s ∈ ctx.A x then 1 else 0) ≤ ctx.W x := fun x => by
      dsimp only [CtxH1.W]; split_ifs with h; have := card_pos.mpr ⟨ctx.s, h⟩; omega; omega
    have hHsum : 13 + ∑ c ∈ ctx.Heavy, (if ctx.s ∈ ctx.A c then 1 else 0) ≤ ∑ c ∈ ctx.Heavy, ctx.W c := by
      rw [hHeq, sum_pair hHne, sum_pair hHne]; have := hH1_eq c7; have := hH1_eq c6; omega
    have hs_tot : ∑ c ∈ ctx.Light, (if ctx.s ∈ ctx.A c then 1 else 0) + ∑ c ∈ ctx.Heavy, (if ctx.s ∈ ctx.A c then 1 else 0) = ctx.need ctx.s := by
      rw [← sum_union hdLH, huLH, sum_boole, Nat.cast_id]; exact ctx.hAdeg ctx.s (ctx.hFsub ctx.hsF)
    omega
  have hc3_slack : ctx.W c3 + UL.card + ctx.need ctx.s ≤ 14 + (if ctx.s ∈ ctx.A c3 then 1 else 0) := by
    have huLH : ctx.Light ∪ ctx.Heavy = univ := by
      ext c; simp only [CtxH1.Light, CtxH1.Heavy, mem_union, mem_filter, mem_univ, true_and, iff_true]; exact ctx.hw_split c
    have hdLH : Disjoint ctx.Light ctx.Heavy := disjoint_left.mpr fun c h1 h2 => by
      have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    have hsp : ∑ c : Fin 7, ctx.W c = ∑ c ∈ ctx.Light, ctx.W c + ∑ c ∈ ctx.Heavy, ctx.W c := by
      conv_lhs => rw [← huLH]; rw [sum_union hdLH]
    have hLsum : 30 + UL.card + ∑ c ∈ ctx.Light, (if ctx.s ∈ ctx.A c then 1 else 0) +
        (ctx.W c3 - (7 + (if ctx.s ∈ ctx.A c3 then 1 else 0))) ≤ ∑ c ∈ ctx.Light, ctx.W c := by
      have hbase : ∑ c ∈ ctx.Light, (6 + (if c ∈ UL then 1 else 0) + (if ctx.s ∈ ctx.A c then 1 else 0)) =
          30 + UL.card + ∑ c ∈ ctx.Light, (if ctx.s ∈ ctx.A c then 1 else 0) := by
        rw [sum_add_distrib, sum_add_distrib, sum_const, hL5]
        have h1 : ∑ c ∈ ctx.Light, (if c ∈ UL then (1 : ℕ) else 0) = UL.card := by
          rw [sum_boole, Nat.cast_id]; congr 1; ext c; simp [UL]
        rw [h1]; rfl
      have hsp1 := (add_sum_erase ctx.Light (fun c => 6 + (if c ∈ UL then 1 else 0) + (if ctx.s ∈ ctx.A c then 1 else 0)) hc3L).symm
      have hsp2 := (add_sum_erase ctx.Light ctx.W hc3L).symm
      have her : ∑ c ∈ ctx.Light.erase c3, (6 + (if c ∈ UL then 1 else 0) + (if ctx.s ∈ ctx.A c then 1 else 0)) ≤
          ∑ c ∈ ctx.Light.erase c3, ctx.W c := sum_le_sum fun c hc => hLight_W c (mem_of_mem_erase hc)
      have hW3lb := hLight_W c3 hc3L; rw [if_pos hc3UL] at hW3lb
      rw [if_pos hc3UL] at hsp1; omega
    have hH1_eq : ∀ x : Fin 7, ctx.w x + (if ctx.s ∈ ctx.A x then 1 else 0) ≤ ctx.W x := fun x => by
      dsimp only [CtxH1.W]; split_ifs with h; have := card_pos.mpr ⟨ctx.s, h⟩; omega; omega
    have hHsum : 13 + ∑ c ∈ ctx.Heavy, (if ctx.s ∈ ctx.A c then 1 else 0) ≤ ∑ c ∈ ctx.Heavy, ctx.W c := by
      rw [hHeq, sum_pair hHne, sum_pair hHne]; have := hH1_eq c7; have := hH1_eq c6; omega
    have hs_tot : ∑ c ∈ ctx.Light, (if ctx.s ∈ ctx.A c then 1 else 0) + ∑ c ∈ ctx.Heavy, (if ctx.s ∈ ctx.A c then 1 else 0) = ctx.need ctx.s := by
      rw [← sum_union hdLH, huLH, sum_boole, Nat.cast_id]; exact ctx.hAdeg ctx.s (ctx.hFsub ctx.hsF)
    omega
  refine hno c3 hc3U (Or.inl fun b => ?_)
  have hsc_ge3 : ∀ v ∈ ctx.A c3, 3 ≤ ctx.score U c3 v := fun v hv => by
    have := ctx.master_score hc3U hv; omega
  have hsc_ge4 : ∀ v ∈ ctx.A c3 \ ctx.A c0, 4 ≤ ctx.score U c3 v := fun v hv => by
    obtain ⟨hv3, hvn0⟩ := mem_sdiff.mp hv
    have hm := ctx.master_score hc3U hv3
    by_cases hvF : v ∈ ctx.F
    · rw [if_pos hvF] at hm; omega
    · have hvne : v ≠ f0 := fun h => hvF (h ▸ hf0F)
      have hsav := hsaved_out v (mem_erase.mpr ⟨hvne, mem_sdiff.mpr ⟨ctx.hAsub c3 hv3, hvn0⟩⟩)
      omega
  have hAc3_sdiff_ge : (ctx.A c3).card - 3 ≤ (ctx.A c3 \ ctx.A c0).card := by
    have hsd := card_sdiff_add_card_inter (ctx.A c3) (ctx.A c0)
    have hi : (ctx.A c3 ∩ ctx.A c0).card ≤ 3 := (card_le_card inter_subset_right).trans (by omega)
    omega
  have hWc3_le9 : ctx.W c3 ≤ 9 := by split_ifs at hc3_slack <;> omega
  by_cases hb2 : b ≤ 2
  · have h0 : ((ctx.A c3).filter fun v => ctx.score U c3 v ≤ b).card = 0 := by
      rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro v hv
      have := hsc_ge3 v (mem_filter.mp hv).1; have := (mem_filter.mp hv).2; omega
    omega
  by_cases hWc3_8 : ctx.W c3 = 8
  · -- W c3 = 8 (|A c3| = 5): need |{score <= 3}| <= 3 and |{score <= 4}| <= 4!
    have hAc3_5 : (ctx.A c3).card = 5 := by dsimp only [CtxH1.W] at hWc3_8; omega
    by_cases hb3 : b = 3
    · have hsub : (ctx.A c3).filter (fun v => ctx.score U c3 v ≤ b) ⊆ ctx.A c3 ∩ ctx.A c0 := fun v hv => by
        obtain ⟨hv3, hsc⟩ := mem_filter.mp hv
        refine mem_inter.mpr ⟨hv3, ?_⟩
        by_contra hvn0; have := hsc_ge4 v (mem_sdiff.mpr ⟨hv3, hvn0⟩); omega
      exact (card_le_card hsub).trans ((card_le_card inter_subset_right).trans (by omega))
    · by_cases hb4 : b = 4
      · -- Need ∃ v ∈ A c3 with score >= 5!
        have hex5 : ∃ v ∈ ctx.A c3, 5 ≤ ctx.score U c3 v := by
          by_cases hexF : ∃ v ∈ ctx.A c3 \ ctx.A c0, v ∈ ctx.F ∧ v ≠ f0
          · obtain ⟨v, hv, hvF, hvne⟩ := hexF
            obtain ⟨hv3, hvn0⟩ := mem_sdiff.mp hv
            have hm := ctx.master_score hc3U hv3; rw [if_pos hvF] at hm
            have hsav := hsaved_out v (mem_erase.mpr ⟨hvne, mem_sdiff.mpr ⟨ctx.hAsub c3 hv3, hvn0⟩⟩)
            exact ⟨v, hv3, by omega⟩
          · push Not at hexF
            have hsnA3 : ctx.s ∉ ctx.A c3 := fun hs3 =>
              hs_ne_f0 (hexF ctx.s (mem_sdiff.mpr ⟨hs3, fun h0 => disjoint_left.mp hA0_disjF h0 ctx.hsF⟩) ctx.hsF)
            have hUL3 : UL.card = 3 := by rw [if_neg hsnA3] at hc3_slack; omega
            have hsub_R : (ctx.A c3 \ ctx.A c0).erase f0 ⊆ R := fun v hv => by
              obtain ⟨hvne, hv'⟩ := mem_erase.mp hv; obtain ⟨hv3, hvn0⟩ := mem_sdiff.mp hv'
              have hvnF : v ∉ ctx.F := fun hF => hvne (hexF v hv' hF)
              exact mem_sdiff.mpr ⟨ctx.hAsub c3 hv3, fun hu => by rcases mem_union.mp hu with h0 | hF; exact hvn0 h0; exact hvnF hF⟩
            have her_pos : 0 < ((ctx.A c3 \ ctx.A c0).erase f0).card := by
              have := card_erase_le (a := f0) (s := ctx.A c3 \ ctx.A c0)
              by_cases hf0m : f0 ∈ ctx.A c3 \ ctx.A c0
              · rw [card_erase_of_mem hf0m]; omega
              · rw [erase_eq_of_notMem hf0m]; omega
            obtain ⟨r0, hr0⟩ := card_pos.mp her_pos
            have hr0ne : r0 ≠ f0 := (mem_erase.mp hr0).1
            have hr0s := (mem_erase.mp hr0).2
            have hr0_3 := (mem_sdiff.mp hr0s).1; have hr0_n0 := (mem_sdiff.mp hr0s).2
            have hm := ctx.master_score hc3U hr0_3
            have hsav := hsaved_out r0 (mem_erase.mpr ⟨hr0ne, mem_sdiff.mpr ⟨ctx.hAsub c3 hr0_3, hr0_n0⟩⟩)
            exact ⟨r0, hr0_3, by omega⟩
        obtain ⟨v5, hv5, hsc5⟩ := hex5
        have hsub : (ctx.A c3).filter (fun v => ctx.score U c3 v ≤ b) ⊆ (ctx.A c3).erase v5 := fun v hv =>
          mem_erase.mpr ⟨fun h => by have := (mem_filter.mp hv).2; rw [h] at this; omega, (mem_filter.mp hv).1⟩
        exact (card_le_card hsub).trans (by rw [card_erase_of_mem hv5, hAc3_5]; omega)
      · exact (card_le_card (filter_subset _ _)).trans (by omega)
  · -- W c3 = 9 (|A c3| = 6): hc3_slack forces UL.card = 3 (|Light \ UL| = 2) and s ∈ A c3!
    have hWc3_9 : ctx.W c3 = 9 := by omega
    have hAc3_6 : (ctx.A c3).card = 6 := by dsimp only [CtxH1.W] at hWc3_9; omega
    have hUL3 : UL.card = 3 := by split_ifs at hc3_slack <;> omega
    have hLout2 : (ctx.Light \ UL).card = 2 := by omega
    by_cases hb3 : b = 3
    · have hsub : (ctx.A c3).filter (fun v => ctx.score U c3 v ≤ b) ⊆ ctx.A c3 ∩ ctx.A c0 := fun v hv => by
        obtain ⟨hv3, hsc⟩ := mem_filter.mp hv; refine mem_inter.mpr ⟨hv3, ?_⟩
        by_contra hvn0; have := hsc_ge4 v (mem_sdiff.mpr ⟨hv3, hvn0⟩); omega
      exact (card_le_card hsub).trans ((card_le_card inter_subset_right).trans (by omega))
    · by_cases hb4 : b = 4
      · have h5_ge2 : 2 ≤ ((ctx.A c3).filter fun v => 5 ≤ ctx.score U c3 v).card := by
          have hsub : ((ctx.P \ ctx.A c0).erase f0) ∩ ctx.A c3 ⊆ (ctx.A c3).filter fun v => 5 ≤ ctx.score U c3 v := fun v hv => by
            obtain ⟨hv_er, hv3⟩ := mem_inter.mp hv
            have hm := ctx.master_score hc3U hv3
            have hsav := hsaved_out v hv_er
            exact mem_filter.mpr ⟨hv3, by omega⟩
          have hf0_inPA : f0 ∈ ctx.P \ ctx.A c0 := mem_sdiff.mpr ⟨ctx.hFsub hf0F, fun h0 => disjoint_left.mp hA0_disjF h0 hf0F⟩
          have hcard_er : ((ctx.P \ ctx.A c0).erase f0).card = 3 := by
            rw [card_erase_of_mem hf0_inPA, card_sdiff_of_subset (ctx.hAsub c0)]; omega
          have hu : ((ctx.P \ ctx.A c0).erase f0) ∪ ctx.A c3 ⊆ ctx.P :=
            union_subset (fun v hv => (mem_sdiff.mp (mem_erase.mp hv).2).1) (ctx.hAsub c3)
          have hcu := card_union_add_card_inter ((ctx.P \ ctx.A c0).erase f0) (ctx.A c3)
          have hle := card_le_card hu
          exact (by omega : 2 ≤ (((ctx.P \ ctx.A c0).erase f0) ∩ ctx.A c3).card).trans (card_le_card hsub)
        have hct := card_filter_add_card_filter_not (s := ctx.A c3) (p := fun v => ctx.score U c3 v ≤ b)
        have hEq : (ctx.A c3).filter (fun v => ¬ ctx.score U c3 v ≤ b) = (ctx.A c3).filter (fun v => 5 ≤ ctx.score U c3 v) := by
          ext v; simp only [mem_filter]; refine and_congr_right fun _ => by omega
        rw [hEq] at hct; omega
      · by_cases hb5 : b = 5
        · have h6_ge1 : 1 ≤ ((ctx.A c3).filter fun v => 6 ≤ ctx.score U c3 v).card := by
            have hsub : (ctx.F.erase f0) ∩ ctx.A c3 ⊆ (ctx.A c3).filter fun v => 6 ≤ ctx.score U c3 v := fun v hv => by
              obtain ⟨hv_er, hv3⟩ := mem_inter.mp hv
              have hvF := (mem_erase.mp hv_er).2; have hvne := (mem_erase.mp hv_er).1
              have hm := ctx.master_score hc3U hv3; rw [if_pos hvF] at hm
              have hsav := hsaved_out v (mem_erase.mpr ⟨hvne, mem_sdiff.mpr ⟨ctx.hFsub hvF, fun h0 => disjoint_left.mp hA0_disjF h0 hvF⟩⟩)
              exact mem_filter.mpr ⟨hv3, by omega⟩
            have hcard_Fer : (ctx.F.erase f0).card ≥ 2 := by rw [card_erase_of_mem hf0F]; omega
            have hu : (ctx.F.erase f0) ∪ ctx.A c3 ⊆ ctx.P :=
              union_subset (fun v hv => ctx.hFsub (mem_erase.mp hv).2) (ctx.hAsub c3)
            have hcu := card_union_add_card_inter (ctx.F.erase f0) (ctx.A c3)
            have hle := card_le_card hu
            exact (by omega : 1 ≤ ((ctx.F.erase f0) ∩ ctx.A c3).card).trans (card_le_card hsub)
          have hct := card_filter_add_card_filter_not (s := ctx.A c3) (p := fun v => ctx.score U c3 v ≤ b)
          have hEq : (ctx.A c3).filter (fun v => ¬ ctx.score U c3 v ≤ b) = (ctx.A c3).filter (fun v => 6 ≤ ctx.score U c3 v) := by
            ext v; simp only [mem_filter]; refine and_congr_right fun _ => by omega
          rw [hEq] at hct; omega
        · exact (card_le_card (filter_subset _ _)).trans (by omega)

set_option maxHeartbeats 800000 in
private lemma no_light_W7_H2_P7 (ctx : CtxH1) {U : Finset (Fin 7)} (hP4 : 4 ≤ ctx.P.card)
    (hP7eq : ctx.P.card = 7) (hH2 : ctx.Heavy.card = 2) (hno : ∀ c ∈ U, ¬ ctx.CanLast U c)
    {c0 : Fin 7} (hc0U : c0 ∈ U) (hc0L : c0 ∈ ctx.Light) (hW0_7 : ctx.W c0 = 7) : False := by
  obtain ⟨cH1, cH2, hHne, hHeq⟩ := card_eq_two.mp hH2
  have hcH1_H : cH1 ∈ ctx.Heavy := hHeq ▸ mem_insert_self cH1 {cH2}
  have hcH2_H : cH2 ∈ ctx.Heavy := hHeq ▸ mem_insert_of_mem (mem_singleton_self cH2)
  have hwH1_ge6 : 6 ≤ ctx.w cH1 := (mem_filter.mp hcH1_H).2
  have hwH2_ge6 : 6 ≤ ctx.w cH2 := (mem_filter.mp hcH2_H).2
  have hwH1_le8 : ctx.w cH1 ≤ 8 := by by_contra hgt; have : ctx.Heavy.card = 1 := ctx.h9_H1 cH1 (by omega); omega
  have hwH2_le8 : ctx.w cH2 ≤ 8 := by by_contra hgt; have : ctx.Heavy.card = 1 := ctx.h9_H1 cH2 (by omega); omega
  have hwc0_3 := ctx.hw_ge3 c0
  have hwc0_4 : ctx.w c0 ≤ 4 := (mem_filter.mp hc0L).2
  by_cases hw3 : ctx.w c0 = 3
  · exact no_w3_W7_H2 ctx hP4 hHne hHeq hno hc0U hc0L hW0_7 hw3
  have hwc0_eq4 : ctx.w c0 = 4 := by omega
  have hP7 : 7 ≤ ctx.P.card := by omega
  obtain ⟨hP5, hA0_notSL, hA0_dL, _, hmaster, hA0_nd_le, hs_nd3, hHw_ge13, _, _⟩ :=
    master_W7_H2 ctx hP4 hHne hHeq hno hc0U hc0L hW0_7
  have hsum50 := ctx.sumW_P7 hP7
  have hA0_3 : (ctx.A c0).card = 3 := by dsimp only [CtxH1.W] at hW0_7; omega
  have hst := ctx.stuck_W7_char hc0U hW0_7 (hno c0 hc0U)
  have hA0_disjF : Disjoint (ctx.A c0) ctx.F := disjoint_left.mpr fun v hv hF => (hst v hv).2.1 hF
  by_cases h15 : 15 ≤ ctx.w cH1 + ctx.w cH2
  · have hmul2 := ab_cross_le2 (ctx.hw_ab cH1) (ctx.hw_ab cH2) hwH1_ge6 hwH1_le8 hwH2_ge6 hwH2_le8 (Or.inr h15)
    let B117 := (ctx.A c0).filter fun v => ctx.d4 v = 1 ∧ ctx.d3 v = 1
    have hB117_le2 : B117.card ≤ 2 := by
      have h1 := ctx.card_117_sub_H2_le hHne (T := B117) fun v hv => by
        obtain ⟨hvA, hd4, hd3⟩ := mem_filter.mp hv
        refine ⟨hd4, hd3, fun c hvSc => ?_⟩
        rcases ctx.hw_split c with h4 | h6
        · exact absurd hvSc (hA0_notSL v hvA c (mem_filter.mpr ⟨mem_univ c, h4⟩))
        · have hcH : c ∈ ctx.Heavy := mem_filter.mpr ⟨mem_univ c, h6⟩
          rw [hHeq, mem_insert, mem_singleton] at hcH; exact hcH
      omega
    obtain ⟨v, hv⟩ := card_pos.mp (by
      have hct := card_filter_add_card_filter_not (s := ctx.A c0) (p := fun v => ctx.d4 v = 1 ∧ ctx.d3 v = 1)
      change B117.card + _ = _ at hct; omega : 0 < ((ctx.A c0).filter fun v => ¬ (ctx.d4 v = 1 ∧ ctx.d3 v = 1)).card)
    obtain ⟨hvA, hnot11⟩ := mem_filter.mp hv
    have h12 := ctx.deg12 v; have hq := ctx.P_q_le3 (ctx.hAsub c0 hvA); have hdL := hA0_dL v hvA
    have hvnF : v ∉ ctx.F := fun hF => disjoint_left.mp hA0_disjF hvA hF
    have hnot02 : ¬ (ctx.d4 v = 0 ∧ ctx.d3 v = 2) := fun ⟨hd4_0, hd3_2⟩ => by
      have hS_eq : (univ.filter fun x : Fin 7 => v ∈ ctx.S x) = ctx.Heavy := by
        refine eq_of_subset_of_card_le (fun x hx => ?_) (by rw [ctx.card_S_mem_eq_dL3 v]; omega)
        rcases ctx.hw_split x with h4 | h6
        · exact absurd (mem_filter.mp hx).2 (hA0_notSL v hvA x (mem_filter.mpr ⟨mem_univ x, h4⟩))
        · exact mem_filter.mpr ⟨mem_univ x, h6⟩
      let c8 := if ctx.w cH1 = 8 then cH1 else cH2
      have hw8 : ctx.w c8 = 8 := by dsimp only [c8]; split_ifs <;> omega
      have hb8 : ctx.b c8 = 0 := by have := ctx.hw_ab c8; omega
      have hc8H : c8 ∈ ctx.Heavy := by dsimp only [c8]; split_ifs; exact hcH1_H; exact hcH2_H
      have hvS8 : v ∈ ctx.S c8 := (mem_filter.mp (show _ ∈ univ.filter fun x : Fin 7 => _ ∈ ctx.S x from hS_eq.symm ▸ hc8H)).2
      rw [ctx.hS_def] at hvS8; obtain ⟨A, hAF, hvA'⟩ := mem_biUnion.mp hvS8
      have hAc := (mem_filter.mp hAF).2; have h3 := (mem_filter.mp A.2).2; have h4 := ctx.hb4 A.1 (mem_filter.mp A.2).1
      by_cases hA4 : A.1.card = 4
      · have : 1 ≤ ctx.d4 v := card_pos.mpr ⟨A.1, mem_filter.mpr ⟨(mem_filter.mp A.2).1, hA4, hvA'⟩⟩; omega
      · have : 1 ≤ ctx.b c8 := by rw [← (ctx.card_B4_B3_eq_ab c8).2]; exact card_pos.mpr ⟨A, mem_filter.mpr ⟨mem_attach _ _, hAc, by omega⟩⟩
        omega
    have hnd4 : 4 ≤ ctx.need v := by
      have hnd := ctx.hneed_def v; rw [if_pos (ctx.hAsub c0 hvA), if_neg hvnF] at hnd
      change ctx.need v = ctx.d2 v - 5 at hnd; omega
    have := hA0_nd_le v hvA; omega
  by_cases h86_1 : ctx.w cH1 = 8 ∧ ctx.w cH2 = 6
  · exact no_w4_W7_H2_86 ctx hP4 hHne hHeq hno hc0U hc0L hW0_7 hwc0_eq4 h86_1.1 h86_1.2 hP7eq
  by_cases h86_2 : ctx.w cH2 = 8 ∧ ctx.w cH1 = 6
  · exact no_w4_W7_H2_86 ctx hP4 hHne.symm (by rw [hHeq, pair_comm]) hno hc0U hc0L hW0_7 hwc0_eq4 h86_2.1 h86_2.2 hP7eq
  by_cases h77 : ctx.w cH1 = 7 ∧ ctx.w cH2 = 7
  · exact no_w4_W7_H2_77 ctx hP4 hHne hHeq hno hc0U hc0L hW0_7 hwc0_eq4 h77.1 h77.2 hP7eq
  by_cases h76_1 : ctx.w cH1 = 7 ∧ ctx.w cH2 = 6
  · exact no_w4_W7_H2_76 ctx hP4 hHne hHeq hno hc0U hc0L hW0_7 hwc0_eq4 h76_1.1 h76_1.2 hP7eq
  · exact no_w4_W7_H2_76 ctx hP4 hHne.symm (by rw [hHeq, pair_comm]) hno hc0U hc0L hW0_7 hwc0_eq4 (by omega) (by omega) hP7eq

end E19L1H1H1_H3

open E19L1H1H1_H3 in
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro L L3 hsize hlin hcov hMcore hL3eq hP7eq _hLlo _hLhi _hW12 hb4 hn4 hno3 hno6 h7
  have hL3lo : 7 ≤ L3.card := by omega
  have hL3hi : L3.card ≤ 9 := by omega
  have hL3lo' : 7 ≤ (L.filter fun b => 3 ≤ b.card).card := hL3lo
  have hL3hi' : (L.filter fun b => 3 ≤ b.card).card ≤ 11 := by change L3.card ≤ 11; omega
  obtain ⟨c3, hc3_prop, hw_ab, hcnt_ab, ha_le2, hsum_a, hsum_b, ⟨hn3_lo, _⟩, hw_ge3, hinter_all, hw2min, hlight_sing⟩ :=
    exists_w2min_col7 L hb4 hn4 hL3lo' hL3hi' hno3 hno6 h7
  have hn3_eq4 : (L.filter fun b => b.card = 3).card = 4 := by
    have hu : (L.filter fun b => b.card = 4) ∪ (L.filter fun b => b.card = 3) = L3 := by
      ext b; simp only [L3, mem_union, mem_filter]; constructor
      · rintro (⟨h, h4⟩ | ⟨h, h3⟩) <;> exact ⟨h, by omega⟩
      · rintro ⟨h, h3⟩; have := hb4 b h; by_cases h4 : b.card = 4; exact Or.inl ⟨h, h4⟩; exact Or.inr ⟨h, by omega⟩
    have hd : Disjoint (L.filter fun b => b.card = 4) (L.filter fun b => b.card = 3) :=
      disjoint_left.mpr fun b h4 h3 => by have := (mem_filter.mp h4).2; have := (mem_filter.mp h3).2; omega
    have hcard : (L.filter fun b => b.card = 4).card + (L.filter fun b => b.card = 3).card = L3.card := by
      rw [← card_union_of_disjoint hd, hu]
    omega
  have hn3_hi : (L.filter fun b => b.card = 3).card ≤ 4 := by omega
  let S : Fin 7 → Finset (Fin 13) := fun c => (L3.attach.filter fun A => c3 A = c).biUnion fun A => A.1
  let a : Fin 7 → ℕ := fun c => (L3.attach.filter fun A => c3 A = c ∧ A.1.card = 4).card
  let b : Fin 7 → ℕ := fun c => (L3.attach.filter fun A => c3 A = c ∧ A.1.card = 3).card
  let w : Fin 7 → ℕ := fun c => (S c).card
  have hprof := profile_bounds_h1 hw_ab ha_le2 hsum_a hsum_b hn3_lo hn3_hi hw_ge3
  obtain ⟨_hsum_w, hw_le11, hw_split, hH_le, hL_ge5, h9_le1, h9_H1⟩ := hprof
  have hH_le2 : (univ.filter fun c : Fin 7 => 6 ≤ w c).card ≤ 2 := hH_le.trans (by omega)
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
  obtain ⟨s, center, I, F, hsF, hFsub, hF_in, hI2, hI_indep, hsmax, hF_ge2, _hF_blk_le, hF_blk⟩ :=
    exists_star_F L hsize hlin hcov hb4 hn4 hPne
  let need : Fin 13 → ℕ := fun v => if v ∈ P then (if v ∈ F then d2 v - 6 else d2 v - 5) else 0
  have hfeas := sched_feasible_h1 L hsize hlin hcov hb4 c3 hc3_prop hH_le2 h9_le1 hw_le11 hw_split F
  obtain ⟨A, hAsub, hAval, hAdeg, hmove, hswap2⟩ := exists_lex_schedule_k7 L S P F need hfeas
  have hsumW_b := sumW_bounds L hsize hlin hcov hb4 hn4 hn3_lo (by omega) F hFsub hF_ge2 hF_blk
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
  let ctx : CtxH1 := {
    L := L, hsize := hsize, hlin := hlin, hcov := hcov, hb4 := hb4, hn4 := hn4,
    c3 := c3, hc3 := hc3_prop, S := S, hS_def := fun _ => rfl, a := a, b := b, w := w, hw_def := fun _ => rfl,
    hw_ab := hw_ab, hcnt_ab := hcnt_ab, ha_le2 := ha_le2, hsum_a := hsum_a, hsum_b := hsum_b,
    hn3_lo := hn3_lo, hn3_hi := hn3_hi, hw_ge3 := hw_ge3, hw_le11 := hw_le11, hw_split := hw_split,
    hH_le := hH_le, hL_ge5 := hL_ge5, h9_le1 := h9_le1, h9_H1 := h9_H1,
    hinter_all := hinter_all, hw2min := hw2min, hlight_sing := hlight_sing,
    s := s, P := P, F := F, hP_def := rfl, hsF := hsF, hFsub := hFsub, hsmax := hsmax,
    hF_ge2 := hF_ge2, hF_blk := hF_blk, hP_le8 := hsumW_b.1,
    need := need, hneed_def := fun _ => rfl, A := A, hAsub := hAsub, hAval := hAval, hAdeg := hAdeg,
    hmove := hmove, hswap2 := hswap2,
    hsumW_P4 := fun h => hsumW_eq ▸ hsumW_b.2.1 h,
    hsumW_P5 := fun h => hsumW_eq ▸ hsumW_b.2.2.1 h,
    hsumW_P7 := fun h => hsumW_eq ▸ hsumW_b.2.2.2.1 h,
    hsumW_P8 := fun h => hsumW_eq ▸ hsumW_b.2.2.2.2 h
  }
  have hn3_4 : ctx.n3 = 4 := hn3_eq4
  have hHpos : 1 ≤ ctx.Heavy.card := heavy_pos_of_n3_4 ctx hn3_4
  have hP7_ctx : ctx.P.card = 7 := hP7eq
  have hpeel : ∀ U : Finset (Fin 7), U.Nonempty → ∃ c ∈ U, ctx.CanLast U c :=
    ctx.peel_step hHpos (by omega)
      (fun U c0 _ h2 h3 h4 h5 h6 h7 => no_light_W7_H1_n3_4 ctx h2 h3 h4 h5 h6 h7 hn3_4)
      (fun U c0 _ h2 h3 h4 h5 h6 h7 => no_light_W7_H2_P7 ctx h2 hP7_ctx h3 h4 h5 h6 h7)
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
      have hsc := hfsc i; dsimp only [CtxH1.score] at hsc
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
