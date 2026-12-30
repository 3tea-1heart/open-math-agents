import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Complete unconditional all-`n` closure proof of `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2` (SibS3_n3 (|S3| = n + 3), Wave 16):
Proves directly that `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2` holds vacuously for all `n ≥ 13` via `E19SibS3Wave16.not_sib_n3` (zero open children remain). -/

open Finset
open scoped Classical

namespace E19SibS3Wave16

private lemma card_filter_add_not {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter fun x => ¬ p x).card = s.card := by
  have hdisj : Disjoint (s.filter p) (s.filter fun x => ¬ p x) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1; ext x; simp only [Finset.mem_union, Finset.mem_filter]
  by_cases hp : p x <;> tauto

private lemma concave_quad_pos {A B C L R x : ℤ} (hA : 0 < A)
    (hL : 0 < -A * L * L + B * L + C)
    (hR : 0 < -A * R * R + B * R + C)
    (hxL : L ≤ x) (hxR : x ≤ R) :
    0 < -A * x * x + B * x + C := by
  by_cases hLR : L = R
  · subst hLR; have : x = L := by omega
    subst this; exact hL
  · have hpos : 0 < R - L := by omega
    have hprod : 0 ≤ A * (x - L) * (R - x) := by
      have h1 : 0 ≤ x - L := by omega
      have h2 : 0 ≤ R - x := by omega
      positivity
    have hlin : 0 < (R - x) * (-A * L * L + B * L + C) + (x - L) * (-A * R * R + B * R + C) := by
      by_cases hxLeq : x = L
      · subst hxLeq; nlinarith
      · have h1 : 0 < x - L := by omega
        have h2 : 0 ≤ R - x := by omega
        nlinarith
    have hid : (R - L) * (-A * x * x + B * x + C) =
        (R - x) * (-A * L * L + B * L + C) + (x - L) * (-A * R * R + B * R + C) +
        (R - L) * (A * (x - L) * (R - x)) := by ring
    nlinarith

private lemma pair_budget_in_sub {n : ℕ} {L T : Finset (Finset (Fin n))} {V : Finset (Fin n)}
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hTL : T ⊆ L) :
    ∑ a ∈ T, (a ∩ V).card * ((a ∩ V).card - 1) ≤ V.card * (V.card - 1) := by
  let P (a : Finset (Fin n)) := (a ∩ V).offDiag
  have hdisj : Set.PairwiseDisjoint (T : Set (Finset (Fin n))) P := by
    intro a ha b hb hab
    change Disjoint (P a) (P b)
    rw [Finset.disjoint_left]
    intro p hpa hpb
    rw [Finset.mem_offDiag] at hpa hpb
    have h1 : p.1 ∈ a ∩ b := Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hpa.1).1, (Finset.mem_inter.mp hpb.1).1⟩
    have h2 : p.2 ∈ a ∩ b := Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hpa.2.1).1, (Finset.mem_inter.mp hpb.2.1).1⟩
    have hle := hlin a (hTL ha) b (hTL hb) hab
    have h2le : 2 ≤ (a ∩ b).card := by
      have : ({p.1, p.2} : Finset (Fin n)) ⊆ a ∩ b := by
        intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx
        · exact h1
        · rw [Finset.mem_singleton.mp hx]; exact h2
      calc 2 = ({p.1, p.2} : Finset (Fin n)).card := (Finset.card_pair hpa.2.2).symm
        _ ≤ (a ∩ b).card := Finset.card_le_card this
    omega
  have hsub : T.biUnion P ⊆ V.offDiag := by
    intro p hp
    rcases Finset.mem_biUnion.mp hp with ⟨a, _, hpa⟩
    rw [Finset.mem_offDiag] at hpa ⊢
    exact ⟨(Finset.mem_inter.mp hpa.1).2, (Finset.mem_inter.mp hpa.2.1).2, hpa.2.2⟩
  have hcard : ∑ a ∈ T, (P a).card = (T.biUnion P).card := (Finset.card_biUnion hdisj).symm
  have hP : ∀ a ∈ T, (P a).card = (a ∩ V).card * ((a ∩ V).card - 1) := fun a _ => by
    simp only [P, Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]
  calc ∑ a ∈ T, (a ∩ V).card * ((a ∩ V).card - 1)
      = ∑ a ∈ T, (P a).card := Finset.sum_congr rfl fun a ha => (hP a ha).symm
    _ = (T.biUnion P).card := hcard
    _ ≤ V.offDiag.card := Finset.card_le_card hsub
    _ = V.card * (V.card - 1) := by
        simp only [Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]

private lemma pair_budget_sub {n : ℕ} {L T : Finset (Finset (Fin n))}
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hTL : T ⊆ L) :
    ∑ a ∈ T, a.card * (a.card - 1) ≤ n * (n - 1) := by
  have h := pair_budget_in_sub (V := (Finset.univ : Finset (Fin n))) hlin hTL
  simpa using h

private lemma point_lin_budget_in {n : ℕ} {L T : Finset (Finset (Fin n))} {V : Finset (Fin n)}
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hTL : T ⊆ L) {x : Fin n} (hxV : x ∈ V) :
    ∑ a ∈ T.filter (x ∈ ·), ((a ∩ V).erase x).card ≤ V.card - 1 := by
  have hdisj : Set.PairwiseDisjoint ((T.filter (x ∈ ·)) : Set (Finset (Fin n)))
      (fun a => (a ∩ V).erase x) := by
    intro a ha b hb hab
    change Disjoint ((a ∩ V).erase x) ((b ∩ V).erase x)
    rw [Finset.mem_coe, Finset.mem_filter] at ha hb
    rw [Finset.disjoint_left]
    intro y hya hyb
    rw [Finset.mem_erase, Finset.mem_inter] at hya hyb
    have h1 : x ∈ a ∩ b := Finset.mem_inter.mpr ⟨ha.2, hb.2⟩
    have h2 : y ∈ a ∩ b := Finset.mem_inter.mpr ⟨hya.2.1, hyb.2.1⟩
    have hle := hlin a (hTL ha.1) b (hTL hb.1) hab
    have h2le : 2 ≤ (a ∩ b).card := by
      have : ({x, y} : Finset (Fin n)) ⊆ a ∩ b := by
        intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz
        · exact h1
        · rw [Finset.mem_singleton.mp hz]; exact h2
      calc 2 = ({x, y} : Finset (Fin n)).card := (Finset.card_pair hya.1.symm).symm
        _ ≤ (a ∩ b).card := Finset.card_le_card this
    omega
  have hsub : (T.filter (x ∈ ·)).biUnion (fun a => (a ∩ V).erase x) ⊆ V.erase x := by
    intro y hy
    rcases Finset.mem_biUnion.mp hy with ⟨a, _, hya⟩
    rw [Finset.mem_erase, Finset.mem_inter] at hya
    exact Finset.mem_erase.mpr ⟨hya.1, hya.2.2⟩
  calc ∑ a ∈ T.filter (x ∈ ·), ((a ∩ V).erase x).card
      = ((T.filter (x ∈ ·)).biUnion (fun a => (a ∩ V).erase x)).card :=
        (Finset.card_biUnion hdisj).symm
    _ ≤ (V.erase x).card := Finset.card_le_card hsub
    _ = V.card - 1 := Finset.card_erase_of_mem hxV

private lemma point_lin_budget {n : ℕ} {L T : Finset (Finset (Fin n))}
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hTL : T ⊆ L) (x : Fin n) :
    ∑ a ∈ T.filter (x ∈ ·), (a.card - 1) ≤ n - 1 := by
  have h := point_lin_budget_in (V := (Finset.univ : Finset (Fin n))) hlin hTL (Finset.mem_univ x)
  have heq : ∑ a ∈ T.filter (x ∈ ·), ((a ∩ Finset.univ).erase x).card =
      ∑ a ∈ T.filter (x ∈ ·), (a.card - 1) := by
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.inter_univ, Finset.card_erase_of_mem (Finset.mem_filter.mp ha).2]
  rw [heq, Finset.card_univ, Fintype.card_fin] at h
  exact h

private lemma inc_sum_eq {n : ℕ} (T : Finset (Finset (Fin n))) :
    ∑ a ∈ T, a.card = ∑ x : Fin n, (T.filter (x ∈ ·)).card := by
  simp_rw [Finset.card_eq_sum_ones]
  calc ∑ a ∈ T, ∑ _x ∈ a, 1
      = ∑ a ∈ T, ∑ x : Fin n, if x ∈ a then 1 else 0 := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_ite_mem, Finset.univ_inter]
    _ = ∑ x : Fin n, ∑ a ∈ T, if x ∈ a then 1 else 0 := Finset.sum_comm
    _ = ∑ x : Fin n, ∑ _a ∈ T.filter (x ∈ ·), 1 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_filter]

private lemma inc_sum_in_sub {n : ℕ} (T : Finset (Finset (Fin n))) (V : Finset (Fin n)) :
    ∑ a ∈ T, (a ∩ V).card = ∑ x ∈ V, (T.filter (x ∈ ·)).card := by
  simp_rw [Finset.card_eq_sum_ones]
  calc ∑ a ∈ T, ∑ _x ∈ a ∩ V, 1
      = ∑ a ∈ T, ∑ x ∈ V, if x ∈ a then 1 else 0 := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_ite_mem, Finset.inter_comm]
    _ = ∑ x ∈ V, ∑ a ∈ T, if x ∈ a then 1 else 0 := Finset.sum_comm
    _ = ∑ x ∈ V, ∑ _a ∈ T.filter (x ∈ ·), 1 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_filter]

private lemma dg_eq_sum_deg_sub_one {n : ℕ} {L T : Finset (Finset (Fin n))}
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hTL : T ⊆ L) {a : Finset (Fin n)} (ha : a ∈ T) :
    ((T.erase a).filter fun b => (a ∩ b).Nonempty).card =
      ∑ x ∈ a, ((T.filter (x ∈ ·)).card - 1) := by
  have hdisj : Set.PairwiseDisjoint (a : Set (Fin n))
      (fun x => (T.erase a).filter (x ∈ ·)) := by
    intro x hx y hy hxy
    change Disjoint ((T.erase a).filter (x ∈ ·)) ((T.erase a).filter (y ∈ ·))
    rw [Finset.disjoint_left]
    intro b hbx hby
    rw [Finset.mem_filter, Finset.mem_erase] at hbx hby
    have h1 : x ∈ a ∩ b := Finset.mem_inter.mpr ⟨hx, hbx.2⟩
    have h2 : y ∈ a ∩ b := Finset.mem_inter.mpr ⟨hy, hby.2⟩
    have hle := hlin a (hTL ha) b (hTL hbx.1.2) hbx.1.1.symm
    have h2le : 2 ≤ (a ∩ b).card := by
      have : ({x, y} : Finset (Fin n)) ⊆ a ∩ b := by
        intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz
        · exact h1
        · rw [Finset.mem_singleton.mp hz]; exact h2
      calc 2 = ({x, y} : Finset (Fin n)).card := (Finset.card_pair hxy).symm
        _ ≤ (a ∩ b).card := Finset.card_le_card this
    omega
  have hbiu : a.biUnion (fun x => (T.erase a).filter (x ∈ ·)) =
      (T.erase a).filter fun b => (a ∩ b).Nonempty := by
    ext b
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.Nonempty, Finset.mem_inter]
    constructor
    · rintro ⟨x, hxa, hbe, hxb⟩; exact ⟨hbe, x, hxa, hxb⟩
    · rintro ⟨hbe, x, hxa, hxb⟩; exact ⟨x, hxa, hbe, hxb⟩
  rw [← hbiu, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hfe : (T.erase a).filter (x ∈ ·) = (T.filter (x ∈ ·)).erase a := by
    ext b; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
  rw [hfe, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨ha, hx⟩)]

private lemma mul_q_ge_n {n d : ℕ} {L T : Finset (Finset (Fin n))}
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hTL : T ⊆ L)
    (hmax : ∀ x : Fin n, (T.filter (x ∈ ·)).card ≤ d)
    {a : Finset (Fin n)} (ha : a ∈ T)
    (hdg : n ≤ ((T.erase a).filter fun b => (a ∩ b).Nonempty).card) :
    n ≤ a.card * (d - 1) := by
  rw [dg_eq_sum_deg_sub_one hlin hTL ha] at hdg
  have hle : ∑ x ∈ a, ((T.filter (x ∈ ·)).card - 1) ≤ ∑ _x ∈ a, (d - 1) :=
    Finset.sum_le_sum fun x _ => Nat.sub_le_sub_right (hmax x) 1
  rw [Finset.sum_const, smul_eq_mul] at hle
  omega

private lemma card_ge_of_miss {n : ℕ} {L T : Finset (Finset (Fin n))}
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hTL : T ⊆ L) {a : Finset (Fin n)} (ha : a ∈ T) {p : Fin n} (hpna : p ∉ a)
    {r : ℕ} (hmiss : T.card ≤ ((T.erase a).filter fun b => (a ∩ b).Nonempty).card + 1 + r) :
    (T.filter (p ∈ ·)).card - r ≤ a.card := by
  let P := T.filter (p ∈ ·)
  let M := P.filter fun b => (a ∩ b).Nonempty
  let N := P.filter fun b => ¬ (a ∩ b).Nonempty
  have hPN : M.card + N.card = P.card := card_filter_add_not P _
  have hN_sub : N ⊆ (T.erase a).filter fun b => ¬ (a ∩ b).Nonempty := by
    intro b hb
    rw [Finset.mem_filter] at hb ⊢
    have hba : b ≠ a := fun h => hpna (h ▸ (Finset.mem_filter.mp hb.1).2)
    exact ⟨Finset.mem_erase.mpr ⟨hba, (Finset.mem_filter.mp hb.1).1⟩, hb.2⟩
  have hcomp : ((T.erase a).filter fun b => (a ∩ b).Nonempty).card +
      ((T.erase a).filter fun b => ¬ (a ∩ b).Nonempty).card = (T.erase a).card :=
    card_filter_add_not (T.erase a) _
  have her : (T.erase a).card = T.card - 1 := Finset.card_erase_of_mem ha
  have hNle : N.card ≤ r := by
    have h1 := Finset.card_le_card hN_sub
    have hT1 : 1 ≤ T.card := Finset.card_pos.mpr ⟨a, ha⟩
    omega
  have hMle : M.card ≤ a.card := by
    have hmaps : ∀ b ∈ M, ∃ x ∈ a, x ∈ b := fun b hb => by
      rcases (Finset.mem_filter.mp hb).2 with ⟨x, hx⟩
      exact ⟨x, (Finset.mem_inter.mp hx).1, (Finset.mem_inter.mp hx).2⟩
    choose f hf using hmaps
    have hinj : ∀ b1 (hb1 : b1 ∈ M), ∀ b2 (hb2 : b2 ∈ M), f b1 hb1 = f b2 hb2 → b1 = b2 := by
      intro b1 hb1 b2 hb2 heq
      by_contra hne
      have hb1T : b1 ∈ T := (Finset.mem_filter.mp (Finset.mem_filter.mp hb1).1).1
      have hb2T : b2 ∈ T := (Finset.mem_filter.mp (Finset.mem_filter.mp hb2).1).1
      have hp1 : p ∈ b1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hb1).1).2
      have hp2 : p ∈ b2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hb2).1).2
      have hx1 : f b1 hb1 ∈ b1 := (hf b1 hb1).2
      have hx2 : f b1 hb1 ∈ b2 := heq ▸ (hf b2 hb2).2
      have hne_px : p ≠ f b1 hb1 := fun h => hpna (h ▸ (hf b1 hb1).1)
      have hle := hlin b1 (hTL hb1T) b2 (hTL hb2T) hne
      have h2le : 2 ≤ (b1 ∩ b2).card := by
        have : ({p, f b1 hb1} : Finset (Fin n)) ⊆ b1 ∩ b2 := by
          intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz
          · exact Finset.mem_inter.mpr ⟨hp1, hp2⟩
          · rw [Finset.mem_singleton.mp hz]; exact Finset.mem_inter.mpr ⟨hx1, hx2⟩
        calc 2 = ({p, f b1 hb1} : Finset (Fin n)).card := (Finset.card_pair hne_px).symm
          _ ≤ (b1 ∩ b2).card := Finset.card_le_card this
      omega
    exact Finset.card_le_card_of_injOn (fun b => if hb : b ∈ M then f b hb else p)
      (fun b hb => by
        rw [Finset.mem_coe] at hb ⊢
        simp only [dif_pos hb]; exact (hf b hb).1)
      (fun b1 hb1 b2 hb2 heq => by
        rw [Finset.mem_coe] at hb1 hb2
        simp only [dif_pos hb1, dif_pos hb2] at heq
        exact hinj b1 hb1 b2 hb2 heq)
  dsimp only [P] at hPN
  omega

private lemma exists_max_deg {n : ℕ} (hn : 1 ≤ n) (T : Finset (Finset (Fin n))) :
    ∃ p : Fin n, ∀ x : Fin n, (T.filter (x ∈ ·)).card ≤ (T.filter (p ∈ ·)).card := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := by
    rw [Finset.univ_nonempty_iff]; exact ⟨⟨0, hn⟩⟩
  obtain ⟨p, _, hp⟩ := Finset.exists_max_image Finset.univ (fun x : Fin n => (T.filter (x ∈ ·)).card) hne
  exact ⟨p, fun x => hp x (Finset.mem_univ x)⟩

private lemma mul_sq_ge_pair {q a n : ℕ} (hqa : n ≤ a * q) (hqn : q ≤ n) :
    n * (n - q) ≤ q * q * (a * (a - 1)) := by
  by_cases ha0 : a = 0
  · subst ha0; simp at hqa; subst hqa; simp
  · have ha1 : 1 ≤ a := Nat.pos_of_ne_zero ha0
    have h1 : n - q ≤ (a - 1) * q := by
      have hmul : (a - 1) * q + q = a * q := by
        calc (a - 1) * q + q = (a - 1 + 1) * q := by ring
          _ = a * q := by rw [Nat.sub_add_cancel ha1]
      have h2 := Nat.sub_le_sub_right hqa q
      rw [← hmul, Nat.add_sub_cancel] at h2
      exact h2
    calc n * (n - q) ≤ (a * q) * ((a - 1) * q) := Nat.mul_le_mul hqa h1
      _ = q * q * (a * (a - 1)) := by ring

-- Pure-ℕ arithmetic helpers (no Fin n / Finset in scope, so zify/nlinarith is instant)

private lemma reg1_arith_false {n k : ℕ} (hn1 : 1 ≤ n) (hk1 : 1 ≤ k)
    (h1 : (n + k) * n ≤ n * (n - 1)) : False := by
  have : n * (n - 1) < (n + k) * n := by
    have hlt : n - 1 < n + k := by omega
    calc n * (n - 1) < n * (n + k) := Nat.mul_lt_mul_of_pos_left hlt (by omega)
      _ = (n + k) * n := by ring
  omega

private lemma sib2_case3_false {q n : ℕ} (hq4 : 4 ≤ q)
    (hlo : 2 * q + 3 ≤ n) (hhi : n ≤ q * (q - 1))
    (hcap : q * q * (n + 1 - q) * (q * (q - 1)) + (q + 1) * (n * (n - q)) ≤ q * q * (n * (n - 1))) :
    False := by
  have hcapZ : (q : ℤ) * q * ((n : ℤ) + 1 - q) * (q * (q - 1)) +
      ((q : ℤ) + 1) * ((n : ℤ) * (n - q)) ≤ (q : ℤ) * q * ((n : ℤ) * (n - 1)) := by
    zify [show 1 ≤ q by omega, show q ≤ n + 1 by omega, show q ≤ n by omega, show 1 ≤ n by omega] at hcap
    linarith
  have hq4z : (4 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq4
  have hloz : 2 * (q : ℤ) + 3 ≤ (n : ℤ) := by exact_mod_cast hlo
  have hhiz : (n : ℤ) ≤ (q : ℤ) * ((q : ℤ) - 1) := by
    zify [show 1 ≤ q by omega] at hhi; exact hhi
  let A : ℤ := (q : ℤ) * q - q - 1
  let B : ℤ := (q : ℤ) * q * q * (q - 1) - q * (q + 1) + q * q
  let C : ℤ := (q : ℤ) * q * q * (q - 1) * (1 - q)
  have hA : 0 < A := by dsimp only [A]; nlinarith
  have hrew : ∀ x : ℤ,
      (q : ℤ) * q * (x + 1 - q) * (q * (q - 1)) + (q + 1) * (x * (x - q)) -
      q * q * (x * (x - 1)) = -A * x * x + B * x + C := fun x => by
    dsimp only [A, B, C]; ring
  have hL : 0 < -A * (2 * (q : ℤ) + 3) * (2 * q + 3) + B * (2 * q + 3) + C := by
    rw [← hrew (2 * (q : ℤ) + 3)]
    have hfac : (q : ℤ) * q * (2 * q + 3 + 1 - q) * (q * (q - 1)) +
        (q + 1) * ((2 * q + 3) * (2 * q + 3 - q)) -
        q * q * ((2 * q + 3) * (2 * q + 3 - 1)) =
        (q + 3) * (q * q * q * (q - 4) + 5 * q + 3) := by ring
    rw [hfac]
    have h1 : 0 < (q : ℤ) + 3 := by omega
    have h2 : 0 ≤ (q : ℤ) * q * q * (q - 4) := by
      have hq0 : (0 : ℤ) ≤ (q : ℤ) := by omega
      have hq4' : (0 : ℤ) ≤ (q : ℤ) - 4 := by omega
      positivity
    have h3 : 0 < (q : ℤ) * q * q * (q - 4) + 5 * q + 3 := by linarith
    exact mul_pos h1 h3
  have hR : 0 < -A * ((q : ℤ) * (q - 1)) * (q * (q - 1)) + B * (q * (q - 1)) + C := by
    rw [← hrew ((q : ℤ) * (q - 1))]
    have hfac : (q : ℤ) * q * (q * (q - 1) + 1 - q) * (q * (q - 1)) +
        (q + 1) * (q * (q - 1) * (q * (q - 1) - q)) -
        q * q * (q * (q - 1) * (q * (q - 1) - 1)) =
        q * q * (q - 2) * (q - 1) := by ring
    rw [hfac]
    have h1 : 0 < (q : ℤ) := by omega
    have h2 : 0 < (q : ℤ) - 2 := by omega
    have h3 : 0 < (q : ℤ) - 1 := by omega
    positivity
  have hpos := concave_quad_pos hA hL hR hloz hhiz
  rw [← hrew (n : ℤ)] at hpos
  linarith

private lemma sib3_caseE_false {q n : ℕ} (hq6 : 6 ≤ q)
    (hlo : 2 * q + 3 ≤ n) (hhi : n ≤ q * (q - 3))
    (hcap : q * q * (n + 2 - q) * ((q - 1) * (q - 2)) + (q + 1) * (n * (n - q)) ≤ q * q * (n * (n - 1))) :
    False := by
  have hcapZ : (q : ℤ) * q * ((n : ℤ) + 2 - q) * ((q - 1) * (q - 2)) +
      ((q : ℤ) + 1) * ((n : ℤ) * (n - q)) ≤ (q : ℤ) * q * ((n : ℤ) * (n - 1)) := by
    zify [show 1 ≤ q by omega, show 2 ≤ q by omega, show q ≤ n + 2 by omega, show q ≤ n by omega, show 1 ≤ n by omega] at hcap
    linarith
  have hq6z : (6 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq6
  have hloz : 2 * (q : ℤ) + 3 ≤ (n : ℤ) := by exact_mod_cast hlo
  have hhiz : (n : ℤ) ≤ (q : ℤ) * ((q : ℤ) - 3) := by
    zify [show 3 ≤ q by omega] at hhi; exact hhi
  let A : ℤ := (q : ℤ) * q - q - 1
  let B : ℤ := (q : ℤ) * q * (q - 1) * (q - 2) - q * (q + 1) + q * q
  let C : ℤ := (q : ℤ) * q * (2 - q) * (q - 1) * (q - 2)
  have hA : 0 < A := by dsimp only [A]; nlinarith
  have hrew : ∀ x : ℤ,
      (q : ℤ) * q * (x + 2 - q) * ((q - 1) * (q - 2)) + (q + 1) * (x * (x - q)) -
      q * q * (x * (x - 1)) = -A * x * x + B * x + C := fun x => by
    dsimp only [A, B, C]; ring
  have hL : 0 < -A * (2 * (q : ℤ) + 3) * (2 * q + 3) + B * (2 * q + 3) + C := by
    rw [← hrew (2 * (q : ℤ) + 3)]
    let u : ℤ := (q : ℤ) - 6
    have hu : 0 ≤ u := by dsimp only [u]; omega
    have hqeq : (q : ℤ) = u + 6 := by dsimp only [u]; omega
    rw [hqeq]
    have hexp : (u + 6) * (u + 6) * (2 * (u + 6) + 3 + 2 - (u + 6)) * (((u + 6) - 1) * ((u + 6) - 2)) +
        ((u + 6) + 1) * ((2 * (u + 6) + 3) * (2 * (u + 6) + 3 - (u + 6))) -
        (u + 6) * (u + 6) * ((2 * (u + 6) + 3) * (2 * (u + 6) + 3 - 1)) =
        u ^ 5 + 28 * u ^ 4 + 291 * u ^ 3 + 1365 * u ^ 2 + 2682 * u + 1305 := by ring
    rw [hexp]; positivity
  have hR : 0 < -A * ((q : ℤ) * (q - 3)) * (q * (q - 3)) + B * (q * (q - 3)) + C := by
    rw [← hrew ((q : ℤ) * (q - 3))]
    let u : ℤ := (q : ℤ) - 6
    have hu : 0 ≤ u := by dsimp only [u]; omega
    have hqeq : (q : ℤ) = u + 6 := by dsimp only [u]; omega
    rw [hqeq]
    have hexp : (u + 6) * (u + 6) * ((u + 6) * ((u + 6) - 3) + 2 - (u + 6)) * (((u + 6) - 1) * ((u + 6) - 2)) +
        ((u + 6) + 1) * ((u + 6) * ((u + 6) - 3) * ((u + 6) * ((u + 6) - 3) - (u + 6))) -
        (u + 6) * (u + 6) * ((u + 6) * ((u + 6) - 3) * ((u + 6) * ((u + 6) - 3) - 1)) =
        2 * u ^ 4 + 36 * u ^ 3 + 232 * u ^ 2 + 624 * u + 576 := by ring
    rw [hexp]; positivity
  have hpos := concave_quad_pos hA hL hR hloz hhiz
  rw [← hrew (n : ℤ)] at hpos
  linarith

private lemma qsq_s_lb {q k s b : ℕ} (hq4 : 4 ≤ q) (hk2 : 2 ≤ k)
    (hsb : s + b = q * q + k)
    (htot : s * (q * (q - 1)) + b * ((q + 1) * q) ≤ q * q * (q * q - 1)) :
    q * q + 3 * q + 2 ≤ 2 * s := by
  have htotZ : (s : ℤ) * ((q : ℤ) * (q - 1)) + (b : ℤ) * (((q : ℤ) + 1) * q) ≤
      ((q : ℤ) * q) * ((q : ℤ) * q - 1) := by
    zify [show 1 ≤ q by omega, show 1 ≤ q * q by nlinarith] at htot; linarith
  have hsbZ : (s : ℤ) + (b : ℤ) = (q : ℤ) * q + (k : ℤ) := by exact_mod_cast hsb
  have hq4z : (4 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq4
  have hk2z : (2 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk2
  have hbZ : (b : ℤ) = (q : ℤ) * q + (k : ℤ) - (s : ℤ) := by linarith
  rw [hbZ] at htotZ
  have h1 : (q : ℤ) * ((q : ℤ) * q + 3 * q + 2) ≤ (q : ℤ) * (2 * (s : ℤ)) := by nlinarith
  have h2 : (q : ℤ) * q + 3 * q + 2 ≤ 2 * (s : ℤ) := by nlinarith
  exact_mod_cast h2

private lemma qsq_arith_false {q vf s : ℕ} (hq4 : 4 ≤ q)
    (hvf : 2 * vf ≤ q * q + 2 * q - 4)
    (hs : q * q + 3 * q + 2 ≤ 2 * s)
    (hpair : s * (q * (q - 1)) ≤ vf * (vf - 1)) : False := by
  have hs_pos : 1 ≤ s := by nlinarith
  have hvf1 : 1 ≤ vf := by
    by_contra h
    have : vf = 0 := by omega
    subst this
    have hq2 : 1 ≤ q * (q - 1) := by
      have : 1 ≤ q - 1 := by omega
      nlinarith
    have : 1 ≤ s * (q * (q - 1)) := Nat.mul_le_mul hs_pos hq2
    simp at hpair; omega
  have h1 : 4 * (s * (q * (q - 1))) ≤ 4 * (vf * (vf - 1)) := Nat.mul_le_mul_left 4 hpair
  have hvfZ : 2 * (vf : ℤ) ≤ (q : ℤ) * q + 2 * q - 4 := by
    zify [show 4 ≤ q * q + 2 * q by nlinarith] at hvf; linarith
  have hsZ : (q : ℤ) * q + 3 * q + 2 ≤ 2 * (s : ℤ) := by exact_mod_cast hs
  have hpairZ : 4 * ((s : ℤ) * ((q : ℤ) * (q - 1))) ≤ 4 * ((vf : ℤ) * ((vf : ℤ) - 1)) := by
    zify [show 1 ≤ q by omega, hvf1] at h1; linarith
  have hq4z : (4 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq4
  have hqq : (0 : ℤ) ≤ (q : ℤ) * ((q : ℤ) - 1) := by nlinarith
  have hlhs : 2 * ((q : ℤ) * q + 3 * q + 2) * ((q : ℤ) * (q - 1)) ≤
      4 * ((s : ℤ) * ((q : ℤ) * (q - 1))) := by
    have hmul : ((q : ℤ) * q + 3 * q + 2) * (2 * ((q : ℤ) * (q - 1))) ≤
        (2 * (s : ℤ)) * (2 * ((q : ℤ) * (q - 1))) :=
      mul_le_mul_of_nonneg_right hsZ (by linarith)
    linarith
  have hrhs : 4 * ((vf : ℤ) * ((vf : ℤ) - 1)) ≤
      ((q : ℤ) * q + 2 * q - 4) * ((q : ℤ) * q + 2 * q - 6) := by
    have : 0 ≤ ((q : ℤ) * q + 2 * q - 4 - 2 * (vf : ℤ)) *
        ((q : ℤ) * q + 2 * q - 6 + 2 * (vf : ℤ)) := by nlinarith
    nlinarith
  have hdiff : 2 * ((q : ℤ) * q + 3 * q + 2) * ((q : ℤ) * (q - 1)) -
      ((q : ℤ) * q + 2 * q - 4) * ((q : ℤ) * q + 2 * q - 6) =
      (q : ℤ) ^ 4 + 4 * (q : ℤ) ^ 2 + 16 * (q : ℤ) - 24 := by ring
  nlinarith

private lemma qm1_inc_false {q : ℕ} (hq5 : 5 ≤ q)
    (hcontra : (q * (q - 1) - 1) * (q + 1) ≤ (q * (q - 1) + 3) * (q - 1) + q) : False := by
  have hq5z : (5 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq5
  have h1 : 1 ≤ q * (q - 1) := by
    have : 1 ≤ q - 1 := by omega
    nlinarith
  zify [show 1 ≤ q by omega, h1] at hcontra
  nlinarith

private lemma qm1_e0_false {q : ℕ} (hq5 : 5 ≤ q)
    (h4q : q * (q - 1) + 2 ≤ 4 * q - 4) : False := by
  have hq5z : (5 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq5
  zify [show 1 ≤ q by omega, show 4 ≤ 4 * q by omega] at h4q
  nlinarith

private lemma qm1_sub1_q7_false {q vf : ℕ} (hq7 : 7 ≤ q) (hvf1 : 1 ≤ vf)
    (hvf_ub : 2 * vf + (q * (q - 1) - 1 + 4) ≤ 2 * (q * (q - 1) - 1) + 2 * q)
    (hvf_lb : (q + 1) * (q - 2) * (q - 3) ≤ (q - 1) * (vf - 1)) : False := by
  have hq7z : (7 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq7
  have h1 : 1 ≤ q * (q - 1) := by
    have : 1 ≤ q - 1 := by omega
    nlinarith
  zify [show 1 ≤ q by omega, show 2 ≤ q by omega, show 3 ≤ q by omega, h1, hvf1] at hvf_ub hvf_lb
  have hcomb : 2 * ((q : ℤ) + 1) * ((q : ℤ) - 2) * ((q : ℤ) - 3) ≤
      ((q : ℤ) - 1) * ((q : ℤ) * q + (q : ℤ) - 7) := by nlinarith
  have hdiff : 2 * ((q : ℤ) + 1) * ((q : ℤ) - 2) * ((q : ℤ) - 3) -
      ((q : ℤ) - 1) * ((q : ℤ) * q + (q : ℤ) - 7) =
      ((q : ℤ) - 7) * ((q : ℤ) * q - (q : ℤ) + 3) + 26 := by ring
  have hpos : (0 : ℤ) ≤ ((q : ℤ) - 7) * ((q : ℤ) * q - (q : ℤ) + 3) := by
    have h1 : (0 : ℤ) ≤ (q : ℤ) - 7 := by omega
    have h2 : (0 : ℤ) ≤ (q : ℤ) * q - (q : ℤ) + 3 := by nlinarith
    exact mul_nonneg h1 h2
  linarith

private lemma qm2_vf2_false {q : ℕ} (hq5 : 5 ≤ q)
    (hbad : (q - 3) + q * (q - 2) ≤ q * (q - 2) - 1) : False := by
  have hq5z : (5 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq5
  have h1 : 1 ≤ q * (q - 2) := by
    have : 1 ≤ q - 2 := by omega
    nlinarith
  zify [show 2 ≤ q by omega, show 3 ≤ q by omega, h1] at hbad
  nlinarith

private lemma qm2_dg_lt {q : ℕ} (hq6 : 6 ≤ q) :
    q + (q - 3) * (q - 1) < q * (q - 2) - 2 := by
  have hq6z : (6 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq6
  have h1 : 2 ≤ q * (q - 2) := by
    have : 2 ≤ q - 2 := by omega
    nlinarith
  zify [show 1 ≤ q by omega, show 2 ≤ q by omega, show 3 ≤ q by omega, h1]
  nlinarith

private lemma qm2_linp_false {q : ℕ} (hq5 : 5 ≤ q)
    (hbad : (q + 1) * (q - 2) ≤ q * (q - 2) - 1) : False := by
  have hq5z : (5 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq5
  have h1 : 1 ≤ q * (q - 2) := by
    have : 1 ≤ q - 2 := by omega
    nlinarith
  zify [show 2 ≤ q by omega, h1] at hbad
  nlinarith

/-- Helper: if `E0 ∪ (L3 \ S3)` has no block meeting `V_full`, then for any `u ∈ V_low`,
`dv E0 u + dv (L3 \ S3) u ≤ V_low.card - 1`. -/
private lemma dv_outside_S3_le_z_sub_one {n : ℕ} {L S3 E0 : Finset (Finset (Fin n))}
    {V_full : Finset (Fin n)}
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (_hS3L3 : S3 ⊆ L.filter fun a => 3 ≤ a.card)
    (hE0L2 : E0 ⊆ L.filter fun a => a.card = 2)
    (hmiss : ∀ x ∈ V_full, ∀ b ∈ E0 ∪ ((L.filter fun a => 3 ≤ a.card) \ S3), x ∉ b)
    {u : Fin n} (hu : u ∈ Finset.univ \ V_full) :
    (E0.filter (u ∈ ·)).card + (((L.filter fun a => 3 ≤ a.card) \ S3).filter (u ∈ ·)).card ≤
      (Finset.univ \ V_full).card - 1 := by
  let L3 := L.filter fun a => 3 ≤ a.card
  let V_low := Finset.univ \ V_full
  let T := E0 ∪ (L3 \ S3)
  have hTL : T ⊆ L := by
    intro b hb; rcases Finset.mem_union.mp hb with hb | hb
    · exact (Finset.mem_filter.mp (hE0L2 hb)).1
    · exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hb).1).1
  have hdisj : Disjoint E0 (L3 \ S3) := by
    rw [Finset.disjoint_left]
    intro b hbE hb3
    have h2 : b.card = 2 := (Finset.mem_filter.mp (hE0L2 hbE)).2
    have h3 : 3 ≤ b.card := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hb3).1).2
    omega
  have hTcard : (T.filter (u ∈ ·)).card = (E0.filter (u ∈ ·)).card + ((L3 \ S3).filter (u ∈ ·)).card := by
    rw [Finset.filter_union, Finset.card_union_of_disjoint (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  have hbud := point_lin_budget_in (V := V_low) hlin hTL hu
  have hge1 : (T.filter (u ∈ ·)).card ≤ ∑ a ∈ T.filter (u ∈ ·), ((a ∩ V_low).erase u).card := by
    calc (T.filter (u ∈ ·)).card = ∑ _a ∈ T.filter (u ∈ ·), 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one]
      _ ≤ ∑ a ∈ T.filter (u ∈ ·), ((a ∩ V_low).erase u).card := by
          refine Finset.sum_le_sum fun a ha => ?_
          have haT : a ∈ T := (Finset.mem_filter.mp ha).1
          have hua : u ∈ a := (Finset.mem_filter.mp ha).2
          have haV : a ⊆ V_low := fun y hy =>
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, fun hyf => hmiss y hyf a haT hy⟩
          rw [Finset.inter_eq_left.mpr haV, Finset.card_erase_of_mem hua]
          have h2 := hsize a (hTL haT)
          omega
  dsimp only [L3, V_low] at hTcard hbud hge1
  omega

/-- Shared `n = q^2` contradiction for both `|S3| = n + 2` (`k = 2`) and `|S3| = n + 3` (`k = 3`). -/
private lemma not_n_eq_qsq {n q k : ℕ} {L S3 E0 : Finset (Finset (Fin n))}
    (hq4 : 4 ≤ q) (hk2 : 2 ≤ k) (hnq : n = q * q)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hS3L3 : S3 ⊆ L.filter fun a => 3 ≤ a.card)
    (hS3c : S3.card = n + k)
    (hS3dg : ∀ a ∈ S3, n ≤ ((S3.erase a).filter fun b => (a ∩ b).Nonempty).card)
    (hmax : ∀ x : Fin n, (S3.filter (x ∈ ·)).card ≤ q + 1)
    (hE0L2 : E0 ⊆ L.filter fun a => a.card = 2)
    (hE0ne : E0.Nonempty)
    (hE0dg : ∀ e ∈ E0, ∀ u ∈ e, ∀ v ∈ e, u ≠ v →
      n + 2 ≤ (E0.filter (u ∈ ·)).card + (E0.filter (v ∈ ·)).card +
        ((L.filter fun a => 3 ≤ a.card).filter (u ∈ ·)).card +
        ((L.filter fun a => 3 ≤ a.card).filter (v ∈ ·)).card) :
    False := by
  let L3 := L.filter fun a => 3 ≤ a.card
  have hS3L : S3 ⊆ L := fun a ha => (Finset.mem_filter.mp (hS3L3 ha)).1
  have hE0L : E0 ⊆ L := fun e he => (Finset.mem_filter.mp (hE0L2 he)).1
  have hge_q : ∀ a ∈ S3, q ≤ a.card := fun a ha => by
    have hm := mul_q_ge_n hlin hS3L hmax ha (hS3dg a ha)
    rw [Nat.add_sub_cancel] at hm
    nlinarith
  let V_full := Finset.univ.filter fun x : Fin n => (S3.filter (x ∈ ·)).card = q + 1
  let V_low := Finset.univ \ V_full
  have hVpart : V_full.card + V_low.card = n := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ V_full)
    rw [Finset.card_univ, Fintype.card_fin] at h1
    dsimp only [V_low]; omega
  have hsat : ∀ x ∈ V_full, ∀ b ∈ E0 ∪ (L3 \ S3), x ∉ b := by
    intro x hxV b hb hxmem
    have hxdeg : (S3.filter (x ∈ ·)).card = q + 1 := (Finset.mem_filter.mp hxV).2
    have hbL : b ∈ L := by
      rcases Finset.mem_union.mp hb with hb | hb
      · exact hE0L hb
      · exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hb).1).1
    have hbS3 : b ∉ S3 := by
      rcases Finset.mem_union.mp hb with hb | hb
      · intro hS
        have h2 : b.card = 2 := (Finset.mem_filter.mp (hE0L2 hb)).2
        have h3 : 3 ≤ b.card := (Finset.mem_filter.mp (hS3L3 hS)).2
        omega
      · exact (Finset.mem_sdiff.mp hb).2
    have hbud := point_lin_budget hlin (Finset.insert_subset_iff.mpr ⟨hbL, hS3L⟩) x
    have hfe : (insert b S3).filter (x ∈ ·) = insert b (S3.filter (x ∈ ·)) := by
      ext c; simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hc, hxc⟩; exact Or.inl rfl; exact Or.inr ⟨hc, hxc⟩
      · rintro (rfl | ⟨hc, hxc⟩); exact ⟨Or.inl rfl, hxmem⟩; exact ⟨Or.inr hc, hxc⟩
    rw [hfe, Finset.sum_insert (fun h => hbS3 (Finset.mem_filter.mp h).1)] at hbud
    have hS3sum : (q + 1) * (q - 1) ≤ ∑ a ∈ S3.filter (x ∈ ·), (a.card - 1) := by
      calc (q + 1) * (q - 1) = (S3.filter (x ∈ ·)).card * (q - 1) := by rw [hxdeg]
        _ = ∑ _a ∈ S3.filter (x ∈ ·), (q - 1) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ a ∈ S3.filter (x ∈ ·), (a.card - 1) :=
          Finset.sum_le_sum fun a ha => Nat.sub_le_sub_right (hge_q a (Finset.mem_filter.mp ha).1) 1
    have hb2 := hsize b hbL
    have hmul : (q + 1) * (q - 1) + 1 = q * q := by
      have : (q + 1) * (q - 1) + 1 = (q + 1) * (q - 1) + 1 := rfl
      zify [show 1 ≤ q by omega]; ring
    omega
  -- Pick e ∈ E0, u ≠ v in e
  obtain ⟨e, heE0⟩ := hE0ne
  have he2 : e.card = 2 := (Finset.mem_filter.mp (hE0L2 heE0)).2
  obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp he2
  have huV : u ∈ V_low := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, fun h => hsat u h {u, v} (Finset.mem_union_left _ heE0) (Finset.mem_insert_self u {v})⟩
  have hvV : v ∈ V_low := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun h => hsat v h {u, v} (Finset.mem_union_left _ heE0) (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))⟩
  have hdu_out := dv_outside_S3_le_z_sub_one hsize hlin hS3L3 hE0L2 hsat huV
  have hdv_out := dv_outside_S3_le_z_sub_one hsize hlin hS3L3 hE0L2 hsat hvV
  have hdu_s3 : (S3.filter (u ∈ ·)).card ≤ q := by
    have h1 := hmax u
    have h2 : (S3.filter (u ∈ ·)).card ≠ q + 1 := fun h => (Finset.mem_sdiff.mp huV).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ u, h⟩)
    omega
  have hdv_s3 : (S3.filter (v ∈ ·)).card ≤ q := by
    have h1 := hmax v
    have h2 : (S3.filter (v ∈ ·)).card ≠ q + 1 := fun h => (Finset.mem_sdiff.mp hvV).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩)
    omega
  have hL3split : ∀ x : Fin n, (L3.filter (x ∈ ·)).card = (S3.filter (x ∈ ·)).card + ((L3 \ S3).filter (x ∈ ·)).card := fun x => by
    have h1 : L3 = S3 ∪ (L3 \ S3) := (Finset.union_sdiff_of_subset hS3L3).symm
    conv_lhs => rw [h1, Finset.filter_union]
    exact Finset.card_union_of_disjoint (Finset.disjoint_sdiff.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  have hed := hE0dg {u, v} heE0 u (Finset.mem_insert_self u {v}) v (Finset.mem_insert_of_mem (Finset.mem_singleton_self v)) huv
  have hduL3 := hL3split u
  have hdvL3 := hL3split v
  dsimp only [L3, V_low] at hduL3 hdvL3 hVpart huV hvV
  have hzl : 1 ≤ (Finset.univ \ V_full).card := Finset.card_pos.mpr ⟨u, huV⟩
  have hvf_le : 2 * V_full.card ≤ q * q + 2 * q - 4 := by
    have h1 : 4 ≤ q * q + 2 * q := by nlinarith
    omega
  -- Size-q blocks Q_blk
  let Q_blk := S3.filter fun a => a.card = q
  let B_blk := S3.filter fun a => ¬ a.card = q
  have hQB : Q_blk.card + B_blk.card = S3.card := by
    simpa only [Q_blk, B_blk] using card_filter_add_not S3 (fun a => a.card = q)
  have hQsub : ∀ a ∈ Q_blk, a ⊆ V_full := by
    intro a ha x hxa
    rw [Finset.mem_filter] at ha
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, ?_⟩
    by_contra hne
    have hxle : (S3.filter (x ∈ ·)).card - 1 ≤ q - 1 := by have := hmax x; omega
    have hdg := hS3dg a ha.1
    rw [dg_eq_sum_deg_sub_one hlin hS3L ha.1, ← Finset.add_sum_erase _ _ hxa] at hdg
    have hrest : ∑ y ∈ a.erase x, ((S3.filter (y ∈ ·)).card - 1) ≤ (q - 1) * q := by
      calc ∑ y ∈ a.erase x, ((S3.filter (y ∈ ·)).card - 1)
          ≤ ∑ _y ∈ a.erase x, q := Finset.sum_le_sum fun y _ => by have := hmax y; omega
        _ = (a.erase x).card * q := by rw [Finset.sum_const, smul_eq_mul]
        _ = (q - 1) * q := by rw [Finset.card_erase_of_mem hxa, ha.2]
    have hq2 : (q - 1) + (q - 1) * q + 1 = q * q := by
      zify [show 1 ≤ q by omega]; ring
    omega
  have hpair_all := pair_budget_sub hlin hS3L
  have hS3_split : ∑ a ∈ S3, a.card * (a.card - 1) =
      (∑ a ∈ Q_blk, a.card * (a.card - 1)) + (∑ a ∈ B_blk, a.card * (a.card - 1)) :=
    (Finset.sum_filter_add_sum_filter_not S3 (fun a => a.card = q) _).symm
  have hsumQ : ∑ a ∈ Q_blk, a.card * (a.card - 1) = Q_blk.card * (q * (q - 1)) := by
    calc ∑ a ∈ Q_blk, a.card * (a.card - 1)
        = ∑ _a ∈ Q_blk, q * (q - 1) := Finset.sum_congr rfl fun a ha => by rw [(Finset.mem_filter.mp ha).2]
      _ = Q_blk.card * (q * (q - 1)) := by rw [Finset.sum_const, smul_eq_mul]
  have hsumB : B_blk.card * ((q + 1) * q) ≤ ∑ a ∈ B_blk, a.card * (a.card - 1) := by
    calc B_blk.card * ((q + 1) * q) = ∑ _a ∈ B_blk, (q + 1) * q := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ a ∈ B_blk, a.card * (a.card - 1) := Finset.sum_le_sum fun a ha => by
          have h1 := hge_q a (Finset.mem_filter.mp ha).1
          have h2 : a.card ≠ q := (Finset.mem_filter.mp ha).2
          exact Nat.mul_le_mul (by omega) (by omega)
  have htot : Q_blk.card * (q * (q - 1)) + B_blk.card * ((q + 1) * q) ≤ q * q * (q * q - 1) := by
    have h1 : Q_blk.card * (q * (q - 1)) + B_blk.card * ((q + 1) * q) ≤ n * (n - 1) := by omega
    calc Q_blk.card * (q * (q - 1)) + B_blk.card * ((q + 1) * q) ≤ n * (n - 1) := h1
      _ = q * q * (q * q - 1) := by rw [hnq]
  have hs_lb : q * q + 3 * q + 2 ≤ 2 * Q_blk.card :=
    qsq_s_lb hq4 hk2 (by omega) htot
  have hpair_vf := pair_budget_in_sub (T := Q_blk) (V := V_full) hlin (fun a ha => hS3L (Finset.mem_filter.mp ha).1)
  have hQ_vf : Q_blk.card * (q * (q - 1)) ≤ V_full.card * (V_full.card - 1) := by
    have heq : ∑ a ∈ Q_blk, (a ∩ V_full).card * ((a ∩ V_full).card - 1) = Q_blk.card * (q * (q - 1)) := by
      calc ∑ a ∈ Q_blk, (a ∩ V_full).card * ((a ∩ V_full).card - 1)
          = ∑ _a ∈ Q_blk, q * (q - 1) := Finset.sum_congr rfl fun a ha => by
              rw [Finset.inter_eq_left.mpr (hQsub a ha), (Finset.mem_filter.mp ha).2]
        _ = Q_blk.card * (q * (q - 1)) := by rw [Finset.sum_const, smul_eq_mul]
    omega
  exact qsq_arith_false hq4 hvf_le hs_lb hQ_vf

/-- Complete unconditional closure of `SibS3_n2` (`|S3| = n + 2`) for all `n ≥ 13`. -/
theorem not_sib_n2 {n : ℕ} {L S3 E0 : Finset (Finset (Fin n))}
    (hn13 : 13 ≤ n)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hS3L3 : S3 ⊆ L.filter fun a => 3 ≤ a.card)
    (hS3c : S3.card = n + 2)
    (hS3dg : ∀ a ∈ S3, n ≤ ((S3.erase a).filter fun b => (a ∩ b).Nonempty).card)
    (hE0L2 : E0 ⊆ L.filter fun a => a.card = 2)
    (hE0ne : E0.Nonempty)
    (hE0dg : ∀ e ∈ E0, ∀ u ∈ e, ∀ v ∈ e, u ≠ v →
      n + 2 ≤ (E0.filter (u ∈ ·)).card + (E0.filter (v ∈ ·)).card +
        ((L.filter fun a => 3 ≤ a.card).filter (u ∈ ·)).card +
        ((L.filter fun a => 3 ≤ a.card).filter (v ∈ ·)).card) :
    False := by
  have hS3L : S3 ⊆ L := fun a ha => (Finset.mem_filter.mp (hS3L3 ha)).1
  obtain ⟨p, hmax⟩ := exists_max_deg (by omega : 1 ≤ n) S3
  set d := (S3.filter (p ∈ ·)).card with hd_def
  have h2d : 2 * d + 1 ≤ n := by
    have hbud := point_lin_budget hlin hS3L p
    have h2 : 2 * d ≤ ∑ a ∈ S3.filter (p ∈ ·), (a.card - 1) := by
      calc 2 * d = d * 2 := by ring
        _ = ∑ _a ∈ S3.filter (p ∈ ·), 2 := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ a ∈ S3.filter (p ∈ ·), (a.card - 1) := Finset.sum_le_sum fun a ha => by
            have h3 := (Finset.mem_filter.mp (hS3L3 (Finset.mem_filter.mp ha).1)).2; omega
    omega
  have hreg1 : n ≤ (d - 1) * (d - 1) := by
    by_contra hgt; push Not at hgt
    have hge_d : ∀ a ∈ S3, d ≤ a.card := fun a ha => by
      have hm := mul_q_ge_n hlin hS3L hmax ha (hS3dg a ha)
      by_contra hlt; push Not at hlt
      have : a.card * (d - 1) ≤ (d - 1) * (d - 1) := Nat.mul_le_mul_right (d - 1) (by omega)
      omega
    have hpair := pair_budget_sub hlin hS3L
    have hlb : (n + 2) * n ≤ ∑ a ∈ S3, a.card * (a.card - 1) := by
      calc (n + 2) * n = S3.card * n := by rw [hS3c]
        _ = ∑ _a ∈ S3, n := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ a ∈ S3, a.card * (a.card - 1) := Finset.sum_le_sum fun a ha => by
            have hm := mul_q_ge_n hlin hS3L hmax ha (hS3dg a ha)
            have hd' := hge_d a ha
            exact le_trans hm (Nat.mul_le_mul_left a.card (by omega))
    exact reg1_arith_false (by omega) (by omega : 1 ≤ 2) (le_trans hlb hpair)
  set q := d - 1 with hq_def
  have hq4 : 4 ≤ q := by nlinarith
  have hd_eq : d = q + 1 := by omega
  by_cases hnq : n = q * q
  · exact not_n_eq_qsq hq4 (le_refl 2) hnq hsize hlin hS3L3 hS3c hS3dg (by rw [← hd_eq]; exact hmax) hE0L2 hE0ne hE0dg
  · by_cases hhi : q * (q - 1) < n
    · have hge_q : ∀ a ∈ S3, q ≤ a.card := fun a ha => by
        have hm := mul_q_ge_n hlin hS3L hmax ha (hS3dg a ha)
        by_contra hlt; push Not at hlt
        have : a.card * q ≤ (q - 1) * q := Nat.mul_le_mul_right q (by omega)
        nlinarith
      have hbud := point_lin_budget hlin hS3L p
      have hlb : (q + 1) * (q - 1) ≤ ∑ a ∈ S3.filter (p ∈ ·), (a.card - 1) := by
        calc (q + 1) * (q - 1) = d * (q - 1) := by rw [hd_eq]
          _ = ∑ _a ∈ S3.filter (p ∈ ·), (q - 1) := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ a ∈ S3.filter (p ∈ ·), (a.card - 1) :=
            Finset.sum_le_sum fun a ha => Nat.sub_le_sub_right (hge_q a (Finset.mem_filter.mp ha).1) 1
      have hmul : (q + 1) * (q - 1) + 1 = q * q := by
        zify [show 1 ≤ q by omega]; ring
      omega
    · push Not at hhi
      let Pin := S3.filter (p ∈ ·)
      let Pout := S3.filter (p ∉ ·)
      have hpart : Pin.card + Pout.card = S3.card := by
        simpa only [Pin, Pout] using card_filter_add_not S3 (fun x => p ∈ x)
      have hPin_c : Pin.card = d := rfl
      have hPout_card : Pout.card = n + 1 - q := by omega
      have hpair := pair_budget_sub hlin hS3L
      have hsplit : ∑ a ∈ S3, a.card * (a.card - 1) =
          (∑ a ∈ Pin, a.card * (a.card - 1)) + (∑ a ∈ Pout, a.card * (a.card - 1)) :=
        (Finset.sum_filter_add_sum_filter_not S3 (p ∈ ·) _).symm
      have hsum_out : Pout.card * (q * (q - 1)) ≤ ∑ a ∈ Pout, a.card * (a.card - 1) := by
        calc Pout.card * (q * (q - 1)) = ∑ _a ∈ Pout, q * (q - 1) := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ a ∈ Pout, a.card * (a.card - 1) := Finset.sum_le_sum fun a ha => by
              have h1 := card_ge_of_miss hlin hS3L (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2
                (r := 1) (by have := hS3dg a (Finset.mem_filter.mp ha).1; omega)
              have hqle : q ≤ a.card := by omega
              exact Nat.mul_le_mul hqle (Nat.sub_le_sub_right hqle 1)
      have hsum_in : d * (n * (n - q)) ≤ q * q * ∑ a ∈ Pin, a.card * (a.card - 1) := by
        rw [Finset.mul_sum]
        calc d * (n * (n - q)) = ∑ _a ∈ Pin, n * (n - q) := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ a ∈ Pin, q * q * (a.card * (a.card - 1)) := Finset.sum_le_sum fun a ha =>
              mul_sq_ge_pair (mul_q_ge_n hlin hS3L hmax (Finset.mem_filter.mp ha).1
                (hS3dg a (Finset.mem_filter.mp ha).1)) (by omega)
      have hcap : q * q * (n + 1 - q) * (q * (q - 1)) + (q + 1) * (n * (n - q)) ≤ q * q * (n * (n - 1)) := by
        have h1 : q * q * (∑ a ∈ Pin, a.card * (a.card - 1)) + q * q * (∑ a ∈ Pout, a.card * (a.card - 1)) ≤
            q * q * (n * (n - 1)) := by
          rw [← Nat.mul_add, ← hsplit]; exact Nat.mul_le_mul_left (q * q) hpair
        have h2 : q * q * (Pout.card * (q * (q - 1))) ≤ q * q * ∑ a ∈ Pout, a.card * (a.card - 1) :=
          Nat.mul_le_mul_left (q * q) hsum_out
        rw [hPout_card] at h2; rw [hd_eq] at hsum_in
        nlinarith
      exact sib2_case3_false hq4 (by omega) hhi hcap

/-- Helper for `SibS3_n3`, `n = q * (q - 1)`. -/
private lemma sib3_q_qm1_false {n q : ℕ} {L S3 E0 : Finset (Finset (Fin n))}
    (hq5 : 5 ≤ q) (hnq : n = q * (q - 1))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hS3L3 : S3 ⊆ L.filter fun a => 3 ≤ a.card)
    (hS3c : S3.card = n + 3)
    (hS3dg : ∀ a ∈ S3, n ≤ ((S3.erase a).filter fun b => (a ∩ b).Nonempty).card)
    (p : Fin n) (hpdeg : (S3.filter (p ∈ ·)).card = q + 1)
    (hmax : ∀ x : Fin n, (S3.filter (x ∈ ·)).card ≤ q + 1)
    (hE0L2 : E0 ⊆ L.filter fun a => a.card = 2)
    (hE0ne : E0.Nonempty)
    (hE0dg : ∀ e ∈ E0, ∀ u ∈ e, ∀ v ∈ e, u ≠ v →
      n + 2 ≤ (E0.filter (u ∈ ·)).card + (E0.filter (v ∈ ·)).card +
        ((L.filter fun a => 3 ≤ a.card).filter (u ∈ ·)).card +
        ((L.filter fun a => 3 ≤ a.card).filter (v ∈ ·)).card) :
    False := by
  let L3 := L.filter fun a => 3 ≤ a.card
  have hS3L : S3 ⊆ L := fun a ha => (Finset.mem_filter.mp (hS3L3 ha)).1
  have hE0L : E0 ⊆ L := fun e he => (Finset.mem_filter.mp (hE0L2 he)).1
  have hge_qm1 : ∀ a ∈ S3, q - 1 ≤ a.card := fun a ha => by
    have hm := mul_q_ge_n hlin hS3L hmax ha (hS3dg a ha)
    rw [Nat.add_sub_cancel] at hm
    by_contra hlt; push Not at hlt
    have : a.card * q ≤ (q - 2) * q := Nat.mul_le_mul_right q (by omega)
    have hqq : (q - 2) * q < q * (q - 1) := by
      zify [show 1 ≤ q by omega, show 2 ≤ q by omega]; nlinarith
    omega
  let V_full := Finset.univ.filter fun x : Fin n => (S3.filter (x ∈ ·)).card = q + 1
  let V_low := Finset.univ \ V_full
  have hVpart : V_full.card + V_low.card = n := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ V_full)
    rw [Finset.card_univ, Fintype.card_fin] at h1
    dsimp only [V_low]; omega
  have hpvf : p ∈ V_full := Finset.mem_filter.mpr ⟨Finset.mem_univ p, hpdeg⟩
  have hvf_pos : 1 ≤ V_full.card := Finset.card_pos.mpr ⟨p, hpvf⟩
  have hbase : (q + 1) * (q - 2) + 2 = n := by
    have h1 : (q + 1) * (q - 2) + 2 = q * (q - 1) := by
      zify [show 1 ≤ q by omega, show 2 ≤ q by omega]; ring
    omega
  let Sm := S3.filter fun a => a.card = q - 1
  have hSm_sub : ∀ a ∈ Sm, a ⊆ V_full := by
    intro a ha x hxa
    rw [Finset.mem_filter] at ha
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, ?_⟩
    by_contra hne
    have hxle : (S3.filter (x ∈ ·)).card - 1 ≤ q - 1 := by have := hmax x; omega
    have hdg := hS3dg a ha.1
    rw [dg_eq_sum_deg_sub_one hlin hS3L ha.1, ← Finset.add_sum_erase _ _ hxa] at hdg
    have hrest : ∑ y ∈ a.erase x, ((S3.filter (y ∈ ·)).card - 1) ≤ (q - 2) * q := by
      calc ∑ y ∈ a.erase x, ((S3.filter (y ∈ ·)).card - 1)
          ≤ ∑ _y ∈ a.erase x, q := Finset.sum_le_sum fun y _ => by have := hmax y; omega
        _ = (a.erase x).card * q := by rw [Finset.sum_const, smul_eq_mul]
        _ = (q - 2) * q := by rw [Finset.card_erase_of_mem hxa, ha.2, show q - 1 - 1 = q - 2 by omega]
    have hlt : (q - 1) + (q - 2) * q < q * (q - 1) := by
      zify [show 1 ≤ q by omega, show 2 ≤ q by omega]; nlinarith
    omega
  have hv_excess : ∀ x ∈ V_full, ∑ a ∈ S3.filter (x ∈ ·), (a.card - (q - 1)) ≤ 1 := fun x hx => by
    have hxdeg : (S3.filter (x ∈ ·)).card = q + 1 := (Finset.mem_filter.mp hx).2
    have hbud := point_lin_budget hlin hS3L x
    have hsum : ∑ a ∈ S3.filter (x ∈ ·), (a.card - 1) =
        ∑ a ∈ S3.filter (x ∈ ·), ((a.card - (q - 1)) + (q - 2)) := by
      refine Finset.sum_congr rfl fun a ha => ?_
      have := hge_qm1 a (Finset.mem_filter.mp ha).1; omega
    rw [hsum, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, hxdeg] at hbud
    omega
  have hno_big : ∀ x ∈ V_full, ∀ a ∈ S3, q + 1 ≤ a.card → x ∉ a := by
    intro x hx a ha hbig hxa
    have hex := hv_excess x hx
    have hmem : a ∈ S3.filter (x ∈ ·) := Finset.mem_filter.mpr ⟨ha, hxa⟩
    have h1 := Finset.single_le_sum (s := S3.filter (x ∈ ·)) (f := fun b => b.card - (q - 1))
      (fun _ _ => Nat.zero_le _) hmem
    omega
  have hle1_q : ∀ x ∈ V_full, ((S3.filter fun a => a.card = q).filter (x ∈ ·)).card ≤ 1 := by
    intro x hx
    have hex := hv_excess x hx
    calc ((S3.filter fun a => a.card = q).filter (x ∈ ·)).card
        = ∑ _a ∈ (S3.filter fun a => a.card = q).filter (x ∈ ·), 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one]
      _ = ∑ a ∈ (S3.filter fun a => a.card = q).filter (x ∈ ·), (a.card - (q - 1)) := by
          refine Finset.sum_congr rfl fun a ha => ?_
          have hq := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2; omega
      _ ≤ ∑ a ∈ S3.filter (x ∈ ·), (a.card - (q - 1)) := by
          refine Finset.sum_le_sum_of_subset fun a ha => ?_
          rw [Finset.mem_filter] at ha ⊢
          exact ⟨(Finset.mem_filter.mp ha.1).1, ha.2⟩
      _ ≤ 1 := hex
  have hge_q_sm : ∀ x ∈ V_full, q ≤ (Sm.filter (x ∈ ·)).card := by
    intro x hx
    have hxdeg : (S3.filter (x ∈ ·)).card = q + 1 := (Finset.mem_filter.mp hx).2
    have h1 : (S3.filter (x ∈ ·)).card = (Sm.filter (x ∈ ·)).card +
        ((S3.filter fun a => a.card = q).filter (x ∈ ·)).card := by
      have hdisj : Disjoint (Sm.filter (x ∈ ·)) ((S3.filter fun a => a.card = q).filter (x ∈ ·)) := by
        rw [Finset.disjoint_left]
        intro a ha1 ha2
        have c1 := (Finset.mem_filter.mp (Finset.mem_filter.mp ha1).1).2
        have c2 := (Finset.mem_filter.mp (Finset.mem_filter.mp ha2).1).2
        omega
      rw [← Finset.card_union_of_disjoint hdisj]
      congr 1; ext a; simp only [Sm, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro ⟨haS, hxa⟩
        have h1 := hge_qm1 a haS
        have h2 : a.card < q + 1 := by by_contra h; push Not at h; exact hno_big x hx a haS h hxa
        by_cases hc : a.card = q - 1
        · exact Or.inl ⟨⟨haS, hc⟩, hxa⟩
        · exact Or.inr ⟨⟨haS, by omega⟩, hxa⟩
      · rintro (⟨⟨haS, _⟩, hxa⟩ | ⟨⟨haS, _⟩, hxa⟩) <;> exact ⟨haS, hxa⟩
    have h2 := hle1_q x hx
    omega
  have hinc_sm : V_full.card * q ≤ Sm.card * (q - 1) := by
    have h1 := inc_sum_in_sub Sm V_full
    have hlhs : ∑ a ∈ Sm, (a ∩ V_full).card = Sm.card * (q - 1) := by
      calc ∑ a ∈ Sm, (a ∩ V_full).card
          = ∑ _a ∈ Sm, (q - 1) := Finset.sum_congr rfl fun a ha => by
              rw [Finset.inter_eq_left.mpr (hSm_sub a ha), (Finset.mem_filter.mp ha).2]
        _ = Sm.card * (q - 1) := by rw [Finset.sum_const, smul_eq_mul]
    have hrhs : V_full.card * q ≤ ∑ x ∈ V_full, (Sm.filter (x ∈ ·)).card := by
      calc V_full.card * q = ∑ _x ∈ V_full, q := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ x ∈ V_full, (Sm.filter (x ∈ ·)).card := Finset.sum_le_sum fun x hx => hge_q_sm x hx
    omega
  have hpair_sm : Sm.card * ((q - 1) * (q - 2)) ≤ V_full.card * (V_full.card - 1) := by
    have h := pair_budget_in_sub (T := Sm) (V := V_full) hlin (fun a ha => hS3L (Finset.mem_filter.mp ha).1)
    have heq : ∑ a ∈ Sm, (a ∩ V_full).card * ((a ∩ V_full).card - 1) = Sm.card * ((q - 1) * (q - 2)) := by
      calc ∑ a ∈ Sm, (a ∩ V_full).card * ((a ∩ V_full).card - 1)
          = ∑ _a ∈ Sm, (q - 1) * (q - 2) := Finset.sum_congr rfl fun a ha => by
              rw [Finset.inter_eq_left.mpr (hSm_sub a ha), (Finset.mem_filter.mp ha).2, show q - 1 - 1 = q - 2 by omega]
        _ = Sm.card * ((q - 1) * (q - 2)) := by rw [Finset.sum_const, smul_eq_mul]
    omega
  have hz_le : V_low.card ≤ q - 1 := by
    have h1 : V_full.card * (q * (q - 2)) ≤ V_full.card * (V_full.card - 1) := by
      calc V_full.card * (q * (q - 2)) = (V_full.card * q) * (q - 2) := by ring
        _ ≤ (Sm.card * (q - 1)) * (q - 2) := Nat.mul_le_mul_right (q - 2) hinc_sm
        _ = Sm.card * ((q - 1) * (q - 2)) := by ring
        _ ≤ V_full.card * (V_full.card - 1) := hpair_sm
    have h2 : q * (q - 2) ≤ V_full.card - 1 := Nat.le_of_mul_le_mul_left h1 (by omega)
    have hq_id : q * (q - 2) + 1 + (q - 1) = q * (q - 1) := by
      zify [show 1 ≤ q by omega, show 2 ≤ q by omega]; ring
    omega
  by_cases hz1 : V_low.card ≤ 1
  · let Sq := S3.filter fun a => a.card = q
    have hno_qp1 : ∀ a ∈ S3, a.card ≤ q := fun a ha => by
      by_contra hgt; push Not at hgt
      have hsub : a ⊆ V_low := fun x hx =>
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, fun hxf => hno_big x hxf a ha hgt hx⟩
      have := Finset.card_le_card hsub
      omega
    have ht_le : Sq.card ≤ q := by
      have h1 := inc_sum_in_sub Sq V_full
      have hlhs : Sq.card * (q - 1) ≤ ∑ a ∈ Sq, (a ∩ V_full).card := by
        calc Sq.card * (q - 1) = ∑ _a ∈ Sq, (q - 1) := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ a ∈ Sq, (a ∩ V_full).card := Finset.sum_le_sum fun a ha => by
              have hq_a : a.card = q := (Finset.mem_filter.mp ha).2
              have hpart_a : (a ∩ V_full).card + (a \ V_full).card = a.card := Finset.card_inter_add_card_sdiff a V_full
              have hsdiff : (a \ V_full).card ≤ V_low.card := Finset.card_le_card fun x hx =>
                Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, (Finset.mem_sdiff.mp hx).2⟩
              omega
      have hrhs : ∑ x ∈ V_full, (Sq.filter (x ∈ ·)).card ≤ V_full.card := by
        calc ∑ x ∈ V_full, (Sq.filter (x ∈ ·)).card
            ≤ ∑ _x ∈ V_full, 1 := Finset.sum_le_sum fun x hx => hle1_q x hx
          _ = V_full.card := by rw [Finset.sum_const, smul_eq_mul, mul_one]
      have hmul : Sq.card * (q - 1) ≤ q * (q - 1) := by omega
      exact Nat.le_of_mul_le_mul_right hmul (by omega)
    have hinc_all := inc_sum_eq S3
    have hlo_inc : (n - 1) * (q + 1) ≤ ∑ x : Fin n, (S3.filter (x ∈ ·)).card := by
      calc (n - 1) * (q + 1) ≤ V_full.card * (q + 1) := Nat.mul_le_mul_right (q + 1) (by omega)
        _ = ∑ _x ∈ V_full, (q + 1) := by rw [Finset.sum_const, smul_eq_mul]
        _ = ∑ x ∈ V_full, (S3.filter (x ∈ ·)).card :=
            Finset.sum_congr rfl fun x hx => (Finset.mem_filter.mp hx).2.symm
        _ ≤ ∑ x : Fin n, (S3.filter (x ∈ ·)).card :=
            Finset.sum_le_sum_of_subset (Finset.subset_univ V_full)
    have hhi_inc : ∑ a ∈ S3, a.card ≤ (n + 3) * (q - 1) + Sq.card := by
      have hdisj : Disjoint Sm Sq := by
        rw [Finset.disjoint_left]; intro a h1 h2
        have c1 := (Finset.mem_filter.mp h1).2; have c2 := (Finset.mem_filter.mp h2).2; omega
      have hunion : Sm ∪ Sq = S3 := by
        ext a; simp only [Sm, Sq, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨ha, _⟩ | ⟨ha, _⟩) <;> exact ha
        · intro ha
          have h1 := hge_qm1 a ha; have h2 := hno_qp1 a ha
          by_cases hc : a.card = q - 1
          · exact Or.inl ⟨ha, hc⟩
          · exact Or.inr ⟨ha, by omega⟩
      have hpart : S3.card = Sm.card + Sq.card := by rw [← hunion, Finset.card_union_of_disjoint hdisj]
      have hsum : ∑ a ∈ S3, a.card = (∑ a ∈ Sm, a.card) + (∑ a ∈ Sq, a.card) := by
        rw [← hunion, Finset.sum_union hdisj]
      have hs1 : ∑ a ∈ Sm, a.card = Sm.card * (q - 1) := by
        calc ∑ a ∈ Sm, a.card = ∑ _a ∈ Sm, (q - 1) := Finset.sum_congr rfl fun a ha => (Finset.mem_filter.mp ha).2
          _ = Sm.card * (q - 1) := by rw [Finset.sum_const, smul_eq_mul]
      have hs2 : ∑ a ∈ Sq, a.card = Sq.card * q := by
        calc ∑ a ∈ Sq, a.card = ∑ _a ∈ Sq, q := Finset.sum_congr rfl fun a ha => (Finset.mem_filter.mp ha).2
          _ = Sq.card * q := by rw [Finset.sum_const, smul_eq_mul]
      have hcalc : Sm.card * (q - 1) + Sq.card * q = (Sm.card + Sq.card) * (q - 1) + Sq.card := by
        calc Sm.card * (q - 1) + Sq.card * q
            = Sm.card * (q - 1) + Sq.card * ((q - 1) + 1) := by rw [show (q - 1) + 1 = q by omega]
          _ = (Sm.card + Sq.card) * (q - 1) + Sq.card := by ring
      rw [hsum, hs1, hs2, hcalc, ← hpart, hS3c]
    have hcontra : (n - 1) * (q + 1) ≤ (n + 3) * (q - 1) + q := by omega
    rw [hnq] at hcontra
    exact qm1_inc_false hq5 hcontra
  · push Not at hz1
    have hmiss : ∀ x ∈ V_full, ∀ b ∈ E0 ∪ (L3 \ S3), x ∉ b := by
      intro x hx b hb hxb
      have hxdeg : (S3.filter (x ∈ ·)).card = q + 1 := (Finset.mem_filter.mp hx).2
      have hbL : b ∈ L := by
        rcases Finset.mem_union.mp hb with hb | hb
        · exact hE0L hb
        · exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hb).1).1
      have hbS3 : b ∉ S3 := by
        rcases Finset.mem_union.mp hb with hb | hb
        · intro hS; have h2 := (Finset.mem_filter.mp (hE0L2 hb)).2
          have h3 := (Finset.mem_filter.mp (hS3L3 hS)).2; omega
        · exact (Finset.mem_sdiff.mp hb).2
      have hbud := point_lin_budget hlin (Finset.insert_subset_iff.mpr ⟨hbL, hS3L⟩) x
      have hfe : (insert b S3).filter (x ∈ ·) = insert b (S3.filter (x ∈ ·)) := by
        ext c; simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hc, hxc⟩; exact Or.inl rfl; exact Or.inr ⟨hc, hxc⟩
        · rintro (rfl | ⟨hc, hxc⟩); exact ⟨Or.inl rfl, hxb⟩; exact ⟨Or.inr hc, hxc⟩
      rw [hfe, Finset.sum_insert (fun h => hbS3 (Finset.mem_filter.mp h).1)] at hbud
      have hS3sum : ∑ a ∈ S3.filter (x ∈ ·), (a.card - 1) =
          (∑ a ∈ S3.filter (x ∈ ·), (a.card - (q - 1))) + (q + 1) * (q - 2) := by
        have h1 : ∑ a ∈ S3.filter (x ∈ ·), (a.card - 1) =
            ∑ a ∈ S3.filter (x ∈ ·), ((a.card - (q - 1)) + (q - 2)) :=
          Finset.sum_congr rfl fun a ha => by have := hge_qm1 a (Finset.mem_filter.mp ha).1; omega
        rw [h1, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, hxdeg]
      have hb2 := hsize b hbL
      have hall_sm : ∀ a ∈ S3.filter (x ∈ ·), a.card = q - 1 := by
        intro a ha
        have h1 := Finset.single_le_sum (f := fun c => c.card - (q - 1)) (fun _ _ => Nat.zero_le _) ha
        have h2 := hge_qm1 a (Finset.mem_filter.mp ha).1
        omega
      have hvf_lb : (q + 1) * (q - 2) ≤ V_full.card - 1 := by
        have hsub_vf := point_lin_budget_in (V := V_full) hlin hS3L hx
        have heq : ∑ a ∈ S3.filter (x ∈ ·), ((a ∩ V_full).erase x).card = (q + 1) * (q - 2) := by
          calc ∑ a ∈ S3.filter (x ∈ ·), ((a ∩ V_full).erase x).card
              = ∑ _a ∈ S3.filter (x ∈ ·), (q - 2) := Finset.sum_congr rfl fun a ha => by
                  have hsm : a ∈ Sm := Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha).1, hall_sm a ha⟩
                  rw [Finset.inter_eq_left.mpr (hSm_sub a hsm), Finset.card_erase_of_mem (Finset.mem_filter.mp ha).2, hall_sm a ha]
                  omega
            _ = (q + 1) * (q - 2) := by rw [Finset.sum_const, smul_eq_mul, hxdeg]
        omega
      omega
    obtain ⟨e, heE0⟩ := hE0ne
    have he2 : e.card = 2 := (Finset.mem_filter.mp (hE0L2 heE0)).2
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp he2
    have huV : u ∈ V_low := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, fun h => hmiss u h {u, v} (Finset.mem_union_left _ heE0) (Finset.mem_insert_self u {v})⟩
    have hvV : v ∈ V_low := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun h => hmiss v h {u, v} (Finset.mem_union_left _ heE0) (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))⟩
    have hdu_out := dv_outside_S3_le_z_sub_one hsize hlin hS3L3 hE0L2 hmiss huV
    have hdv_out := dv_outside_S3_le_z_sub_one hsize hlin hS3L3 hE0L2 hmiss hvV
    have hdu_s3 : (S3.filter (u ∈ ·)).card ≤ q := by
      have h1 := hmax u
      have h2 : (S3.filter (u ∈ ·)).card ≠ q + 1 := fun h => (Finset.mem_sdiff.mp huV).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ u, h⟩)
      omega
    have hdv_s3 : (S3.filter (v ∈ ·)).card ≤ q := by
      have h1 := hmax v
      have h2 : (S3.filter (v ∈ ·)).card ≠ q + 1 := fun h => (Finset.mem_sdiff.mp hvV).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩)
      omega
    have hL3split : ∀ x : Fin n, (L3.filter (x ∈ ·)).card = (S3.filter (x ∈ ·)).card + ((L3 \ S3).filter (x ∈ ·)).card := fun x => by
      have h1 : L3 = S3 ∪ (L3 \ S3) := (Finset.union_sdiff_of_subset hS3L3).symm
      conv_lhs => rw [h1, Finset.filter_union]
      exact Finset.card_union_of_disjoint (Finset.disjoint_sdiff.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    have hed := hE0dg {u, v} heE0 u (Finset.mem_insert_self u {v}) v (Finset.mem_insert_of_mem (Finset.mem_singleton_self v)) huv
    have hduL3 := hL3split u
    have hdvL3 := hL3split v
    dsimp only [L3, V_low] at hduL3 hdvL3 hz_le
    have h4q : n + 2 ≤ 4 * q - 4 := by omega
    rw [hnq] at h4q
    exact qm1_e0_false hq5 h4q

/-- Helper for `SibS3_n3`, `n = q * (q - 1) - 1`. -/
private lemma sib3_q_qm1_sub1_false {n q : ℕ} {L S3 E0 : Finset (Finset (Fin n))}
    (hq5 : 5 ≤ q) (hnq : n = q * (q - 1) - 1)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hS3L3 : S3 ⊆ L.filter fun a => 3 ≤ a.card)
    (hS3c : S3.card = n + 3)
    (hS3dg : ∀ a ∈ S3, n ≤ ((S3.erase a).filter fun b => (a ∩ b).Nonempty).card)
    (p : Fin n) (hpdeg : (S3.filter (p ∈ ·)).card = q + 1)
    (hmax : ∀ x : Fin n, (S3.filter (x ∈ ·)).card ≤ q + 1)
    (hE0L2 : E0 ⊆ L.filter fun a => a.card = 2)
    (hE0ne : E0.Nonempty)
    (hE0dg : ∀ e ∈ E0, ∀ u ∈ e, ∀ v ∈ e, u ≠ v →
      n + 2 ≤ (E0.filter (u ∈ ·)).card + (E0.filter (v ∈ ·)).card +
        ((L.filter fun a => 3 ≤ a.card).filter (u ∈ ·)).card +
        ((L.filter fun a => 3 ≤ a.card).filter (v ∈ ·)).card) :
    False := by
  let L3 := L.filter fun a => 3 ≤ a.card
  have hS3L : S3 ⊆ L := fun a ha => (Finset.mem_filter.mp (hS3L3 ha)).1
  have hE0L : E0 ⊆ L := fun e he => (Finset.mem_filter.mp (hE0L2 he)).1
  have hge_qm1 : ∀ a ∈ S3, q - 1 ≤ a.card := fun a ha => by
    have hm := mul_q_ge_n hlin hS3L hmax ha (hS3dg a ha)
    rw [Nat.add_sub_cancel] at hm
    by_contra hlt; push Not at hlt
    have : a.card * q ≤ (q - 2) * q := Nat.mul_le_mul_right q (by omega)
    have hqq : (q - 2) * q < q * (q - 1) - 1 := by
      have h1 : 1 ≤ q * (q - 1) := by
        have hq1 : 1 ≤ q - 1 := by omega
        exact le_trans (by omega : 1 ≤ 1 * 1) (Nat.mul_le_mul (by omega) hq1)
      zify [show 1 ≤ q by omega, show 2 ≤ q by omega, h1]; nlinarith
    omega
  let V_full := Finset.univ.filter fun x : Fin n => (S3.filter (x ∈ ·)).card = q + 1
  let V_low := Finset.univ \ V_full
  have hVpart : V_full.card + V_low.card = n := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ V_full)
    rw [Finset.card_univ, Fintype.card_fin] at h1
    dsimp only [V_low]; omega
  have hpvf : p ∈ V_full := Finset.mem_filter.mpr ⟨Finset.mem_univ p, hpdeg⟩
  have hvf_pos : 1 ≤ V_full.card := Finset.card_pos.mpr ⟨p, hpvf⟩
  have hbase : (q + 1) * (q - 2) + 1 = n := by
    have h1 : (q + 1) * (q - 2) + 2 = q * (q - 1) := by
      zify [show 1 ≤ q by omega, show 2 ≤ q by omega]; ring
    omega
  have hmiss : ∀ x ∈ V_full, ∀ b ∈ E0 ∪ (L3 \ S3), x ∉ b := by
    intro x hx b hb hxb
    have hxdeg : (S3.filter (x ∈ ·)).card = q + 1 := (Finset.mem_filter.mp hx).2
    have hbL : b ∈ L := by
      rcases Finset.mem_union.mp hb with hb | hb
      · exact hE0L hb
      · exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hb).1).1
    have hbS3 : b ∉ S3 := by
      rcases Finset.mem_union.mp hb with hb | hb
      · intro hS; have h2 := (Finset.mem_filter.mp (hE0L2 hb)).2
        have h3 := (Finset.mem_filter.mp (hS3L3 hS)).2; omega
      · exact (Finset.mem_sdiff.mp hb).2
    have hbud := point_lin_budget hlin (Finset.insert_subset_iff.mpr ⟨hbL, hS3L⟩) x
    have hfe : (insert b S3).filter (x ∈ ·) = insert b (S3.filter (x ∈ ·)) := by
      ext c; simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hc, hxc⟩; exact Or.inl rfl; exact Or.inr ⟨hc, hxc⟩
      · rintro (rfl | ⟨hc, hxc⟩); exact ⟨Or.inl rfl, hxb⟩; exact ⟨Or.inr hc, hxc⟩
    rw [hfe, Finset.sum_insert (fun h => hbS3 (Finset.mem_filter.mp h).1)] at hbud
    have hS3sum : (q + 1) * (q - 2) ≤ ∑ a ∈ S3.filter (x ∈ ·), (a.card - 1) := by
      calc (q + 1) * (q - 2) = (S3.filter (x ∈ ·)).card * (q - 2) := by rw [hxdeg]
        _ = ∑ _a ∈ S3.filter (x ∈ ·), (q - 2) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ a ∈ S3.filter (x ∈ ·), (a.card - 1) :=
          Finset.sum_le_sum fun a ha => Nat.sub_le_sub_right (hge_qm1 a (Finset.mem_filter.mp ha).1) 1
    have hb2 := hsize b hbL
    omega
  have hall_sm_vf : ∀ x ∈ V_full, ∀ a ∈ S3, x ∈ a → a.card = q - 1 := by
    intro x hx a ha hxa
    have hxdeg : (S3.filter (x ∈ ·)).card = q + 1 := (Finset.mem_filter.mp hx).2
    have hbud := point_lin_budget hlin hS3L x
    have hsum : ∑ c ∈ S3.filter (x ∈ ·), (c.card - 1) =
        (∑ c ∈ S3.filter (x ∈ ·), (c.card - (q - 1))) + (q + 1) * (q - 2) := by
      have h1 : ∑ c ∈ S3.filter (x ∈ ·), (c.card - 1) =
          ∑ c ∈ S3.filter (x ∈ ·), ((c.card - (q - 1)) + (q - 2)) :=
        Finset.sum_congr rfl fun c hc => by have := hge_qm1 c (Finset.mem_filter.mp hc).1; omega
      rw [h1, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, hxdeg]
    have hmem : a ∈ S3.filter (x ∈ ·) := Finset.mem_filter.mpr ⟨ha, hxa⟩
    have h1 := Finset.single_le_sum (s := S3.filter (x ∈ ·)) (f := fun c => c.card - (q - 1))
      (fun _ _ => Nat.zero_le _) hmem
    have h2 := hge_qm1 a ha
    omega
  let Sm := S3.filter fun a => a.card = q - 1
  let Bg := S3.filter fun a => ¬ a.card = q - 1
  have hSmBg : Sm.card + Bg.card = S3.card := by
    simpa only [Sm, Bg] using card_filter_add_not S3 (fun a => a.card = q - 1)
  have hSm_inter : ∀ a ∈ Sm, q - 2 ≤ (a ∩ V_full).card := by
    intro a ha
    rw [Finset.mem_filter] at ha
    have hdg := hS3dg a ha.1
    rw [dg_eq_sum_deg_sub_one hlin hS3L ha.1] at hdg
    have hpart_a : (a ∩ V_full).card + (a \ V_full).card = a.card := Finset.card_inter_add_card_sdiff a V_full
    have hsum_split : ∑ x ∈ a, ((S3.filter (x ∈ ·)).card - 1) =
        (∑ x ∈ a ∩ V_full, ((S3.filter (x ∈ ·)).card - 1)) +
        (∑ x ∈ a \ V_full, ((S3.filter (x ∈ ·)).card - 1)) := by
      have hun_a : (a ∩ V_full) ∪ (a \ V_full) = a := by
        ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
        by_cases hx : x ∈ V_full <;> tauto
      rw [← Finset.sum_union (by rw [Finset.disjoint_left]; intro x h1 h2; exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2),
          hun_a]
    have h1 : ∑ x ∈ a ∩ V_full, ((S3.filter (x ∈ ·)).card - 1) ≤ (a ∩ V_full).card * q := by
      calc _ ≤ ∑ _x ∈ a ∩ V_full, q := Finset.sum_le_sum fun x _ => by have := hmax x; omega
        _ = (a ∩ V_full).card * q := by rw [Finset.sum_const, smul_eq_mul]
    have h2 : ∑ x ∈ a \ V_full, ((S3.filter (x ∈ ·)).card - 1) ≤ (a \ V_full).card * (q - 1) := by
      calc _ ≤ ∑ _x ∈ a \ V_full, (q - 1) := Finset.sum_le_sum fun x hx => by
            have hm := hmax x
            have hnf : (S3.filter (x ∈ ·)).card ≠ q + 1 := fun h =>
              (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩)
            omega
        _ = (a \ V_full).card * (q - 1) := by rw [Finset.sum_const, smul_eq_mul]
    by_contra hlt; push Not at hlt
    have hge2 : 2 ≤ (a \ V_full).card := by omega
    have hcomb : (a ∩ V_full).card * q + (a \ V_full).card * (q - 1) + (a \ V_full).card = a.card * q := by
      have : (a \ V_full).card * (q - 1) + (a \ V_full).card = (a \ V_full).card * q := by
        have hq1 : (q - 1) + 1 = q := by omega
        calc (a \ V_full).card * (q - 1) + (a \ V_full).card
            = (a \ V_full).card * ((q - 1) + 1) := by ring
          _ = (a \ V_full).card * q := by rw [hq1]
      calc (a ∩ V_full).card * q + (a \ V_full).card * (q - 1) + (a \ V_full).card
          = (a ∩ V_full).card * q + ((a \ V_full).card * (q - 1) + (a \ V_full).card) := by ring
        _ = ((a ∩ V_full).card + (a \ V_full).card) * q := by rw [this]; ring
        _ = a.card * q := by rw [hpart_a]
    have haq : a.card * q = q * (q - 1) := by rw [ha.2]; ring
    omega
  have hinc_sm : V_full.card * (q + 1) ≤ Sm.card * (q - 1) := by
    have h1 := inc_sum_in_sub Sm V_full
    have hlhs : ∑ a ∈ Sm, (a ∩ V_full).card ≤ Sm.card * (q - 1) := by
      calc ∑ a ∈ Sm, (a ∩ V_full).card
          ≤ ∑ a ∈ Sm, a.card := Finset.sum_le_sum fun a _ => Finset.card_le_card Finset.inter_subset_left
        _ = ∑ _a ∈ Sm, (q - 1) := Finset.sum_congr rfl fun a ha => (Finset.mem_filter.mp ha).2
        _ = Sm.card * (q - 1) := by rw [Finset.sum_const, smul_eq_mul]
    have hrhs : ∑ x ∈ V_full, (Sm.filter (x ∈ ·)).card = V_full.card * (q + 1) := by
      calc ∑ x ∈ V_full, (Sm.filter (x ∈ ·)).card
          = ∑ x ∈ V_full, (S3.filter (x ∈ ·)).card := Finset.sum_congr rfl fun x hx => by
              congr 1; ext a; simp only [Sm, Finset.mem_filter]
              exact ⟨fun ⟨⟨ha, _⟩, hxa⟩ => ⟨ha, hxa⟩, fun ⟨ha, hxa⟩ => ⟨⟨ha, hall_sm_vf x hx a ha hxa⟩, hxa⟩⟩
        _ = ∑ _x ∈ V_full, (q + 1) := Finset.sum_congr rfl fun x hx => (Finset.mem_filter.mp hx).2
        _ = V_full.card * (q + 1) := by rw [Finset.sum_const, smul_eq_mul]
    omega
  have hpair_sm : Sm.card * ((q - 2) * (q - 3)) ≤ V_full.card * (V_full.card - 1) := by
    have h := pair_budget_in_sub (T := Sm) (V := V_full) hlin (fun a ha => hS3L (Finset.mem_filter.mp ha).1)
    have hlb : Sm.card * ((q - 2) * (q - 3)) ≤ ∑ a ∈ Sm, (a ∩ V_full).card * ((a ∩ V_full).card - 1) := by
      calc Sm.card * ((q - 2) * (q - 3)) = ∑ _a ∈ Sm, (q - 2) * (q - 3) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ a ∈ Sm, (a ∩ V_full).card * ((a ∩ V_full).card - 1) := Finset.sum_le_sum fun a ha => by
            have h1 := hSm_inter a ha
            exact Nat.mul_le_mul h1 (Nat.sub_le_sub_right h1 1)
    omega
  have hvf_lb : (q + 1) * (q - 2) * (q - 3) ≤ (q - 1) * (V_full.card - 1) := by
    have h1 : V_full.card * ((q + 1) * (q - 2) * (q - 3)) ≤ V_full.card * ((q - 1) * (V_full.card - 1)) := by
      calc V_full.card * ((q + 1) * (q - 2) * (q - 3))
          = (V_full.card * (q + 1)) * ((q - 2) * (q - 3)) := by ring
        _ ≤ (Sm.card * (q - 1)) * ((q - 2) * (q - 3)) := Nat.mul_le_mul_right _ hinc_sm
        _ = (q - 1) * (Sm.card * ((q - 2) * (q - 3))) := by ring
        _ ≤ (q - 1) * (V_full.card * (V_full.card - 1)) := Nat.mul_le_mul_left _ hpair_sm
        _ = V_full.card * ((q - 1) * (V_full.card - 1)) := by ring
    exact Nat.le_of_mul_le_mul_left h1 hvf_pos
  obtain ⟨e, heE0⟩ := hE0ne
  have he2 : e.card = 2 := (Finset.mem_filter.mp (hE0L2 heE0)).2
  obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp he2
  have huV : u ∈ V_low := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, fun h => hmiss u h {u, v} (Finset.mem_union_left _ heE0) (Finset.mem_insert_self u {v})⟩
  have hvV : v ∈ V_low := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun h => hmiss v h {u, v} (Finset.mem_union_left _ heE0) (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))⟩
  have hdu_out := dv_outside_S3_le_z_sub_one hsize hlin hS3L3 hE0L2 hmiss huV
  have hdv_out := dv_outside_S3_le_z_sub_one hsize hlin hS3L3 hE0L2 hmiss hvV
  have hdu_s3 : (S3.filter (u ∈ ·)).card ≤ q := by
    have h1 := hmax u
    have h2 : (S3.filter (u ∈ ·)).card ≠ q + 1 := fun h => (Finset.mem_sdiff.mp huV).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ u, h⟩)
    omega
  have hdv_s3 : (S3.filter (v ∈ ·)).card ≤ q := by
    have h1 := hmax v
    have h2 : (S3.filter (v ∈ ·)).card ≠ q + 1 := fun h => (Finset.mem_sdiff.mp hvV).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩)
    omega
  have hL3split : ∀ x : Fin n, (L3.filter (x ∈ ·)).card = (S3.filter (x ∈ ·)).card + ((L3 \ S3).filter (x ∈ ·)).card := fun x => by
    have h1 : L3 = S3 ∪ (L3 \ S3) := (Finset.union_sdiff_of_subset hS3L3).symm
    conv_lhs => rw [h1, Finset.filter_union]
    exact Finset.card_union_of_disjoint (Finset.disjoint_sdiff.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  have hed := hE0dg {u, v} heE0 u (Finset.mem_insert_self u {v}) v (Finset.mem_insert_of_mem (Finset.mem_singleton_self v)) huv
  have hduL3 := hL3split u
  have hdvL3 := hL3split v
  dsimp only [L3, V_low] at hduL3 hdvL3 hVpart huV hvV
  have hzl : 1 ≤ (Finset.univ \ V_full).card := Finset.card_pos.mpr ⟨u, huV⟩
  by_cases hq7 : 7 ≤ q
  · have hvf_ub : 2 * V_full.card + (q * (q - 1) - 1 + 4) ≤ 2 * (q * (q - 1) - 1) + 2 * q := by omega
    exact qm1_sub1_q7_false hq7 hvf_pos hvf_ub hvf_lb
  · have htight : ∀ x : Fin n,
        (E0.filter (x ∈ ·)).card + (((L.filter fun a => 3 ≤ a.card) \ S3).filter (x ∈ ·)).card +
        (q - 2) * (S3.filter (x ∈ ·)).card ≤ n - 1 := by
      intro x
      let T := (E0 ∪ (L3 \ S3)) ∪ S3
      have hTL : T ⊆ L := by
        intro b hb
        rcases Finset.mem_union.mp hb with hb | hb
        · rcases Finset.mem_union.mp hb with hb | hb
          · exact hE0L hb
          · exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hb).1).1
        · exact hS3L hb
      have hd1 : Disjoint (E0 ∪ (L3 \ S3)) S3 := by
        rw [Finset.disjoint_left]; intro b hb hS
        rcases Finset.mem_union.mp hb with hb | hb
        · have h2 := (Finset.mem_filter.mp (hE0L2 hb)).2
          have h3 := (Finset.mem_filter.mp (hS3L3 hS)).2; omega
        · exact (Finset.mem_sdiff.mp hb).2 hS
      have hd2 : Disjoint E0 (L3 \ S3) := by
        rw [Finset.disjoint_left]; intro b hE h3
        have c1 := (Finset.mem_filter.mp (hE0L2 hE)).2
        have c2 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp h3).1).2; omega
      have hbud := point_lin_budget hlin hTL x
      rw [Finset.filter_union, Finset.sum_union (hd1.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
          Finset.filter_union, Finset.sum_union (hd2.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))] at hbud
      have hE_ge : (E0.filter (x ∈ ·)).card ≤ ∑ a ∈ E0.filter (x ∈ ·), (a.card - 1) := by
        calc _ = ∑ _a ∈ E0.filter (x ∈ ·), 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one]
          _ ≤ _ := Finset.sum_le_sum fun a ha => by
              have := (Finset.mem_filter.mp (hE0L2 (Finset.mem_filter.mp ha).1)).2; omega
      have hL3_ge : ((L3 \ S3).filter (x ∈ ·)).card ≤ ∑ a ∈ (L3 \ S3).filter (x ∈ ·), (a.card - 1) := by
        calc _ = ∑ _a ∈ (L3 \ S3).filter (x ∈ ·), 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one]
          _ ≤ _ := Finset.sum_le_sum fun a ha => by
              have := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp ha).1).1).2; omega
      have hS3_ge : (q - 2) * (S3.filter (x ∈ ·)).card ≤ ∑ a ∈ S3.filter (x ∈ ·), (a.card - 1) := by
        calc (q - 2) * (S3.filter (x ∈ ·)).card = (S3.filter (x ∈ ·)).card * (q - 2) := by ring
          _ = ∑ _a ∈ S3.filter (x ∈ ·), (q - 2) := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ _ := Finset.sum_le_sum fun a ha => by
              have := hge_qm1 a (Finset.mem_filter.mp ha).1; omega
      dsimp only [L3] at hL3_ge hbud
      omega
    have htu := htight u
    have htv := htight v
    have hq56 : q = 5 ∨ q = 6 := by omega
    rcases hq56 with rfl | rfl
    · have hn19 : n = 19 := by omega
      have hzl9 : 9 ≤ (Finset.univ \ V_full).card := by omega
      have hvf10 : V_full.card = 10 := by omega
      have hz9 : (Finset.univ \ V_full).card = 9 := by omega
      have hs_le : Sm.card ≤ 15 := by
        have : Sm.card * 6 ≤ 90 := by
          have : V_full.card * (V_full.card - 1) = 90 := by rw [hvf10]
          omega
        omega
      have hBg_ge : 7 ≤ Bg.card := by omega
      have hBg_sub : ∀ a ∈ Bg, a ⊆ Finset.univ \ V_full := fun a ha x hxa =>
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, fun hxf =>
          (Finset.mem_filter.mp ha).2 (hall_sm_vf x hxf a (Finset.mem_filter.mp ha).1 hxa)⟩
      have hpair_bg := pair_budget_in_sub (T := Bg) (V := Finset.univ \ V_full) hlin (fun a ha => hS3L (Finset.mem_filter.mp ha).1)
      have hbg_lb : Bg.card * 20 ≤ ∑ a ∈ Bg, (a ∩ (Finset.univ \ V_full)).card * ((a ∩ (Finset.univ \ V_full)).card - 1) := by
        calc Bg.card * 20 = ∑ _a ∈ Bg, 5 * 4 := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ a ∈ Bg, (a ∩ (Finset.univ \ V_full)).card * ((a ∩ (Finset.univ \ V_full)).card - 1) :=
            Finset.sum_le_sum fun a ha => by
              rw [Finset.inter_eq_left.mpr (hBg_sub a ha)]
              have h1 := hge_qm1 a (Finset.mem_filter.mp ha).1
              have h2 : a.card ≠ 4 := (Finset.mem_filter.mp ha).2
              exact Nat.mul_le_mul (by omega) (by omega)
      have hz72 : (Finset.univ \ V_full).card * ((Finset.univ \ V_full).card - 1) = 72 := by rw [hz9]
      omega
    · have hn29 : n = 29 := by omega
      omega

/-- Helper for `SibS3_n3`, `n ∈ {q*(q-2) - 2, q*(q-2) - 1, q*(q-2)}`. -/
private lemma sib3_q_qm2_false {n q : ℕ} {L S3 E0 : Finset (Finset (Fin n))}
    (hn13 : 13 ≤ n) (hq5 : 5 ≤ q)
    (hlo : q * (q - 2) - 2 ≤ n) (hhi : n ≤ q * (q - 2))
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hS3L3 : S3 ⊆ L.filter fun a => 3 ≤ a.card)
    (hS3c : S3.card = n + 3)
    (hS3dg : ∀ a ∈ S3, n ≤ ((S3.erase a).filter fun b => (a ∩ b).Nonempty).card)
    (p : Fin n) (hpdeg : (S3.filter (p ∈ ·)).card = q + 1)
    (hmax : ∀ x : Fin n, (S3.filter (x ∈ ·)).card ≤ q + 1)
    (hE0L2 : E0 ⊆ L.filter fun a => a.card = 2)
    (hE0ne : E0.Nonempty) :
    False := by
  have hS3L : S3 ⊆ L := fun a ha => (Finset.mem_filter.mp (hS3L3 ha)).1
  have hE0L : E0 ⊆ L := fun e he => (Finset.mem_filter.mp (hE0L2 he)).1
  have hge_qm2 : ∀ a ∈ S3, q - 2 ≤ a.card := fun a ha => by
    have hm := mul_q_ge_n hlin hS3L hmax ha (hS3dg a ha)
    rw [Nat.add_sub_cancel] at hm
    by_contra hlt; push Not at hlt
    have : a.card * q ≤ (q - 3) * q := Nat.mul_le_mul_right q (by omega)
    have hqq : (q - 3) * q < q * (q - 2) - 2 := by
      have h1 : 2 ≤ q * (q - 2) := by
        have hq2 : 2 ≤ q - 2 := by omega
        exact le_trans (by omega : 2 ≤ 1 * 2) (Nat.mul_le_mul (by omega) hq2)
      zify [show 2 ≤ q by omega, show 3 ≤ q by omega, h1]; nlinarith
    omega
  let V_full := Finset.univ.filter fun x : Fin n => (S3.filter (x ∈ ·)).card = q + 1
  have hpvf : p ∈ V_full := Finset.mem_filter.mpr ⟨Finset.mem_univ p, hpdeg⟩
  have hsmall_contains : ∀ a ∈ S3, a.card = q - 2 → ∀ x ∈ V_full, x ∈ a := by
    intro a ha haq x hx
    by_contra hxna
    have h1 := card_ge_of_miss hlin hS3L ha hxna (r := 2) (by have := hS3dg a ha; omega)
    have hxd : (S3.filter (x ∈ ·)).card = q + 1 := (Finset.mem_filter.mp hx).2
    omega
  by_cases hvf2 : 2 ≤ V_full.card
  · obtain ⟨x1, hx1, x2, hx2, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < V_full.card)
    let Sm := (S3.filter (x1 ∈ ·)).filter fun a => a.card = q - 2
    let Bg := (S3.filter (x1 ∈ ·)).filter fun a => ¬ a.card = q - 2
    have hSm_le1 : Sm.card ≤ 1 := by
      refine Finset.card_le_one.mpr fun a ha b hb => ?_
      by_contra hab
      have haS : a ∈ S3 := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1
      have hbS : b ∈ S3 := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).1
      have hax1 : x1 ∈ a := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
      have hbx1 : x1 ∈ b := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2
      have hax2 : x2 ∈ a := hsmall_contains a haS (Finset.mem_filter.mp ha).2 x2 hx2
      have hbx2 : x2 ∈ b := hsmall_contains b hbS (Finset.mem_filter.mp hb).2 x2 hx2
      have hle := hlin a (hS3L haS) b (hS3L hbS) hab
      have h2le : 2 ≤ (a ∩ b).card := by
        have : ({x1, x2} : Finset (Fin n)) ⊆ a ∩ b := by
          intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz
          · exact Finset.mem_inter.mpr ⟨hax1, hbx1⟩
          · rw [Finset.mem_singleton.mp hz]; exact Finset.mem_inter.mpr ⟨hax2, hbx2⟩
        calc 2 = ({x1, x2} : Finset (Fin n)).card := (Finset.card_pair hne).symm
          _ ≤ (a ∩ b).card := Finset.card_le_card this
      omega
    have hpart : Sm.card + Bg.card = q + 1 := by
      have h1 := card_filter_add_not (S3.filter (x1 ∈ ·)) (fun a => a.card = q - 2)
      have hx1d : (S3.filter (x1 ∈ ·)).card = q + 1 := (Finset.mem_filter.mp hx1).2
      change Sm.card + Bg.card = (S3.filter (x1 ∈ ·)).card at h1
      omega
    have hbud := point_lin_budget hlin hS3L x1
    have hsplit : ∑ a ∈ S3.filter (x1 ∈ ·), (a.card - 1) =
        (∑ a ∈ Sm, (a.card - 1)) + (∑ a ∈ Bg, (a.card - 1)) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have hSm_sum : Sm.card * (q - 3) ≤ ∑ a ∈ Sm, (a.card - 1) := by
      calc _ = ∑ _a ∈ Sm, (q - 3) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum fun a ha => by have := (Finset.mem_filter.mp ha).2; omega
    have hBg_sum : Bg.card * (q - 2) ≤ ∑ a ∈ Bg, (a.card - 1) := by
      calc _ = ∑ _a ∈ Bg, (q - 2) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum fun a ha => by
            have h1 := hge_qm2 a (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1
            have h2 := (Finset.mem_filter.mp ha).2; omega
    have hlb : (q - 3) + q * (q - 2) ≤ n - 1 := by
      have h1 : (q - 3) + q * (q - 2) ≤ Sm.card * (q - 3) + Bg.card * (q - 2) := by
        have : Sm.card = 0 ∨ Sm.card = 1 := by omega
        rcases this with hs0 | hs1
        · have : Bg.card = q + 1 := by omega
          rw [hs0, this]; simp only [zero_mul, zero_add]
          have : (q + 1) * (q - 2) = (q - 2) + q * (q - 2) := by ring
          omega
        · have : Bg.card = q := by omega
          rw [hs1, this]; simp only [one_mul]; omega
      omega
    exact qm2_vf2_false hq5 (by omega)
  · have hvf1 : ∀ x : Fin n, x ≠ p → (S3.filter (x ∈ ·)).card ≤ q := by
      intro x hxp
      have h1 := hmax x
      have h2 : (S3.filter (x ∈ ·)).card ≠ q + 1 := by
        intro hxd
        have hxvf : x ∈ V_full := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxd⟩
        have h2c : 2 ≤ V_full.card := by
          have : ({x, p} : Finset (Fin n)) ⊆ V_full := by
            intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz
            · exact hxvf
            · rw [Finset.mem_singleton.mp hz]; exact hpvf
          calc 2 = ({x, p} : Finset (Fin n)).card := (Finset.card_pair hxp).symm
            _ ≤ V_full.card := Finset.card_le_card this
        omega
      omega
    by_cases hcorner : q = 5 ∧ n = 13
    · rcases hcorner with ⟨rfl, rfl⟩
      obtain ⟨e, heE0⟩ := hE0ne
      have heS3 : e ∉ S3 := fun hS => by
        have h2 := (Finset.mem_filter.mp (hE0L2 heE0)).2
        have h3 := (Finset.mem_filter.mp (hS3L3 hS)).2; omega
      have hpair := pair_budget_sub hlin (Finset.insert_subset_iff.mpr ⟨hE0L heE0, hS3L⟩)
      rw [Finset.sum_insert heS3, (Finset.mem_filter.mp (hE0L2 heE0)).2] at hpair
      let Pin := S3.filter (p ∈ ·)
      let Pout := S3.filter (p ∉ ·)
      have hpart : Pin.card + Pout.card = 16 := by
        have h1 : Pin.card + Pout.card = S3.card := by
          simpa only [Pin, Pout] using card_filter_add_not S3 (fun x => p ∈ x)
        omega
      have hPin_c : Pin.card = 6 := hpdeg
      have hsplit : ∑ a ∈ S3, a.card * (a.card - 1) =
          (∑ a ∈ Pin, a.card * (a.card - 1)) + (∑ a ∈ Pout, a.card * (a.card - 1)) :=
        (Finset.sum_filter_add_sum_filter_not S3 (p ∈ ·) _).symm
      have hin : 6 * 6 ≤ ∑ a ∈ Pin, a.card * (a.card - 1) := by
        calc 6 * 6 = Pin.card * (3 * 2) := by rw [hpdeg]
          _ = ∑ _a ∈ Pin, 3 * 2 := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ _ := Finset.sum_le_sum fun a ha => by
              have h3 := (Finset.mem_filter.mp (hS3L3 (Finset.mem_filter.mp ha).1)).2
              exact Nat.mul_le_mul h3 (by omega)
      have hout : 10 * 12 ≤ ∑ a ∈ Pout, a.card * (a.card - 1) := by
        calc 10 * 12 = Pout.card * (4 * 3) := by rw [show Pout.card = 10 by omega]
          _ = ∑ _a ∈ Pout, 4 * 3 := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ _ := Finset.sum_le_sum fun a ha => by
              have h4 := card_ge_of_miss hlin hS3L (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2
                (r := 2) (by have := hS3dg a (Finset.mem_filter.mp ha).1; omega)
              rw [hpdeg] at h4
              exact Nat.mul_le_mul (by omega) (by omega)
      omega
    · have hno_qm2 : ∀ a ∈ S3, q - 1 ≤ a.card := by
        intro a ha
        have h1 := hge_qm2 a ha
        by_contra hlt; push Not at hlt
        have haq : a.card = q - 2 := by omega
        have hpa : p ∈ a := hsmall_contains a ha haq p hpvf
        have hdg := hS3dg a ha
        rw [dg_eq_sum_deg_sub_one hlin hS3L ha, ← Finset.add_sum_erase _ _ hpa, hpdeg] at hdg
        have hrest : ∑ x ∈ a.erase p, ((S3.filter (x ∈ ·)).card - 1) ≤ (q - 3) * (q - 1) := by
          calc _ ≤ ∑ _x ∈ a.erase p, (q - 1) := Finset.sum_le_sum fun x hx => by
                have := hvf1 x (Finset.mem_erase.mp hx).1; omega
            _ = (a.erase p).card * (q - 1) := by rw [Finset.sum_const, smul_eq_mul]
            _ = (q - 3) * (q - 1) := by rw [Finset.card_erase_of_mem hpa, haq, show q - 2 - 1 = q - 3 by omega]
        have hlt_dg : q + (q - 3) * (q - 1) < n := by
          by_cases hq6 : 6 ≤ q
          · have h2 := qm2_dg_lt hq6; omega
          · have hq5' : q = 5 := by omega
            subst hq5'; omega
        omega
      have hbud := point_lin_budget hlin hS3L p
      have hlb : (q + 1) * (q - 2) ≤ ∑ a ∈ S3.filter (p ∈ ·), (a.card - 1) := by
        calc (q + 1) * (q - 2) = (S3.filter (p ∈ ·)).card * (q - 2) := by rw [hpdeg]
          _ = ∑ _a ∈ S3.filter (p ∈ ·), (q - 2) := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ _ := Finset.sum_le_sum fun a ha => Nat.sub_le_sub_right (hno_qm2 a (Finset.mem_filter.mp ha).1) 1
      exact qm2_linp_false hq5 (by omega)

/-- Complete unconditional closure of `SibS3_n3` (`|S3| = n + 3`) for all `n ≥ 13`. -/
theorem not_sib_n3 {n : ℕ} {L S3 E0 : Finset (Finset (Fin n))}
    (hn13 : 13 ≤ n)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hS3L3 : S3 ⊆ L.filter fun a => 3 ≤ a.card)
    (hS3c : S3.card = n + 3)
    (hS3dg : ∀ a ∈ S3, n ≤ ((S3.erase a).filter fun b => (a ∩ b).Nonempty).card)
    (hE0L2 : E0 ⊆ L.filter fun a => a.card = 2)
    (hE0ne : E0.Nonempty)
    (hE0dg : ∀ e ∈ E0, ∀ u ∈ e, ∀ v ∈ e, u ≠ v →
      n + 2 ≤ (E0.filter (u ∈ ·)).card + (E0.filter (v ∈ ·)).card +
        ((L.filter fun a => 3 ≤ a.card).filter (u ∈ ·)).card +
        ((L.filter fun a => 3 ≤ a.card).filter (v ∈ ·)).card) :
    False := by
  have hS3L : S3 ⊆ L := fun a ha => (Finset.mem_filter.mp (hS3L3 ha)).1
  obtain ⟨p, hmax⟩ := exists_max_deg (by omega : 1 ≤ n) S3
  set d := (S3.filter (p ∈ ·)).card with hd_def
  have h2d : 2 * d + 1 ≤ n := by
    have hbud := point_lin_budget hlin hS3L p
    have h2 : 2 * d ≤ ∑ a ∈ S3.filter (p ∈ ·), (a.card - 1) := by
      calc 2 * d = d * 2 := by ring
        _ = ∑ _a ∈ S3.filter (p ∈ ·), 2 := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ a ∈ S3.filter (p ∈ ·), (a.card - 1) := Finset.sum_le_sum fun a ha => by
            have h3 := (Finset.mem_filter.mp (hS3L3 (Finset.mem_filter.mp ha).1)).2; omega
    omega
  have hreg1 : n ≤ (d - 1) * (d - 1) := by
    by_contra hgt; push Not at hgt
    have hge_d : ∀ a ∈ S3, d ≤ a.card := fun a ha => by
      have hm := mul_q_ge_n hlin hS3L hmax ha (hS3dg a ha)
      by_contra hlt; push Not at hlt
      have : a.card * (d - 1) ≤ (d - 1) * (d - 1) := Nat.mul_le_mul_right (d - 1) (by omega)
      omega
    have hpair := pair_budget_sub hlin hS3L
    have hlb : (n + 3) * n ≤ ∑ a ∈ S3, a.card * (a.card - 1) := by
      calc (n + 3) * n = S3.card * n := by rw [hS3c]
        _ = ∑ _a ∈ S3, n := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ a ∈ S3, a.card * (a.card - 1) := Finset.sum_le_sum fun a ha => by
            have hm := mul_q_ge_n hlin hS3L hmax ha (hS3dg a ha)
            have hd' := hge_d a ha
            exact le_trans hm (Nat.mul_le_mul_left a.card (by omega))
    exact reg1_arith_false (by omega) (by omega : 1 ≤ 3) (le_trans hlb hpair)
  set q := d - 1 with hq_def
  have hq4 : 4 ≤ q := by nlinarith
  have hd_eq : d = q + 1 := by omega
  have hmax' : ∀ x : Fin n, (S3.filter (x ∈ ·)).card ≤ q + 1 := by rw [← hd_eq]; exact hmax
  have hpdeg' : (S3.filter (p ∈ ·)).card = q + 1 := by omega
  have hlin_p_kill : ∀ m : ℕ, 1 ≤ m → (m - 1) * q < n → n ≤ (q + 1) * (m - 1) → False := by
    intro m hm hlo hhi
    have hge_m : ∀ a ∈ S3, m ≤ a.card := fun a ha => by
      have hm1 := mul_q_ge_n hlin hS3L hmax ha (hS3dg a ha)
      rw [← hq_def] at hm1
      by_contra hlt; push Not at hlt
      have : a.card * q ≤ (m - 1) * q := Nat.mul_le_mul_right q (by omega)
      omega
    have hbud := point_lin_budget hlin hS3L p
    have hlb : (q + 1) * (m - 1) ≤ ∑ a ∈ S3.filter (p ∈ ·), (a.card - 1) := by
      calc (q + 1) * (m - 1) = d * (m - 1) := by rw [hd_eq]
        _ = ∑ _a ∈ S3.filter (p ∈ ·), (m - 1) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum fun a ha => Nat.sub_le_sub_right (hge_m a (Finset.mem_filter.mp ha).1) 1
    omega
  by_cases hnq : n = q * q
  · exact not_n_eq_qsq hq4 (by omega : 2 ≤ 3) hnq hsize hlin hS3L3 hS3c hS3dg hmax' hE0L2 hE0ne hE0dg
  · by_cases h2 : q * (q - 1) < n
    · exact hlin_p_kill q (by omega) (by rw [mul_comm]; exact h2)
        (by have : (q + 1) * (q - 1) + 1 = q * q := by zify [show 1 ≤ q by omega]; ring
            omega)
    · by_cases h3 : n = q * (q - 1)
      · have hq5 : 5 ≤ q := by
          by_contra h; push Not at h; have hq4' : q = 4 := by omega
          rw [hq4'] at h3; omega
        exact sib3_q_qm1_false hq5 h3 hsize hlin hS3L3 hS3c hS3dg p hpdeg' hmax' hE0L2 hE0ne hE0dg
      · by_cases h4 : n = q * (q - 1) - 1
        · have hq5 : 5 ≤ q := by
            by_contra h; push Not at h; have hq4' : q = 4 := by omega
            rw [hq4'] at h4; omega
          exact sib3_q_qm1_sub1_false hq5 h4 hsize hlin hS3L3 hS3c hS3dg p hpdeg' hmax' hE0L2 hE0ne hE0dg
        · by_cases h5 : q * (q - 2) < n
          · exact hlin_p_kill (q - 1) (by omega) (by rw [mul_comm]; exact h5)
              (by have : (q + 1) * (q - 2) + 2 = q * (q - 1) := by
                    zify [show 1 ≤ q by omega, show 2 ≤ q by omega]; ring
                  rw [show q - 1 - 1 = q - 2 by omega]; omega)
          · by_cases h6 : q * (q - 2) - 2 ≤ n
            · have hq5 : 5 ≤ q := by
                by_contra h; push Not at h; have hq4' : q = 4 := by omega
                rw [hq4'] at h5; omega
              exact sib3_q_qm2_false hn13 hq5 h6 (by omega) hlin hS3L3 hS3c hS3dg p hpdeg' hmax' hE0L2 hE0ne
            · by_cases h7 : q * (q - 3) < n
              · exact hlin_p_kill (q - 2) (by omega) (by rw [mul_comm]; exact h7)
                  (by have : (q + 1) * (q - 3) + 3 = q * (q - 2) := by
                        zify [show 2 ≤ q by omega, show 3 ≤ q by omega]; ring
                      have hsub : q - 2 - 1 = q - 3 := by omega
                      rw [hsub]; omega)
              · push Not at h7
                have hq6 : 6 ≤ q := by
                  by_contra h; push Not at h
                  have : q = 4 ∨ q = 5 := by omega
                  rcases this with hq | hq <;> (rw [hq] at h7; omega)
                let Pin := S3.filter (p ∈ ·)
                let Pout := S3.filter (p ∉ ·)
                have hpart : Pin.card + Pout.card = S3.card := by
                  simpa only [Pin, Pout] using card_filter_add_not S3 (fun x => p ∈ x)
                have hPin_c : Pin.card = d := rfl
                have hPout_card : Pout.card = n + 2 - q := by omega
                have hpair := pair_budget_sub hlin hS3L
                have hsplit : ∑ a ∈ S3, a.card * (a.card - 1) =
                    (∑ a ∈ Pin, a.card * (a.card - 1)) + (∑ a ∈ Pout, a.card * (a.card - 1)) :=
                  (Finset.sum_filter_add_sum_filter_not S3 (p ∈ ·) _).symm
                have hsum_out : Pout.card * ((q - 1) * (q - 2)) ≤ ∑ a ∈ Pout, a.card * (a.card - 1) := by
                  calc Pout.card * ((q - 1) * (q - 2)) = ∑ _a ∈ Pout, (q - 1) * (q - 2) := by rw [Finset.sum_const, smul_eq_mul]
                    _ ≤ ∑ a ∈ Pout, a.card * (a.card - 1) := Finset.sum_le_sum fun a ha => by
                        have h1 := card_ge_of_miss hlin hS3L (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2
                          (r := 2) (by have := hS3dg a (Finset.mem_filter.mp ha).1; omega)
                        have hqm1 : q - 1 ≤ a.card := by omega
                        exact Nat.mul_le_mul hqm1 (Nat.sub_le_sub_right hqm1 1)
                have hsum_in : d * (n * (n - q)) ≤ q * q * ∑ a ∈ Pin, a.card * (a.card - 1) := by
                  rw [Finset.mul_sum]
                  calc d * (n * (n - q)) = ∑ _a ∈ Pin, n * (n - q) := by rw [Finset.sum_const, smul_eq_mul]
                    _ ≤ ∑ a ∈ Pin, q * q * (a.card * (a.card - 1)) := Finset.sum_le_sum fun a ha =>
                        mul_sq_ge_pair (mul_q_ge_n hlin hS3L hmax (Finset.mem_filter.mp ha).1
                          (hS3dg a (Finset.mem_filter.mp ha).1)) (by omega)
                have hcap : q * q * (n + 2 - q) * ((q - 1) * (q - 2)) + (q + 1) * (n * (n - q)) ≤ q * q * (n * (n - 1)) := by
                  have h1 : q * q * (∑ a ∈ Pin, a.card * (a.card - 1)) + q * q * (∑ a ∈ Pout, a.card * (a.card - 1)) ≤
                      q * q * (n * (n - 1)) := by
                    rw [← Nat.mul_add, ← hsplit]; exact Nat.mul_le_mul_left (q * q) hpair
                  have h2 : q * q * (Pout.card * ((q - 1) * (q - 2))) ≤ q * q * ∑ a ∈ Pout, a.card * (a.card - 1) :=
                    Nat.mul_le_mul_left (q * q) hsum_out
                  rw [hPout_card] at h2; rw [hd_eq] at hsum_in
                  nlinarith
                exact sib3_caseE_false hq6 (by omega) h7 hcap

end E19SibS3Wave16


theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro n L
  dsimp only
  intro hn13 hsize hlin _hcov _hcore _h2b hS3 hE0 _hcol
  rcases hS3 with ⟨S3, hS3L3, hS3c, hS3dg⟩
  rcases hE0 with ⟨E0, hE0L2, hE0ne, hE0dg, _hv4⟩
  exact False.elim (E19SibS3Wave16.not_sib_n3 hn13 hsize hlin (by convert hS3L3) hS3c (by convert hS3dg) (by convert hE0L2) hE0ne (by convert hE0dg))
