import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
/-!
# Proof of `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H4.R1.H3.R1.H3.R1.H2.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.R1.H3` (Branch B Case 3B-main `|E| = 3`)
-/

section

open Finset E19H43Core E19H2H1Base E19P3Pure
open scoped Classical

private lemma mfp {α : Type*} {s : Finset α} {p : α -> Prop} [DecidablePred p] {a : α}
    (h : a ∈ s.filter p) : a ∈ s /\ p a := Finset.mem_filter.mp h
private lemma mfr {α : Type*} {s : Finset α} {p : α -> Prop} [DecidablePred p] {a : α}
    (h : a ∈ s /\ p a) : a ∈ s.filter p := Finset.mem_filter.mpr h
private lemma clc {α : Type*} {s t : Finset α} (h : s ⊆ t) : s.card <= t.card := Finset.card_le_card h
private lemma eoscl {α : Type*} {s t : Finset α} (h : s ⊆ t) (hc : t.card <= s.card) : s = t := Finset.eq_of_subset_of_card_le h hc
private lemma cuod {α : Type*} [DecidableEq α] {s t : Finset α} (h : Disjoint s t) : (s ∪ t).card = s.card + t.card := Finset.card_union_of_disjoint h
private lemma ceom {α : Type*} [DecidableEq α] {a : α} {s : Finset α} (h : a ∈ s) : (s.erase a).card = s.card - 1 := Finset.card_erase_of_mem h
private lemma dlp {α : Type*} {s t : Finset α} (h : ∀ a, a ∈ s -> a ∉ t) : Disjoint s t := Finset.disjoint_left.mpr h
private lemma mss {α : Type*} (a : α) : a ∈ ({a} : Finset α) := Finset.mem_singleton_self a
private lemma mis {α : Type*} [DecidableEq α] (a : α) (s : Finset α) : a ∈ insert a s := Finset.mem_insert_self a s
private lemma mim {α : Type*} [DecidableEq α] {a b : α} {s : Finset α} (h : a ∈ s) : a ∈ insert b s := Finset.mem_insert_of_mem h
private lemma mme {α : Type*} [DecidableEq α] {a b : α} {s : Finset α} (h : a ∈ s.erase b) : a ∈ s := Finset.mem_of_mem_erase h
private lemma msmp {α : Type*} {a b : α} (h : a ∈ ({b} : Finset α)) : a = b := Finset.mem_singleton.mp h
private lemma mimp {α : Type*} [DecidableEq α] {a b : α} {s : Finset α} (h : a ∈ insert b s) : a = b \/ a ∈ s := Finset.mem_insert.mp h
private lemma memp {α : Type*} [DecidableEq α] {a b : α} {s : Finset α} (h : a ∈ s.erase b) : a ≠ b /\ a ∈ s := Finset.mem_erase.mp h
private lemma memr {α : Type*} [DecidableEq α] {a b : α} {s : Finset α} (h : a ≠ b /\ a ∈ s) : a ∈ s.erase b := Finset.mem_erase.mpr h
private lemma msdp {α : Type*} [DecidableEq α] {a : α} {s t : Finset α} (h : a ∈ s \ t) : a ∈ s /\ a ∉ t := Finset.mem_sdiff.mp h
private lemma mbup {α β : Type*} [DecidableEq β] {s : Finset α} {t : α -> Finset β} {b : β} (h : b ∈ s.biUnion t) : ∃ a ∈ s, b ∈ t a := Finset.mem_biUnion.mp h
private lemma mbur {α β : Type*} [DecidableEq β] {s : Finset α} {t : α -> Finset β} {b : β} (h : ∃ a ∈ s, b ∈ t a) : b ∈ s.biUnion t := Finset.mem_biUnion.mpr h
private lemma mump {α : Type*} [DecidableEq α] {a : α} {s t : Finset α} (h : a ∈ s ∪ t) : a ∈ s \/ a ∈ t := Finset.mem_union.mp h
private lemma minp {α : Type*} [DecidableEq α] {a : α} {s t : Finset α} (h : a ∈ s ∩ t) : a ∈ s /\ a ∈ t := Finset.mem_inter.mp h
private lemma minr {α : Type*} [DecidableEq α] {a : α} {s t : Finset α} (h : a ∈ s /\ a ∈ t) : a ∈ s ∩ t := Finset.mem_inter.mpr h
private lemma cp_p {α : Type*} {s : Finset α} (h : 0 < s.card) : s.Nonempty := Finset.card_pos.mp h
private lemma cp_r {α : Type*} {s : Finset α} (h : s.Nonempty) : 0 < s.card := Finset.card_pos.mpr h
private lemma ssir {α : Type*} {a : α} {s : Finset α} (h : a ∈ s) : ({a} : Finset α) ⊆ s := Finset.singleton_subset_iff.mpr h
private lemma dl_p {α : Type*} {s t : Finset α} (h : Disjoint s t) {a : α} (hs : a ∈ s) : a ∉ t := Finset.disjoint_left.mp h hs
private lemma nme {α : Type*} (a : α) : a ∉ (∅ : Finset α) := Finset.notMem_empty a
private lemma isub {α : Type*} [DecidableEq α] {a : α} {s t : Finset α} (h1 : a ∈ t) (h2 : s ⊆ t) : insert a s ⊆ t := Finset.insert_subset h1 h2
private lemma usub {α : Type*} [DecidableEq α] {s t u : Finset α} (h1 : s ⊆ u) (h2 : t ⊆ u) : s ∪ t ⊆ u := Finset.union_subset h1 h2
private lemma ce1p {α : Type*} {s : Finset α} (h : s.card = 1) : ∃ a, s = {a} := Finset.card_eq_one.mp h
private lemma ce2p {α : Type*} [DecidableEq α] {s : Finset α} (h : s.card = 2) : ∃ a b, a ≠ b /\ s = {a, b} := Finset.card_eq_two.mp h
private lemma cul {α : Type*} [DecidableEq α] (s t : Finset α) : (s ∪ t).card <= s.card + t.card := Finset.card_union_le s t
private lemma cil {α : Type*} [DecidableEq α] (a : α) (s : Finset α) : (insert a s).card <= s.card + 1 := Finset.card_insert_le a s
private lemma mul_ {α : Type*} [DecidableEq α] {a : α} {s : Finset α} (t : Finset α) (h : a ∈ s) : a ∈ s ∪ t := Finset.mem_union_left t h
private lemma mur_ {α : Type*} [DecidableEq α] {a : α} {t : Finset α} (s : Finset α) (h : a ∈ t) : a ∈ s ∪ t := Finset.mem_union_right s h
private lemma cinm {α : Type*} [DecidableEq α] {a : α} {s : Finset α} (h : a ∉ s) : (insert a s).card = s.card + 1 := Finset.card_insert_of_notMem h
private lemma eenm {α : Type*} [DecidableEq α] {a : α} {s : Finset α} (h : a ∉ s) : s.erase a = s := Finset.erase_eq_of_notMem h
private lemma msdr {α : Type*} [DecidableEq α] {a : α} {s t : Finset α} (h : a ∈ s /\ a ∉ t) : a ∈ s \ t := Finset.mem_sdiff.mpr h
private lemma nmer {α : Type*} [DecidableEq α] (a : α) (s : Finset α) : a ∉ s.erase a := Finset.notMem_erase a s
private lemma esub {α : Type*} [DecidableEq α] (a : α) (s : Finset α) : s.erase a ⊆ s := Finset.erase_subset a s
private lemma cpair {α : Type*} [DecidableEq α] {a b : α} (h : a ≠ b) : ({a, b} : Finset α).card = 2 := Finset.card_pair h
private lemma csing {α : Type*} (a : α) : ({a} : Finset α).card = 1 := Finset.card_singleton a
private lemma cuniv {α : Type*} [Fintype α] : (Finset.univ : Finset α).card = Fintype.card α := Finset.card_univ
private lemma cfin (n : ℕ) : Fintype.card (Fin n) = n := Fintype.card_fin n
private lemma suniv {α : Type*} [Fintype α] (s : Finset α) : s ⊆ Finset.univ := Finset.subset_univ s
private lemma fsub {α : Type*} (p : α -> Prop) [DecidablePred p] (s : Finset α) : s.filter p ⊆ s := Finset.filter_subset p s
private lemma sls {α : Type*} {s : Finset α} {f g : α -> ℕ} (h : ∀ i ∈ s, f i <= g i) : ∑ i ∈ s, f i <= ∑ i ∈ s, g i := Finset.sum_le_sum h
private lemma csdi {α : Type*} [DecidableEq α] (s t : Finset α) : (s \ t).card + (s ∩ t).card = s.card := Finset.card_sdiff_add_card_inter s t
private lemma csds {α : Type*} [DecidableEq α] {s t : Finset α} (h : s ⊆ t) : (t \ s).card = t.card - s.card := Finset.card_sdiff_of_subset h
private lemma sbum {α β : Type*} [DecidableEq β] {s : Finset α} (u : α -> Finset β) {a : α} (h : a ∈ s) : u a ⊆ s.biUnion u := Finset.subset_biUnion_of_mem u h
namespace E19H2H1P3
structure P3Env where
  L : Finset (Finset (Fin 13))
  hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b -> (a ∩ b).card <= 1
  S : Fin 7 -> Finset (Fin 13)
  w : Fin 7 -> ℕ
  hw_def : ∀ c, w c = (S c).card
  s : Fin 13
  hP3 : (univ.filter fun v : Fin 13 => 7 <= (L.filter fun e => e.card = 2 /\ v ∈ e).card).card <= 3
  cL : Fin 7
  hcLw_eq : ∀ c, w c <= 4 -> c = cL
  hpair : ∀ v ca cb, ca ≠ cb ->
    (L.filter fun e => e.card = 2 /\ v ∈ e).card - ((if ca = cL then 1 else 2) * (if cb = cL then 1 else 2)) <=
      ((((L.filter fun e => e.card = 2 /\ v ∈ e).biUnion fun e => e.erase v) \ S ca) ∪
       (((L.filter fun e => e.card = 2 /\ v ∈ e).biUnion fun e => e.erase v) \ S cb)).card
  hnoScL : ∀ u w, u ≠ w -> u ∈ S cL -> w ∈ S cL -> ({u, w} : Finset (Fin 13)) ∉ L
namespace P3Env
def d2 (e : P3Env) (v : Fin 13) : ℕ := (e.L.filter fun x => x.card = 2 /\ v ∈ x).card
def d4 (_ : P3Env) (_ : Fin 13) : ℕ := 1
def m (e : P3Env) (c : Fin 7) : ℕ := if c = e.cL then 1 else 2
def P (e : P3Env) : Finset (Fin 13) := univ.filter fun v => 7 <= e.d2 v
def avail (e : P3Env) (v : Fin 13) (c : Fin 7) : ℕ := ((e.L.filter fun x => x.card = 2 /\ v ∈ x).filter fun x => Disjoint x (e.S c)).card
end P3Env
end E19H2H1P3
namespace E19H2H1P3Main
open E19H2H1P3
def cap1 (e : P3Env) (c : Fin 7) : ℕ := if e.w c <= 4 then 3 else 2
end E19H2H1P3Main
namespace E19H2H1P3Final
open E19H2H1P3 E19H2H1P3Main
lemma p3_union_pair (e : P3Env) (v : Fin 13) (c1 c2 : Fin 7) (hne : c1 ≠ c2) :
    e.d2 v - e.m c1 * e.m c2 <=
      (((e.L.filter fun x => x.card = 2 /\ v ∈ x).biUnion fun x => x.erase v) \ e.S c1 ∪
       ((e.L.filter fun x => x.card = 2 /\ v ∈ x).biUnion fun x => x.erase v) \ e.S c2).card :=
  e.hpair v c1 c2 hne
end E19H2H1P3Final
namespace E19H2H1P3BranchB
open E19H2H1P3 E19H2H1P3Main E19H2H1P3Final
lemma branchB_no_edge_in_ScL (e : P3Env) {cL : Fin 7} (hcLw : e.w cL <= 4)
    {u v : Fin 13} (huv : u ≠ v) (hu : u ∈ e.S cL) (hv : v ∈ e.S cL) : ({u, v} : Finset (Fin 13)) ∉ e.L := by
  have heq := e.hcLw_eq cL hcLw; subst heq; exact e.hnoScL u v huv hu hv
lemma hall_two_vertex_match (Cp Cq : Finset (Fin 7))
   (Up Uq : Fin 7 -> (Finset (Fin 13)))
   (hp1 : ∀ c ∈ Cp, 1 <= (Up c).card)
   (hp2 : ∀ c1 ∈ Cp, ∀ c2 ∈ Cp, c1 ≠ c2 -> Cp.card + 1 <= (Up c1 ∪ Up c2).card)
   (hq1 : ∀ c ∈ Cq, 1 <= (Uq c).card)
   (hq12 : ∀ c ∈ Cp ∩ Cq, 2 <= (Uq c).card)
   (hq2 : ∀ c1 ∈ Cq, ∀ c2 ∈ Cq, c1 ≠ c2 -> Cq.card + 1 <= (Uq c1 ∪ Uq c2).card) :
   ∃ (fp : ↑Cp -> Fin 13) (fq : ↑Cq -> Fin 13),
     Function.Injective fp /\ (∀ c, fp c ∈ Up c.1) /\
     Function.Injective fq /\ (∀ c, fq c ∈ Uq c.1) /\
     ∀ (c : Fin 7) (hp : c ∈ Cp) (hq : c ∈ Cq), fp ⟨c, hp⟩ ≠ fq ⟨c, hq⟩ := by
 have hhall_p : ∀ S : Finset ↑Cp, S.card <= (S.biUnion fun c => Up c.1).card := fun S => by
   by_cases h0 : S.card = 0; omega
   by_cases h1 : S.card = 1
   · obtain ⟨c, rfl⟩ := ce1p h1; rw [csing, singleton_biUnion]; exact hp1 c.1 c.2
   · obtain ⟨c1, hc1⟩ := cp_p (by omega : 0 < S.card)
     obtain ⟨c2, hc2⟩ := cp_p (by rw [ceom hc1]; omega : 0 < (S.erase c1).card)
     have hne : c1.1 ≠ c2.1 := fun h => (memp hc2).1 (Subtype.ext h.symm)
     have hsub : Up c1.1 ∪ Up c2.1 ⊆ S.biUnion fun c => Up c.1 :=
       usub (sbum (fun c : ↑Cp => Up c.1) hc1)
         (sbum (fun c : ↑Cp => Up c.1) (mme hc2))
     have hSle : S.card <= Cp.card := (clc (suniv S)).trans (by rw [cuniv, Fintype.card_coe])
     have := hp2 c1.1 c1.2 c2.1 c2.2 hne; have := clc hsub; omega
 obtain ⟨fp, hfp_inj, hfp_mem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective (fun c : ↑Cp => Up c.1)).mp hhall_p
 let V : (↑Cp -> Fin 13) -> Fin 7 -> (Finset (Fin 13)) := fun f c =>
   if hp : c ∈ Cp then (Uq c).erase (f ⟨c, hp⟩) else Uq c
 have hV1 : ∀ (f : ↑Cp -> Fin 13) (c : Fin 7), c ∈ Cq -> 1 <= (V f c).card := fun f c hc => by
   dsimp only [V]; split_ifs with hp
   · have h2 := hq12 c (minr ⟨hp, hc⟩)
     by_cases hm : f ⟨c, hp⟩ ∈ Uq c
     · rw [ceom hm]; omega
     · rw [eenm hm]; omega
   · exact hq1 c hc
 have hV2 : ∀ (f : ↑Cp -> Fin 13) (c1 c2 : Fin 7), c1 ∈ Cq -> c2 ∈ Cq -> c1 ≠ c2 ->
     Cq.card - 1 <= (V f c1 ∪ V f c2).card := fun f c1 c2 h1 h2 hne => by
   have hu : Uq c1 ∪ Uq c2 ⊆ (V f c1 ∪ V f c2) ∪
       ((if hp1 : c1 ∈ Cp then ({f ⟨c1, hp1⟩} : (Finset (Fin 13))) else ∅) ∪
        (if hp2 : c2 ∈ Cp then ({f ⟨c2, hp2⟩} : (Finset (Fin 13))) else ∅)) := fun x hx => by
     rcases mump hx with hx1 | hx2
     · by_cases hp1 : c1 ∈ Cp
       · by_cases heq : x = f ⟨c1, hp1⟩
         · exact mur_ _ (mul_ _ (by rw [dif_pos hp1, heq]; exact mss _))
         · exact mul_ _ (mul_ _ (by dsimp only [V]; rw [dif_pos hp1]; exact memr ⟨heq, hx1⟩))
       · exact mul_ _ (mul_ _ (by dsimp only [V]; rw [dif_neg hp1]; exact hx1))
     · by_cases hp2 : c2 ∈ Cp
       · by_cases heq : x = f ⟨c2, hp2⟩
         · exact mur_ _ (mur_ _ (by rw [dif_pos hp2, heq]; exact mss _))
         · exact mul_ _ (mur_ _ (by dsimp only [V]; rw [dif_pos hp2]; exact memr ⟨heq, hx2⟩))
       · exact mul_ _ (mur_ _ (by dsimp only [V]; rw [dif_neg hp2]; exact hx2))
   have hc1 := clc hu
   have hc2 := cul (V f c1 ∪ V f c2)
     ((if hp1 : c1 ∈ Cp then ({f ⟨c1, hp1⟩} : (Finset (Fin 13))) else ∅) ∪
      (if hp2 : c2 ∈ Cp then ({f ⟨c2, hp2⟩} : (Finset (Fin 13))) else ∅))
   have hc3 := cul (if hp1 : c1 ∈ Cp then ({f ⟨c1, hp1⟩} : (Finset (Fin 13))) else ∅)
     (if hp2 : c2 ∈ Cp then ({f ⟨c2, hp2⟩} : (Finset (Fin 13))) else ∅)
   have hb1 : (if hp1 : c1 ∈ Cp then ({f ⟨c1, hp1⟩} : (Finset (Fin 13))) else ∅).card <= 1 := by split_ifs <;> simp
   have hb2 : (if hp2 : c2 ∈ Cp then ({f ⟨c2, hp2⟩} : (Finset (Fin 13))) else ∅).card <= 1 := by split_ifs <;> simp
   have hq := hq2 c1 h1 c2 h2 hne; omega
 have solve_with : ∀ (f : ↑Cp -> Fin 13), Function.Injective f -> (∀ c, f c ∈ Up c.1) ->
     Cq.card <= (Cq.biUnion (V f)).card ->
     ∃ (fp' : ↑Cp -> Fin 13) (fq : ↑Cq -> Fin 13),
       Function.Injective fp' /\ (∀ c, fp' c ∈ Up c.1) /\
       Function.Injective fq /\ (∀ c, fq c ∈ Uq c.1) /\
       ∀ (c : Fin 7) (hp : c ∈ Cp) (hq : c ∈ Cq), fp' ⟨c, hp⟩ ≠ fq ⟨c, hq⟩ := fun f hfinj hfmem hbig => by
   have hhall_q : ∀ S : Finset ↑Cq, S.card <= (S.biUnion fun c => V f c.1).card := fun S => by
     by_cases h0 : S.card = 0; omega
     by_cases h1 : S.card = 1
     · obtain ⟨c, rfl⟩ := ce1p h1; rw [csing, singleton_biUnion]; exact hV1 f c.1 c.2
     by_cases hall : S.card < Cq.card
     · obtain ⟨c1, hc1⟩ := cp_p (by omega : 0 < S.card)
       obtain ⟨c2, hc2⟩ := cp_p (by rw [ceom hc1]; omega : 0 < (S.erase c1).card)
       have hne : c1.1 ≠ c2.1 := fun h => (memp hc2).1 (Subtype.ext h.symm)
       have hsub : V f c1.1 ∪ V f c2.1 ⊆ S.biUnion fun c => V f c.1 :=
         usub (sbum (fun c : ↑Cq => V f c.1) hc1)
           (sbum (fun c : ↑Cq => V f c.1) (mme hc2))
       have := hV2 f c1.1 c2.1 c1.2 c2.2 hne; have := clc hsub; omega
     · have hSle : S.card <= Cq.card := (clc (suniv S)).trans (by rw [cuniv, Fintype.card_coe])
       have hSeq : S = univ := eoscl (suniv S) (by rw [cuniv, Fintype.card_coe]; omega)
       have hbi : S.biUnion (fun c => V f c.1) = Cq.biUnion (V f) := by
         rw [hSeq]; ext x; simp only [mem_biUnion, mem_univ, true_and, Subtype.exists, exists_prop]
       rw [hbi]; omega
   obtain ⟨fq, hfq_inj, hfq_mem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective (fun c : ↑Cq => V f c.1)).mp hhall_q
   refine ⟨f, fq, hfinj, hfmem, hfq_inj, fun c => ?_, fun c hp hq hEq => ?_⟩
   · have hm := hfq_mem c; dsimp only [V] at hm; split_ifs at hm with hp
     · exact mme hm
     · exact hm
   · have hm := hfq_mem ⟨c, hq⟩; dsimp only [V] at hm; rw [dif_pos hp] at hm
     exact (memp hm).1 hEq.symm
 by_cases hbig : Cq.card <= (Cq.biUnion (V fp)).card
 · exact solve_with fp hfp_inj hfp_mem hbig
 · let Y := Cq.biUnion (V fp)
   have hCq2 : 2 <= Cq.card := by
     by_contra hlt
     rcases (by omega : Cq.card = 0 \/ Cq.card = 1) with h0 | h1
     · omega
     · obtain ⟨c0, h0eq⟩ := ce1p h1
       have h1' := hV1 fp c0 (h0eq ▸ mss c0)
       rw [h0eq, csing, singleton_biUnion] at hbig; omega
   have hYcard : Y.card = Cq.card - 1 := by
     obtain ⟨c1, hc1⟩ := cp_p (by omega : 0 < Cq.card)
     obtain ⟨c2, hc2⟩ := cp_p (by rw [ceom hc1]; omega : 0 < (Cq.erase c1).card)
     have hne := (memp hc2).1.symm; have hc2q := mme hc2
     have hsub : V fp c1 ∪ V fp c2 ⊆ Y := usub (sbum (V fp) hc1) (sbum (V fp) hc2q)
     have := hV2 fp c1 c2 hc1 hc2q hne; have := clc hsub; change ¬ Cq.card <= Y.card at hbig; omega
   have hCq_sub_Cp : ∀ c ∈ Cq, ∃ hp : c ∈ Cp, fp ⟨c, hp⟩ ∈ Uq c /\ fp ⟨c, hp⟩ ∉ Y := fun c hc => by
     obtain ⟨c', hc'⟩ := cp_p (by rw [ceom hc]; omega : 0 < (Cq.erase c).card)
     have hne := (memp hc').1.symm; have hc'q := mme hc'
     have hU2 := hq2 c hc c' hc'q hne
     have hsub_gen : ∀ (S1 : (Finset (Fin 13))), Uq c ⊆ Y ∪ S1 -> S1.card = 0 -> False := fun S1 hS1 hS10 => by
       have hUsub : Uq c ∪ Uq c' ⊆ Y ∪ (if hp' : c' ∈ Cp then ({fp ⟨c', hp'⟩} : (Finset (Fin 13))) else ∅) := fun x hx => by
         rcases mump hx with hx1 | hx2
         · have h1 := hS1 hx1; rw [card_eq_zero.mp hS10, union_empty] at h1; exact mul_ _ h1
         · by_cases hp' : c' ∈ Cp
           · by_cases heq : x = fp ⟨c', hp'⟩
             · exact mur_ _ (by rw [dif_pos hp', heq]; exact mss _)
             · exact mul_ _ (mbur ⟨c', hc'q, by dsimp only [V]; rw [dif_pos hp']; exact memr ⟨heq, hx2⟩⟩)
           · exact mul_ _ (mbur ⟨c', hc'q, by dsimp only [V]; rw [dif_neg hp']; exact hx2⟩)
       have hc1 := clc hUsub
       have hc2 := cul Y (if hp' : c' ∈ Cp then ({fp ⟨c', hp'⟩} : (Finset (Fin 13))) else ∅)
       have hb : (if hp' : c' ∈ Cp then ({fp ⟨c', hp'⟩} : (Finset (Fin 13))) else ∅).card <= 1 := by split_ifs <;> simp
       omega
     have hcCp : c ∈ Cp := by
       by_contra hnot
       exact hsub_gen ∅ (fun x hx => mul_ _ (mbur ⟨c, hc, by dsimp only [V]; rw [dif_neg hnot]; exact hx⟩)) rfl
     refine ⟨hcCp, ?_, ?_⟩
     · by_contra hnot
       refine hsub_gen ∅ (fun x hx => mul_ _ (mbur ⟨c, hc, ?_⟩)) rfl
       dsimp only [V]; rw [dif_pos hcCp, eenm hnot]; exact hx
     · intro hY
       refine hsub_gen ∅ (fun x hx => mul_ _ ?_) rfl
       by_cases heq : x = fp ⟨c, hcCp⟩
       · exact heq ▸ hY
       · exact mbur ⟨c, hc, by dsimp only [V]; rw [dif_pos hcCp]; exact memr ⟨heq, hx⟩⟩
   obtain ⟨c1, hc1⟩ := cp_p (by omega : 0 < Cq.card)
   obtain ⟨c2, hc2⟩ := cp_p (by rw [ceom hc1]; omega : 0 < (Cq.erase c1).card)
   have hne12 := (memp hc2).1.symm; have hc2q := mme hc2
   have hc1p := (hCq_sub_Cp c1 hc1).1; have hc2p := (hCq_sub_Cp c2 hc2q).1
   have hU12 := hp2 c1 hc1p c2 hc2p hne12
   have himg : (univ.image fp).card <= Cp.card := card_image_le.trans (by rw [cuniv, Fintype.card_coe])
   have hex_x : ((Up c1 ∪ Up c2) \ univ.image fp).Nonempty := by
     rw [← card_pos]
     have h1 := csdi (Up c1 ∪ Up c2) (univ.image fp)
     have h2 : ((Up c1 ∪ Up c2) ∩ univ.image fp).card <= (univ.image fp).card := clc inter_subset_right
     omega
   obtain ⟨x_star, hx_sd⟩ := hex_x
   obtain ⟨hx_u, hx_notimg⟩ := msdp hx_sd
   have hex_cstar : ∃ c_star ∈ Cq, ∃ hc_p : c_star ∈ Cp, x_star ∈ Up c_star := by
     rcases mump hx_u with h1 | h2
     · exact ⟨c1, hc1, hc1p, h1⟩
     · exact ⟨c2, hc2q, hc2p, h2⟩
   obtain ⟨c_star, hc_star_q, hc_star_p, hx_up⟩ := hex_cstar
   let fp' : ↑Cp -> Fin 13 := fun c => if c.1 = c_star then x_star else fp c
   have hfp'_inj : Function.Injective fp' := fun a b hEq => by
     dsimp only [fp'] at hEq
     by_cases ha : a.1 = c_star <;> by_cases hb : b.1 = c_star
     · exact Subtype.ext (ha.trans hb.symm)
     · rw [if_pos ha, if_neg hb] at hEq; exact absurd (hEq ▸ mem_image_of_mem fp (mem_univ b)) hx_notimg
     · rw [if_neg ha, if_pos hb] at hEq; exact absurd (hEq.symm ▸ mem_image_of_mem fp (mem_univ a)) hx_notimg
     · rw [if_neg ha, if_neg hb] at hEq; exact hfp_inj hEq
   have hfp'_mem : ∀ c : ↑Cp, fp' c ∈ Up c.1 := fun c => by
     dsimp only [fp']; split_ifs with h; rw [h]; exact hx_up; exact hfp_mem c
   have hY_sub : Y ⊆ Cq.biUnion (V fp') := by
     have hY_er : Y ⊆ (Cq.erase c_star).biUnion (V fp) := by
       by_cases h2 : Cq.card = 2
       · have her1 : (Cq.erase c_star).card = 1 := by rw [ceom hc_star_q, h2]
         obtain ⟨co, hoeq⟩ := ce1p her1
         have hcoq : co ∈ Cq := mme (hoeq ▸ mss co)
         have hsub : V fp co ⊆ Y := sbum (V fp) hcoq
         have hge := hV1 fp co hcoq
         have heq : V fp co = Y := eoscl hsub (by omega)
         rw [hoeq, singleton_biUnion, heq]
       · have her2 : 2 <= (Cq.erase c_star).card := by rw [ceom hc_star_q]; omega
         obtain ⟨ca, hca⟩ := cp_p (by omega : 0 < (Cq.erase c_star).card)
         obtain ⟨cb, hcb⟩ := cp_p (by rw [ceom hca]; omega : 0 < ((Cq.erase c_star).erase ca).card)
         have hneab := (memp hcb).1.symm; have hcb' := mme hcb
         have hcaq := mme hca; have hcbq := mme hcb'
         have hsub : V fp ca ∪ V fp cb ⊆ Y := usub (sbum (V fp) hcaq) (sbum (V fp) hcbq)
         have hge := hV2 fp ca cb hcaq hcbq hneab
         have heq : V fp ca ∪ V fp cb = Y := eoscl hsub (by omega)
         rw [← heq]; exact usub (sbum (V fp) hca) (sbum (V fp) hcb')
     intro y hy
     obtain ⟨c, hcer, hyc⟩ := mbup (hY_er hy)
     have hne := (memp hcer).1; have hcq := mme hcer
     refine mbur ⟨c, hcq, ?_⟩
     have hVeq : V fp' c = V fp c := by
       dsimp only [V, fp']; split_ifs with hp
       · simp
       · rfl
     rw [hVeq]; exact hyc
   have ⟨_, hfp_in_uq, hfp_not_Y⟩ := hCq_sub_Cp c_star hc_star_q
   have hfp_in_V' : fp ⟨c_star, hc_star_p⟩ ∈ Cq.biUnion (V fp') := by
     refine mbur ⟨c_star, hc_star_q, ?_⟩
     dsimp only [V]; rw [dif_pos hc_star_p]
     refine memr ⟨?_, hfp_in_uq⟩
     dsimp only [fp']; rw [if_pos rfl]
     intro hEq; exact hx_notimg (hEq ▸ mem_image_of_mem fp (mem_univ (⟨c_star, hc_star_p⟩ : ↑Cp)))
   have hbig' : Cq.card <= (Cq.biUnion (V fp')).card := by
     have hsub : insert (fp ⟨c_star, hc_star_p⟩) Y ⊆ Cq.biUnion (V fp') := isub hfp_in_V' hY_sub
     have := clc hsub; rw [cinm hfp_not_Y, hYcard] at this; omega
   exact solve_with fp' hfp'_inj hfp'_mem hbig'
lemma hall_single (C : Finset (Fin 7)) (U : Fin 7 -> (Finset (Fin 13)))
   (h1 : ∀ c ∈ C, 1 <= (U c).card)
   (h2 : ∀ c1 ∈ C, ∀ c2 ∈ C, c1 ≠ c2 -> C.card <= (U c1 ∪ U c2).card) :
   ∃ f : ↑C -> Fin 13, Function.Injective f /\ ∀ c, f c ∈ U c.1 := by
 refine (Finset.all_card_le_biUnion_card_iff_exists_injective (fun c : ↑C => U c.1)).mp fun S => ?_
 by_cases h0 : S.card = 0; omega
 by_cases hs1 : S.card = 1
 · obtain ⟨c, rfl⟩ := ce1p hs1; rw [csing, singleton_biUnion]; exact h1 c.1 c.2
 · obtain ⟨c1, hc1⟩ := cp_p (by omega : 0 < S.card)
   obtain ⟨c2, hc2⟩ := cp_p (by rw [ceom hc1]; omega : 0 < (S.erase c1).card)
   have hne : c1.1 ≠ c2.1 := fun h => (memp hc2).1 (Subtype.ext h.symm)
   have hsub : U c1.1 ∪ U c2.1 ⊆ S.biUnion fun c => U c.1 :=
     usub (sbum (fun c : ↑C => U c.1) hc1)
       (sbum (fun c : ↑C => U c.1) (mme hc2))
   have hSle : S.card <= C.card := (clc (suniv S)).trans (by rw [cuniv, Fintype.card_coe])
   have := h2 c1.1 c1.2 c2.1 c2.2 hne; have := clc hsub; omega
lemma hall_two_vertex_match_slack2 (Cp Cq : Finset (Fin 7))
   (Up Uq : Fin 7 -> (Finset (Fin 13)))
   (hp1 : ∀ c ∈ Cp, 1 <= (Up c).card)
   (hp2 : ∀ c1 ∈ Cp, ∀ c2 ∈ Cp, c1 ≠ c2 -> Cp.card <= (Up c1 ∪ Up c2).card)
   (hq1 : ∀ c ∈ Cq, 1 <= (Uq c).card)
   (hq12 : ∀ c ∈ Cp ∩ Cq, 2 <= (Uq c).card)
   (hq2 : ∀ c1 ∈ Cq, ∀ c2 ∈ Cq, c1 ≠ c2 -> Cq.card + 2 <= (Uq c1 ∪ Uq c2).card) :
   ∃ (fp : ↑Cp -> Fin 13) (fq : ↑Cq -> Fin 13),
     Function.Injective fp /\ (∀ c, fp c ∈ Up c.1) /\
     Function.Injective fq /\ (∀ c, fq c ∈ Uq c.1) /\
     ∀ (c : Fin 7) (hp : c ∈ Cp) (hq : c ∈ Cq), fp ⟨c, hp⟩ ≠ fq ⟨c, hq⟩ := by
 obtain ⟨fp, hfp_inj, hfp_mem⟩ := hall_single Cp Up hp1 hp2
 let V : Fin 7 -> (Finset (Fin 13)) := fun c => if hp : c ∈ Cp then (Uq c).erase (fp ⟨c, hp⟩) else Uq c
 have hV1 : ∀ c ∈ Cq, 1 <= (V c).card := fun c hc => by
   dsimp only [V]; split_ifs with hp
   · have h2 := hq12 c (minr ⟨hp, hc⟩)
     by_cases hm : fp ⟨c, hp⟩ ∈ Uq c
     · rw [ceom hm]; omega
     · rw [eenm hm]; omega
   · exact hq1 c hc
 have hV2 : ∀ c1 ∈ Cq, ∀ c2 ∈ Cq, c1 ≠ c2 -> Cq.card <= (V c1 ∪ V c2).card := fun c1 h1 c2 h2 hne => by
   have hu : Uq c1 ∪ Uq c2 ⊆ (V c1 ∪ V c2) ∪
       ((if hp1 : c1 ∈ Cp then ({fp ⟨c1, hp1⟩} : (Finset (Fin 13))) else ∅) ∪
        (if hp2 : c2 ∈ Cp then ({fp ⟨c2, hp2⟩} : (Finset (Fin 13))) else ∅)) := fun x hx => by
     rcases mump hx with hx1 | hx2
     · by_cases hp1 : c1 ∈ Cp
       · by_cases heq : x = fp ⟨c1, hp1⟩
         · exact mur_ _ (mul_ _ (by rw [dif_pos hp1, heq]; exact mss _))
         · exact mul_ _ (mul_ _ (by dsimp only [V]; rw [dif_pos hp1]; exact memr ⟨heq, hx1⟩))
       · exact mul_ _ (mul_ _ (by dsimp only [V]; rw [dif_neg hp1]; exact hx1))
     · by_cases hp2 : c2 ∈ Cp
       · by_cases heq : x = fp ⟨c2, hp2⟩
         · exact mur_ _ (mur_ _ (by rw [dif_pos hp2, heq]; exact mss _))
         · exact mul_ _ (mur_ _ (by dsimp only [V]; rw [dif_pos hp2]; exact memr ⟨heq, hx2⟩))
       · exact mul_ _ (mur_ _ (by dsimp only [V]; rw [dif_neg hp2]; exact hx2))
   have hc1 := clc hu
   have hc2 := cul (V c1 ∪ V c2)
     ((if hp1 : c1 ∈ Cp then ({fp ⟨c1, hp1⟩} : (Finset (Fin 13))) else ∅) ∪
      (if hp2 : c2 ∈ Cp then ({fp ⟨c2, hp2⟩} : (Finset (Fin 13))) else ∅))
   have hc3 := cul (if hp1 : c1 ∈ Cp then ({fp ⟨c1, hp1⟩} : (Finset (Fin 13))) else ∅)
     (if hp2 : c2 ∈ Cp then ({fp ⟨c2, hp2⟩} : (Finset (Fin 13))) else ∅)
   have hb1 : (if hp1 : c1 ∈ Cp then ({fp ⟨c1, hp1⟩} : (Finset (Fin 13))) else ∅).card <= 1 := by split_ifs <;> simp
   have hb2 : (if hp2 : c2 ∈ Cp then ({fp ⟨c2, hp2⟩} : (Finset (Fin 13))) else ∅).card <= 1 := by split_ifs <;> simp
   have hq := hq2 c1 h1 c2 h2 hne; omega
 obtain ⟨fq, hfq_inj, hfq_mem⟩ := hall_single Cq V hV1 hV2
 refine ⟨fp, fq, hfp_inj, hfp_mem, hfq_inj, fun c => ?_, fun c hp hq hEq => ?_⟩
 · have hm := hfq_mem c; dsimp only [V] at hm; split_ifs at hm with hp
   · exact mme hm
   · exact hm
 · have hm := hfq_mem ⟨c, hq⟩; dsimp only [V] at hm; rw [dif_pos hp] at hm
   exact (memp hm).1 hEq.symm
private lemma hall_two_vertex_match_avoid1 (Cp Cq : Finset (Fin 7))
   (Up Uq : Fin 7 -> (Finset (Fin 13)))
   (hp1 : ∀ c ∈ Cp, 1 <= (Up c).card)
   (hp2 : ∀ c1 ∈ Cp, ∀ c2 ∈ Cp, c1 ≠ c2 -> Cp.card + 1 <= (Up c1 ∪ Up c2).card)
   (hq1 : ∀ c ∈ Cq, 1 <= (Uq c).card)
   (hq12 : ∀ c ∈ Cp ∩ Cq, 2 <= (Uq c).card)
   (hq2 : ∀ c1 ∈ Cq, ∀ c2 ∈ Cq, c1 ≠ c2 -> Cq.card + 1 <= (Uq c1 ∪ Uq c2).card)
   {c_bad : Fin 7} (hcb_q : c_bad ∈ Cq) (hcb_np : c_bad ∉ Cp) (z0 : Fin 13)
   (hcb2 : 2 <= (Uq c_bad).card)
   (hswap_ok : 2 <= (Cp ∩ Cq).card \/ ∀ c ∈ Cp ∩ Cq, 2 <= (Up c).card) :
   ∃ (fp : ↑Cp -> Fin 13) (fq : ↑Cq -> Fin 13),
     Function.Injective fp /\ (∀ c, fp c ∈ Up c.1) /\
     Function.Injective fq /\ (∀ c, fq c ∈ Uq c.1) /\
     (∀ (c : Fin 7) (hp : c ∈ Cp) (hq : c ∈ Cq), fp ⟨c, hp⟩ ≠ fq ⟨c, hq⟩) /\
     fq ⟨c_bad, hcb_q⟩ ≠ z0 := by
 let Uq' : Fin 7 -> (Finset (Fin 13)) := fun c => if c = c_bad then (Uq c).erase z0 else Uq c
 have hUq'_sub : ∀ c, Uq' c ⊆ Uq c := fun c => by dsimp only [Uq']; split_ifs; exact esub _ _; exact Subset.rfl
 have hUq'_1 : ∀ c ∈ Cq, 1 <= (Uq' c).card := fun c hc => by
   dsimp only [Uq']; split_ifs with h
   · subst h; by_cases hm : z0 ∈ Uq c
     · rw [ceom hm]; omega
     · rw [eenm hm]; omega
   · exact hq1 c hc
 have hUq'_12 : ∀ c ∈ Cp ∩ Cq, 2 <= (Uq' c).card := fun c hc => by
   dsimp only [Uq']; rw [if_neg (fun h : c = c_bad => hcb_np (h ▸ (minp hc).1))]; exact hq12 c hc
 have hUq'_2 : ∀ c1 ∈ Cq, ∀ c2 ∈ Cq, c1 ≠ c2 ->
     (if c1 = c_bad \/ c2 = c_bad then Cq.card else Cq.card + 1) <= (Uq' c1 ∪ Uq' c2).card := fun c1 h1 c2 h2 hne => by
   have hsub : Uq c1 ∪ Uq c2 ⊆ insert z0 (Uq' c1 ∪ Uq' c2) := fun x hx => by
     by_cases hxz : x = z0; exact hxz ▸ mis _ _
     refine mim ?_
     rcases mump hx with hx1 | hx2
     · refine mul_ _ ?_; dsimp only [Uq']; split_ifs; exact memr ⟨hxz, hx1⟩; exact hx1
     · refine mur_ _ ?_; dsimp only [Uq']; split_ifs; exact memr ⟨hxz, hx2⟩; exact hx2
   split_ifs with hcb
   · have := hq2 c1 h1 c2 h2 hne; have := clc hsub; have := cil z0 (Uq' c1 ∪ Uq' c2); omega
   · push_neg at hcb; dsimp only [Uq']; rw [if_neg hcb.1, if_neg hcb.2]; exact hq2 c1 h1 c2 h2 hne
 obtain ⟨fp, hfp_inj, hfp_mem⟩ := hall_single Cp Up hp1 (fun c1 h1 c2 h2 hne => by have := hp2 c1 h1 c2 h2 hne; omega)
 let V : (↑Cp -> Fin 13) -> Fin 7 -> (Finset (Fin 13)) := fun f c =>
   if hp : c ∈ Cp then (Uq' c).erase (f ⟨c, hp⟩) else Uq' c
 have hV1 : ∀ (f : ↑Cp -> Fin 13) (c : Fin 7), c ∈ Cq -> 1 <= (V f c).card := fun f c hc => by
   dsimp only [V]; split_ifs with hp
   · have h2 := hUq'_12 c (minr ⟨hp, hc⟩)
     by_cases hm : f ⟨c, hp⟩ ∈ Uq' c
     · rw [ceom hm]; omega
     · rw [eenm hm]; omega
   · exact hUq'_1 c hc
 have hV2 : ∀ (f : ↑Cp -> Fin 13) (c1 c2 : Fin 7), c1 ∈ Cq -> c2 ∈ Cq -> c1 ≠ c2 ->
     Cq.card - 1 <= (V f c1 ∪ V f c2).card := fun f c1 c2 h1 h2 hne => by
   have hu : Uq' c1 ∪ Uq' c2 ⊆ (V f c1 ∪ V f c2) ∪
       ((if hp1 : c1 ∈ Cp then ({f ⟨c1, hp1⟩} : (Finset (Fin 13))) else ∅) ∪
        (if hp2 : c2 ∈ Cp then ({f ⟨c2, hp2⟩} : (Finset (Fin 13))) else ∅)) := fun x hx => by
     rcases mump hx with hx1 | hx2
     · by_cases hp1 : c1 ∈ Cp
       · by_cases heq : x = f ⟨c1, hp1⟩
         · exact mur_ _ (mul_ _ (by rw [dif_pos hp1, heq]; exact mss _))
         · exact mul_ _ (mul_ _ (by dsimp only [V]; rw [dif_pos hp1]; exact memr ⟨heq, hx1⟩))
       · exact mul_ _ (mul_ _ (by dsimp only [V]; rw [dif_neg hp1]; exact hx1))
     · by_cases hp2 : c2 ∈ Cp
       · by_cases heq : x = f ⟨c2, hp2⟩
         · exact mur_ _ (mur_ _ (by rw [dif_pos hp2, heq]; exact mss _))
         · exact mul_ _ (mur_ _ (by dsimp only [V]; rw [dif_pos hp2]; exact memr ⟨heq, hx2⟩))
       · exact mul_ _ (mur_ _ (by dsimp only [V]; rw [dif_neg hp2]; exact hx2))
   have hc1 := clc hu
   have hc2 := cul (V f c1 ∪ V f c2)
     ((if hp1 : c1 ∈ Cp then ({f ⟨c1, hp1⟩} : (Finset (Fin 13))) else ∅) ∪
      (if hp2 : c2 ∈ Cp then ({f ⟨c2, hp2⟩} : (Finset (Fin 13))) else ∅))
   have hc3 := cul (if hp1 : c1 ∈ Cp then ({f ⟨c1, hp1⟩} : (Finset (Fin 13))) else ∅)
     (if hp2 : c2 ∈ Cp then ({f ⟨c2, hp2⟩} : (Finset (Fin 13))) else ∅)
   have hq := hUq'_2 c1 h1 c2 h2 hne
   by_cases hcb : c1 = c_bad \/ c2 = c_bad
   · rw [if_pos hcb] at hq
     rcases hcb with rfl | rfl
     · have h0 : (if hp1 : c1 ∈ Cp then ({f ⟨c1, hp1⟩} : (Finset (Fin 13))) else ∅).card = 0 := by rw [dif_neg hcb_np]; simp
       have hb2 : (if hp2 : c2 ∈ Cp then ({f ⟨c2, hp2⟩} : (Finset (Fin 13))) else ∅).card <= 1 := by split_ifs <;> simp
       omega
     · have hb1 : (if hp1 : c1 ∈ Cp then ({f ⟨c1, hp1⟩} : (Finset (Fin 13))) else ∅).card <= 1 := by split_ifs <;> simp
       have h0 : (if hp2 : c2 ∈ Cp then ({f ⟨c2, hp2⟩} : (Finset (Fin 13))) else ∅).card = 0 := by rw [dif_neg hcb_np]; simp
       omega
   · rw [if_neg hcb] at hq
     have hb1 : (if hp1 : c1 ∈ Cp then ({f ⟨c1, hp1⟩} : (Finset (Fin 13))) else ∅).card <= 1 := by split_ifs <;> simp
     have hb2 : (if hp2 : c2 ∈ Cp then ({f ⟨c2, hp2⟩} : (Finset (Fin 13))) else ∅).card <= 1 := by split_ifs <;> simp
     omega
 have solve_with : ∀ (f : ↑Cp -> Fin 13), Function.Injective f -> (∀ c, f c ∈ Up c.1) ->
     Cq.card <= (Cq.biUnion (V f)).card ->
     ∃ (fp' : ↑Cp -> Fin 13) (fq : ↑Cq -> Fin 13),
       Function.Injective fp' /\ (∀ c, fp' c ∈ Up c.1) /\
       Function.Injective fq /\ (∀ c, fq c ∈ Uq c.1) /\
       (∀ (c : Fin 7) (hp : c ∈ Cp) (hq : c ∈ Cq), fp' ⟨c, hp⟩ ≠ fq ⟨c, hq⟩) /\
       fq ⟨c_bad, hcb_q⟩ ≠ z0 := fun f hfinj hfmem hbig => by
   have hhall_q : ∀ S : Finset ↑Cq, S.card <= (S.biUnion fun c => V f c.1).card := fun S => by
     by_cases h0 : S.card = 0; omega
     by_cases h1 : S.card = 1
     · obtain ⟨c, rfl⟩ := ce1p h1; rw [csing, singleton_biUnion]; exact hV1 f c.1 c.2
     by_cases hall : S.card < Cq.card
     · obtain ⟨c1, hc1⟩ := cp_p (by omega : 0 < S.card)
       obtain ⟨c2, hc2⟩ := cp_p (by rw [ceom hc1]; omega : 0 < (S.erase c1).card)
       have hne : c1.1 ≠ c2.1 := fun h => (memp hc2).1 (Subtype.ext h.symm)
       have hsub : V f c1.1 ∪ V f c2.1 ⊆ S.biUnion fun c => V f c.1 :=
         usub (sbum (fun c : ↑Cq => V f c.1) hc1)
           (sbum (fun c : ↑Cq => V f c.1) (mme hc2))
       have := hV2 f c1.1 c2.1 c1.2 c2.2 hne; have := clc hsub; omega
     · have hSle : S.card <= Cq.card := (clc (suniv S)).trans (by rw [cuniv, Fintype.card_coe])
       have hSeq : S = univ := eoscl (suniv S) (by rw [cuniv, Fintype.card_coe]; omega)
       have hbi : S.biUnion (fun c => V f c.1) = Cq.biUnion (V f) := by
         rw [hSeq]; ext x; simp only [mem_biUnion, mem_univ, true_and, Subtype.exists, exists_prop]
       rw [hbi]; omega
   obtain ⟨fq, hfq_inj, hfq_mem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective (fun c : ↑Cq => V f c.1)).mp hhall_q
   refine ⟨f, fq, hfinj, hfmem, hfq_inj, fun c => ?_, fun c hp hq hEq => ?_, ?_⟩
   · have hm := hfq_mem c; dsimp only [V] at hm; split_ifs at hm with hp
     · exact hUq'_sub c.1 (mme hm)
     · exact hUq'_sub c.1 hm
   · have hm := hfq_mem ⟨c, hq⟩; dsimp only [V] at hm; rw [dif_pos hp] at hm
     exact (memp hm).1 hEq.symm
   · have hm := hfq_mem ⟨c_bad, hcb_q⟩; dsimp only [V] at hm; rw [dif_neg hcb_np] at hm
     dsimp only [Uq'] at hm; rw [if_pos rfl] at hm; exact (memp hm).1
 by_cases hbig : Cq.card <= (Cq.biUnion (V fp)).card
 · exact solve_with fp hfp_inj hfp_mem hbig
 · let Y := Cq.biUnion (V fp)
   have hCq2 : 2 <= Cq.card := by
     by_contra hlt; rcases (by omega : Cq.card = 0 \/ Cq.card = 1) with h0 | h1
     · omega
     · obtain ⟨c0, h0eq⟩ := ce1p h1
       have h1' := hV1 fp c0 (h0eq ▸ mss c0)
       rw [h0eq, csing, singleton_biUnion] at hbig; omega
   have hYcard : Y.card = Cq.card - 1 := by
     obtain ⟨c1, hc1⟩ := cp_p (by omega : 0 < Cq.card)
     obtain ⟨c2, hc2⟩ := cp_p (by rw [ceom hc1]; omega : 0 < (Cq.erase c1).card)
     have hne := (memp hc2).1.symm; have hc2q := mme hc2
     have hsub : V fp c1 ∪ V fp c2 ⊆ Y := usub (sbum (V fp) hc1) (sbum (V fp) hc2q)
     have := hV2 fp c1 c2 hc1 hc2q hne; have := clc hsub; change ¬ Cq.card <= Y.card at hbig; omega
   have hother_in_Cp : ∀ c ∈ Cq.erase c_bad, ∃ hp : c ∈ Cp, fp ⟨c, hp⟩ ∈ Uq' c /\ fp ⟨c, hp⟩ ∉ Y := fun c hc => by
     have hne : c ≠ c_bad := (memp hc).1; have hcq := mme hc
     have hU2 := hUq'_2 c hcq c_bad hcb_q hne; rw [if_pos (Or.inr rfl)] at hU2
     have hcb_sub_Y : Uq' c_bad ⊆ Y := fun x hx =>
       mbur ⟨c_bad, hcb_q, by dsimp only [V]; rw [dif_neg hcb_np]; exact hx⟩
     have hcontra : Uq' c ⊆ Y -> False := fun hsub => by
       have := clc (usub hsub hcb_sub_Y); omega
     have hcCp : c ∈ Cp := by
       by_contra hnot
       exact hcontra (fun x hx => mbur ⟨c, hcq, by dsimp only [V]; rw [dif_neg hnot]; exact hx⟩)
     refine ⟨hcCp, ?_, ?_⟩
     · by_contra hnot
       exact hcontra (fun x hx => mbur ⟨c, hcq, by dsimp only [V]; rw [dif_pos hcCp, eenm hnot]; exact hx⟩)
     · intro hY
       refine hcontra fun x hx => ?_
       by_cases heq : x = fp ⟨c, hcCp⟩; exact heq ▸ hY
       exact mbur ⟨c, hcq, by dsimp only [V]; rw [dif_pos hcCp]; exact memr ⟨heq, hx⟩⟩
   have finish_swap : ∀ (c_star : Fin 7) (hcq : c_star ∈ Cq.erase c_bad) (hcp : c_star ∈ Cp)
       (fp' : ↑Cp -> Fin 13), Function.Injective fp' -> (∀ c, fp' c ∈ Up c.1) ->
       fp' ⟨c_star, hcp⟩ ≠ fp ⟨c_star, hcp⟩ ->
       (∀ (c : Fin 7) (hc : c ∈ Cp), c ∈ Cq -> c ≠ c_star -> fp' ⟨c, hc⟩ = fp ⟨c, hc⟩) ->
       ∃ (fp'' : ↑Cp -> Fin 13) (fq : ↑Cq -> Fin 13),
         Function.Injective fp'' /\ (∀ c, fp'' c ∈ Up c.1) /\
         Function.Injective fq /\ (∀ c, fq c ∈ Uq c.1) /\
         (∀ (c : Fin 7) (hp : c ∈ Cp) (hq : c ∈ Cq), fp'' ⟨c, hp⟩ ≠ fq ⟨c, hq⟩) /\
         fq ⟨c_bad, hcb_q⟩ ≠ z0 := fun c_star hcq hcp fp' hfp'_inj hfp'_mem hne_star hsame => by
     have hc_star_q : c_star ∈ Cq := mme hcq
     have ⟨_, hfp_in_Uq', hfp_notY⟩ := hother_in_Cp c_star hcq
     have hY_er : Y ⊆ (Cq.erase c_star).biUnion (V fp) := by
       by_cases h2 : Cq.card = 2
       · have her1 : (Cq.erase c_star).card = 1 := by rw [ceom hc_star_q, h2]
         obtain ⟨co, hoeq⟩ := ce1p her1
         have hcoq : co ∈ Cq := mme (hoeq ▸ mss co)
         have hsub : V fp co ⊆ Y := sbum (V fp) hcoq
         have hge := hV1 fp co hcoq
         have heq : V fp co = Y := eoscl hsub (by omega)
         rw [hoeq, singleton_biUnion, heq]
       · have her2 : 2 <= (Cq.erase c_star).card := by rw [ceom hc_star_q]; omega
         obtain ⟨ca, hca⟩ := cp_p (by omega : 0 < (Cq.erase c_star).card)
         obtain ⟨cb, hcb⟩ := cp_p (by rw [ceom hca]; omega : 0 < ((Cq.erase c_star).erase ca).card)
         have hneab := (memp hcb).1.symm; have hcb' := mme hcb
         have hcaq := mme hca; have hcbq := mme hcb'
         have hsub : V fp ca ∪ V fp cb ⊆ Y := usub (sbum (V fp) hcaq) (sbum (V fp) hcbq)
         have hge := hV2 fp ca cb hcaq hcbq hneab
         have heq : V fp ca ∪ V fp cb = Y := eoscl hsub (by omega)
         rw [← heq]; exact usub (sbum (V fp) hca) (sbum (V fp) hcb')
     have hY_sub : Y ⊆ Cq.biUnion (V fp') := fun y hy => by
       obtain ⟨c, hcer, hyc⟩ := mbup (hY_er hy)
       have hne := (memp hcer).1; have hcq' := mme hcer
       refine mbur ⟨c, hcq', ?_⟩
       dsimp only [V] at hyc ⊢; split_ifs at hyc ⊢ with hc
       · rw [hsame c hc hcq' hne]; exact hyc
       · exact hyc
     exact solve_with fp' hfp'_inj hfp'_mem (by
       have hfp_in : fp ⟨c_star, hcp⟩ ∈ Cq.biUnion (V fp') :=
         mbur ⟨c_star, hc_star_q, by
           dsimp only [V]; rw [dif_pos hcp]; exact memr ⟨hne_star.symm, hfp_in_Uq'⟩⟩
       have hsub : insert (fp ⟨c_star, hcp⟩) Y ⊆ Cq.biUnion (V fp') := isub hfp_in hY_sub
       have := clc hsub; rw [cinm hfp_notY, hYcard] at this; omega)
   have himg : (univ.image fp).card <= Cp.card := card_image_le.trans (by rw [cuniv, Fintype.card_coe])
   have finish_1swap : ∀ (c_star : Fin 7) (hcq : c_star ∈ Cq.erase c_bad) (hcp : c_star ∈ Cp) (x : Fin 13),
       x ∈ Up c_star -> x ∉ univ.image fp ->
       ∃ (fp'' : ↑Cp -> Fin 13) (fq : ↑Cq -> Fin 13),
         Function.Injective fp'' /\ (∀ c, fp'' c ∈ Up c.1) /\
         Function.Injective fq /\ (∀ c, fq c ∈ Uq c.1) /\
         (∀ (c : Fin 7) (hp : c ∈ Cp) (hq : c ∈ Cq), fp'' ⟨c, hp⟩ ≠ fq ⟨c, hq⟩) /\
         fq ⟨c_bad, hcb_q⟩ ≠ z0 := fun c_star hcq hcp x hx hxni => by
     let fp' : ↑Cp -> Fin 13 := fun c => if c.1 = c_star then x else fp c
     refine finish_swap c_star hcq hcp fp' (fun a b hEq => ?_) (fun c => ?_) ?_ (fun c hc _ hne => by dsimp only [fp']; rw [if_neg hne])
     · dsimp only [fp'] at hEq; by_cases ha : a.1 = c_star <;> by_cases hb : b.1 = c_star
       · exact Subtype.ext (ha.trans hb.symm)
       · rw [if_pos ha, if_neg hb] at hEq; exact absurd (hEq ▸ mem_image_of_mem fp (mem_univ b)) hxni
       · rw [if_neg ha, if_pos hb] at hEq; exact absurd (hEq.symm ▸ mem_image_of_mem fp (mem_univ a)) hxni
       · rw [if_neg ha, if_neg hb] at hEq; exact hfp_inj hEq
     · dsimp only [fp']; split_ifs with h; rw [h]; exact hx; exact hfp_mem c
     · dsimp only [fp']; rw [if_pos rfl]; intro hEq; exact hxni (hEq ▸ mem_image_of_mem fp (mem_univ (⟨c_star, hcp⟩ : ↑Cp)))
   by_cases h3 : 3 <= Cq.card
   · obtain ⟨c1, hc1⟩ := cp_p (by rw [ceom hcb_q]; omega : 0 < (Cq.erase c_bad).card)
     obtain ⟨c2, hc2⟩ := cp_p (by rw [ceom hc1, ceom hcb_q]; omega : 0 < ((Cq.erase c_bad).erase c1).card)
     have hne12 := (memp hc2).1.symm; have hc2' := mme hc2
     have hc1p := (hother_in_Cp c1 hc1).1; have hc2p := (hother_in_Cp c2 hc2').1
     have hU12 := hp2 c1 hc1p c2 hc2p hne12
     have hex : ((Up c1 ∪ Up c2) \ univ.image fp).Nonempty := by
       rw [← card_pos]; have := csdi (Up c1 ∪ Up c2) (univ.image fp)
       have : ((Up c1 ∪ Up c2) ∩ univ.image fp).card <= (univ.image fp).card := clc inter_subset_right; omega
     obtain ⟨x, hx⟩ := hex; obtain ⟨hxu, hxni⟩ := msdp hx
     rcases mump hxu with h1 | h2
     · exact finish_1swap c1 hc1 hc1p x h1 hxni
     · exact finish_1swap c2 hc2' hc2p x h2 hxni
   · obtain ⟨c1, hc1⟩ := cp_p (by rw [ceom hcb_q]; omega : 0 < (Cq.erase c_bad).card)
     have hc1p := (hother_in_Cp c1 hc1).1; have hc1q := mme hc1
     have hinter_eq : Cp ∩ Cq = {c1} := by
       ext k; simp only [mem_inter, mem_singleton]; constructor
       · rintro ⟨hkp, hkq⟩
         have hne : k ≠ c_bad := fun h => hcb_np (h ▸ hkp)
         have hmem : k ∈ Cq.erase c_bad := memr ⟨hne, hkq⟩
         have hcard1 : (Cq.erase c_bad).card = 1 := by rw [ceom hcb_q]; omega
         obtain ⟨a, ha⟩ := ce1p hcard1
         rw [ha, mem_singleton] at hmem hc1; exact hmem.trans hc1.symm
       · rintro rfl; exact ⟨hc1p, hc1q⟩
     have hUp1_ge2 : 2 <= (Up c1).card := by
       rcases hswap_ok with hge2 | hall2
       · rw [hinter_eq, csing] at hge2; omega
       · exact hall2 c1 (minr ⟨hc1p, hc1q⟩)
     by_cases hdir : ((Up c1) \ univ.image fp).Nonempty
     · obtain ⟨x, hx⟩ := hdir; obtain ⟨hx1, hxni⟩ := msdp hx
       exact finish_1swap c1 hc1 hc1p x hx1 hxni
     · have hpos_er : 0 < ((Up c1).erase (fp ⟨c1, hc1p⟩)).card := by
         have hm : fp ⟨c1, hc1p⟩ ∈ Up c1 := hfp_mem ⟨c1, hc1p⟩
         rw [ceom hm]; omega
       obtain ⟨y, hy⟩ := cp_p hpos_er
       have hyn1 : y ≠ fp ⟨c1, hc1p⟩ := (memp hy).1
       have hyUp1 : y ∈ Up c1 := mme hy
       have hyimg : y ∈ univ.image fp := by
         by_contra hnot; exact hdir ⟨y, msdr ⟨hyUp1, hnot⟩⟩
       obtain ⟨c2, _, hc2eq⟩ := mem_image.mp hyimg
       have hne12 : c1 ≠ c2.1 := fun h => hyn1 (hc2eq.symm.trans (congrArg fp (Subtype.ext h.symm)))
       have hc2_nq : c2.1 ∉ Cq := fun hq => by
         have : c2.1 ∈ Cp ∩ Cq := minr ⟨c2.2, hq⟩
         rw [hinter_eq, mem_singleton] at this; exact hne12 this.symm
       have hU12 := hp2 c1 hc1p c2.1 c2.2 hne12
       have hex : ((Up c1 ∪ Up c2.1) \ univ.image fp).Nonempty := by
         rw [← card_pos]; have := csdi (Up c1 ∪ Up c2.1) (univ.image fp)
         have : ((Up c1 ∪ Up c2.1) ∩ univ.image fp).card <= (univ.image fp).card := clc inter_subset_right; omega
       obtain ⟨x, hx⟩ := hex; obtain ⟨hxu, hxni⟩ := msdp hx
       rcases mump hxu with h1 | h2
       · exact finish_1swap c1 hc1 hc1p x h1 hxni
       · let fp' : ↑Cp -> Fin 13 := fun c => if c.1 = c1 then y else if c.1 = c2.1 then x else fp c
         refine finish_swap c1 hc1 hc1p fp' (fun a b hEq => ?_) (fun c => ?_) ?_ (fun c hc hcq' hne => ?_)
         · dsimp only [fp'] at hEq
           by_cases ha1 : a.1 = c1 <;> by_cases hb1 : b.1 = c1
           · exact Subtype.ext (ha1.trans hb1.symm)
           · rw [if_pos ha1, if_neg hb1] at hEq
             by_cases hb2 : b.1 = c2.1
             · rw [if_pos hb2] at hEq; exact absurd (hEq ▸ hyimg) hxni
             · rw [if_neg hb2] at hEq; exact absurd (congrArg Subtype.val (hfp_inj (hc2eq.trans hEq))) (Ne.symm hb2)
           · rw [if_neg ha1, if_pos hb1] at hEq
             by_cases ha2 : a.1 = c2.1
             · rw [if_pos ha2] at hEq; exact absurd (hEq.symm ▸ hyimg) hxni
             · rw [if_neg ha2] at hEq; exact absurd (congrArg Subtype.val (hfp_inj (hc2eq.trans hEq.symm))) (Ne.symm ha2)
           · rw [if_neg ha1, if_neg hb1] at hEq
             by_cases ha2 : a.1 = c2.1 <;> by_cases hb2 : b.1 = c2.1
             · exact Subtype.ext (ha2.trans hb2.symm)
             · rw [if_pos ha2, if_neg hb2] at hEq; exact absurd (hEq ▸ mem_image_of_mem fp (mem_univ b)) hxni
             · rw [if_neg ha2, if_pos hb2] at hEq; exact absurd (hEq.symm ▸ mem_image_of_mem fp (mem_univ a)) hxni
             · rw [if_neg ha2, if_neg hb2] at hEq; exact hfp_inj hEq
         · dsimp only [fp']; split_ifs with h1' h2'
           · rw [h1']; exact hyUp1
           · rw [h2']; exact h2
           · exact hfp_mem c
         · dsimp only [fp']; rw [if_pos rfl]; exact hyn1
         · dsimp only [fp']; rw [if_neg hne, if_neg (fun h : c = c2.1 => hc2_nq (h ▸ hcq'))]
lemma hall_three_vertex_ext (Cp Cq Cw : Finset (Fin 7))
   (h012 : ∀ c, c ∈ Cp -> c ∈ Cq -> c ∉ Cw)
   (fp : ↑Cp -> Fin 13) (fq : ↑Cq -> Fin 13)
   (Uw : Fin 7 -> (Finset (Fin 13)))
   (hw1 : ∀ c ∈ Cw, (if c ∈ Cp \/ c ∈ Cq then 2 else 1) <= (Uw c).card)
   (hw2 : ∀ c1 ∈ Cw, ∀ c2 ∈ Cw, c1 ≠ c2 -> Cw.card + 2 <= (Uw c1 ∪ Uw c2).card) :
   ∃ fw : ↑Cw -> Fin 13, Function.Injective fw /\ (∀ c, fw c ∈ Uw c.1) /\
     (∀ (c : Fin 7) (hp : c ∈ Cp) (hw : c ∈ Cw), fp ⟨c, hp⟩ ≠ fw ⟨c, hw⟩) /\
     (∀ (c : Fin 7) (hq : c ∈ Cq) (hw : c ∈ Cw), fq ⟨c, hq⟩ ≠ fw ⟨c, hw⟩) := by
 let V : Fin 7 -> (Finset (Fin 13)) := fun c =>
   if hp : c ∈ Cp then (Uw c).erase (fp ⟨c, hp⟩)
   else if hq : c ∈ Cq then (Uw c).erase (fq ⟨c, hq⟩) else Uw c
 have hV1 : ∀ c ∈ Cw, 1 <= (V c).card := fun c hc => by
   have h := hw1 c hc; dsimp only [V]; split_ifs with hp hq
   · rw [if_pos (Or.inl hp)] at h; by_cases hm : fp ⟨c, hp⟩ ∈ Uw c; rw [ceom hm]; omega; rw [eenm hm]; omega
   · rw [if_pos (Or.inr hq)] at h; by_cases hm : fq ⟨c, hq⟩ ∈ Uw c; rw [ceom hm]; omega; rw [eenm hm]; omega
   · rw [if_neg (by push_neg; exact ⟨hp, hq⟩)] at h; exact h
 have hV2 : ∀ c1 ∈ Cw, ∀ c2 ∈ Cw, c1 ≠ c2 -> Cw.card <= (V c1 ∪ V c2).card := fun c1 h1 c2 h2 hne => by
   let drop : Fin 7 -> (Finset (Fin 13)) := fun c =>
     if hp : c ∈ Cp then {fp ⟨c, hp⟩} else if hq : c ∈ Cq then {fq ⟨c, hq⟩} else ∅
   have hu : Uw c1 ∪ Uw c2 ⊆ (V c1 ∪ V c2) ∪ (drop c1 ∪ drop c2) := fun x hx => by
     have hstep : ∀ c, x ∈ Uw c -> x ∈ V c \/ x ∈ drop c := fun c hxc => by
       dsimp only [V, drop]; split_ifs with hp hq
       · by_cases heq : x = fp ⟨c, hp⟩; exact Or.inr (heq ▸ mss _); exact Or.inl (memr ⟨heq, hxc⟩)
       · by_cases heq : x = fq ⟨c, hq⟩; exact Or.inr (heq ▸ mss _); exact Or.inl (memr ⟨heq, hxc⟩)
       · exact Or.inl hxc
     rcases mump hx with hx1 | hx2
     · rcases hstep c1 hx1 with h | h; exact mul_ _ (mul_ _ h); exact mur_ _ (mul_ _ h)
     · rcases hstep c2 hx2 with h | h; exact mul_ _ (mur_ _ h); exact mur_ _ (mur_ _ h)
   have hdc : ∀ c, (drop c).card <= 1 := fun c => by dsimp only [drop]; split_ifs <;> simp
   have := clc hu; have := cul (V c1 ∪ V c2) (drop c1 ∪ drop c2)
   have := cul (drop c1) (drop c2); have := hdc c1; have := hdc c2; have := hw2 c1 h1 c2 h2 hne; omega
 obtain ⟨fw, hfw_inj, hfw_mem⟩ := hall_single Cw V hV1 hV2
 refine ⟨fw, hfw_inj, fun c => ?_, fun c hp hw hEq => ?_, fun c hq hw hEq => ?_⟩
 · have hm := hfw_mem c; dsimp only [V] at hm; split_ifs at hm <;> first | exact mme hm | exact hm
 · have hm := hfw_mem ⟨c, hw⟩; dsimp only [V] at hm; rw [dif_pos hp] at hm; exact (memp hm).1 hEq.symm
 · have hnp : c ∉ Cp := fun hp => h012 c hp hq hw
   have hm := hfw_mem ⟨c, hw⟩; dsimp only [V] at hm; rw [dif_neg hnp, dif_pos hq] at hm; exact (memp hm).1 hEq.symm
lemma mk_nb_three (e : P3Env) (R : Finset (Fin 7))
   {v0 v1 v2 : Fin 13} (h01 : v0 ≠ v1) (h02 : v0 ≠ v2) (h12 : v1 ≠ v2)
   (C0 C1 C2 : Finset (Fin 7)) (hC0R : C0 ⊆ R) (hC1R : C1 ⊆ R) (hC2R : C2 ⊆ R)
   (h012 : ∀ c, c ∈ C0 -> c ∈ C1 -> c ∉ C2)
   (h0S : ∀ c ∈ C0, v0 ∉ e.S c) (h1S : ∀ c ∈ C1, v1 ∉ e.S c) (h2S : ∀ c ∈ C2, v2 ∉ e.S c)
   (f0 : ↑C0 -> Fin 13) (hf0_inj : Function.Injective f0)
   (hf0_mem : ∀ c : ↑C0, f0 c ∈ ((e.L.filter fun x => x.card = 2 /\ v0 ∈ x).biUnion fun x => x.erase v0) \ e.S c.1)
   (f1 : ↑C1 -> Fin 13) (hf1_inj : Function.Injective f1)
   (hf1_mem : ∀ c : ↑C1, f1 c ∈ ((e.L.filter fun x => x.card = 2 /\ v1 ∈ x).biUnion fun x => x.erase v1) \ e.S c.1)
   (f2 : ↑C2 -> Fin 13) (hf2_inj : Function.Injective f2)
   (hf2_mem : ∀ c : ↑C2, f2 c ∈ ((e.L.filter fun x => x.card = 2 /\ v2 ∈ x).biUnion fun x => x.erase v2) \ e.S c.1)
   (hd01 : ∀ (c : Fin 7) (h0 : c ∈ C0) (h1 : c ∈ C1), f0 ⟨c, h0⟩ ≠ f1 ⟨c, h1⟩ /\ f0 ⟨c, h0⟩ ≠ v1 /\ f1 ⟨c, h1⟩ ≠ v0)
   (hd02 : ∀ (c : Fin 7) (h0 : c ∈ C0) (h2 : c ∈ C2), f0 ⟨c, h0⟩ ≠ f2 ⟨c, h2⟩ /\ f0 ⟨c, h0⟩ ≠ v2 /\ f2 ⟨c, h2⟩ ≠ v0)
   (hd12 : ∀ (c : Fin 7) (h1 : c ∈ C1) (h2 : c ∈ C2), f1 ⟨c, h1⟩ ≠ f2 ⟨c, h2⟩ /\ f1 ⟨c, h1⟩ ≠ v2 /\ f2 ⟨c, h2⟩ ≠ v1)
   (hnc01 : ∀ (c0 : ↑C0) (c1 : ↑C1), ¬ (f0 c0 = v1 /\ f1 c1 = v0))
   (hnc02 : ∀ (c0 : ↑C0) (c2 : ↑C2), ¬ (f0 c0 = v2 /\ f2 c2 = v0))
   (hnc12 : ∀ (c1 : ↑C1) (c2 : ↑C2), ¬ (f1 c1 = v2 /\ f2 c2 = v1)) :
   ∃ Nb : Fin 7 -> Finset (Finset (Fin 13)),
     (∀ c, Nb c ⊆ e.L.filter fun x => x.card = 2) /\
     (∀ c, ∀ e₁ ∈ Nb c, ∀ e₂ ∈ Nb c, e₁ ≠ e₂ -> Disjoint e₁ e₂) /\
     (∀ c, ∀ x ∈ Nb c, Disjoint x (e.S c)) /\
     (∀ c₁ c₂, c₁ ≠ c₂ -> Disjoint (Nb c₁) (Nb c₂)) /\
     (∀ c, c ∉ R -> Nb c = ∅) /\
     (∀ c ∈ C0, ∃ x ∈ Nb c, v0 ∈ x) /\
     (∀ c ∈ C1, ∃ x ∈ Nb c, v1 ∈ x) /\
     (∀ c ∈ C2, ∃ x ∈ Nb c, v2 ∈ x) /\
     (∀ c, c ∉ C0 -> c ∉ C1 -> c ∉ C2 -> Nb c = ∅) /\
     (∀ c, ∀ x ∈ Nb c, (∃ h : c ∈ C0, x = {v0, f0 ⟨c, h⟩}) \/ (∃ h : c ∈ C1, x = {v1, f1 ⟨c, h⟩}) \/ (∃ h : c ∈ C2, x = {v2, f2 ⟨c, h⟩})) := by
 let Nb : Fin 7 -> Finset (Finset (Fin 13)) := fun c =>
   (if h0 : c ∈ C0 then {{v0, f0 ⟨c, h0⟩}} else ∅) ∪
   (if h1 : c ∈ C1 then {{v1, f1 ⟨c, h1⟩}} else ∅) ∪
   (if h2 : c ∈ C2 then {{v2, f2 ⟨c, h2⟩}} else ∅)
 have hmem : ∀ c x, x ∈ Nb c ->
     (∃ h : c ∈ C0, x = {v0, f0 ⟨c, h⟩}) \/ (∃ h : c ∈ C1, x = {v1, f1 ⟨c, h⟩}) \/ (∃ h : c ∈ C2, x = {v2, f2 ⟨c, h⟩}) := fun c x hx => by
   dsimp only [Nb] at hx
   rcases mump hx with h01' | h2'
   · rcases mump h01' with h0' | h1'
     · split_ifs at h0' with h0; exact Or.inl ⟨h0, msmp h0'⟩; exact absurd h0' (nme x)
     · split_ifs at h1' with h1; exact Or.inr (Or.inl ⟨h1, msmp h1'⟩); exact absurd h1' (nme x)
   · split_ifs at h2' with h2; exact Or.inr (Or.inr ⟨h2, msmp h2'⟩); exact absurd h2' (nme x)
 have hedge : ∀ (v : Fin 13) (C : Finset (Fin 7)) (f : ↑C -> Fin 13),
     (∀ c ∈ C, v ∉ e.S c) ->
     (∀ c : ↑C, f c ∈ ((e.L.filter fun x => x.card = 2 /\ v ∈ x).biUnion fun x => x.erase v) \ e.S c.1) ->
     ∀ (c : Fin 7) (h : c ∈ C), ({v, f ⟨c, h⟩} : (Finset (Fin 13))) ∈ e.L /\ ({v, f ⟨c, h⟩} : (Finset (Fin 13))).card = 2 /\
       f ⟨c, h⟩ ≠ v /\ Disjoint ({v, f ⟨c, h⟩} : (Finset (Fin 13))) (e.S c) := fun v C f hvS hf c h => by
   have hX := msdp (hf ⟨c, h⟩)
   obtain ⟨hL, hc2, hne⟩ := edge_of_N2 e.L e.hlin hX.1
   refine ⟨hL, hc2, hne, dlp fun u hu huS => ?_⟩
   rcases mimp hu with rfl | hu'
   · exact hvS c h huS
   · rw [msmp hu'] at huS; exact hX.2 huS
 have he0 := hedge v0 C0 f0 h0S hf0_mem
 have he1 := hedge v1 C1 f1 h1S hf1_mem
 have he2 := hedge v2 C2 f2 h2S hf2_mem
 have hpair_dj : ∀ {a b x y : Fin 13}, a ≠ b -> x ≠ y -> x ≠ b -> y ≠ a -> Disjoint ({a, x} : (Finset (Fin 13))) {b, y} :=
   fun hab hxy hxb hya => dlp fun u hu1 hu2 => by
     rcases mimp hu1 with rfl | hu1' <;> rcases mimp hu2 with h | hu2'
     · exact hab h
     · exact hya (msmp hu2').symm
     · exact hxb ((msmp hu1').symm.trans h)
     · exact hxy ((msmp hu1').symm.trans (msmp hu2'))
 have hpair_ne : ∀ {a b x y : Fin 13}, a ≠ b -> ¬ (x = b /\ y = a) -> ({a, x} : (Finset (Fin 13))) ≠ {b, y} :=
   fun {a b x y} hab hnc hEq => by
     have ha : a ∈ ({b, y} : (Finset (Fin 13))) := hEq ▸ mis a {x}
     have hb : b ∈ ({a, x} : (Finset (Fin 13))) := hEq.symm ▸ mis b {y}
     rcases mimp ha with h | h; exact hab h
     rcases mimp hb with h' | h'; exact hab h'.symm
     exact hnc ⟨(msmp h').symm, (msmp h).symm⟩
 have hsame_inj : ∀ {v : Fin 13} {C : Finset (Fin 7)} {f : ↑C -> Fin 13},
     Function.Injective f -> (∀ (c : Fin 7) (h : c ∈ C), f ⟨c, h⟩ ≠ v) ->
     ∀ {c1 c2 : Fin 7} (h1 : c1 ∈ C) (h2 : c2 ∈ C), c1 ≠ c2 -> ({v, f ⟨c1, h1⟩} : (Finset (Fin 13))) ≠ {v, f ⟨c2, h2⟩} :=
   fun {v C f} hfinj hfne {c1 c2} h1 h2 hne hEq => by
     have hm : f ⟨c1, h1⟩ ∈ ({v, f ⟨c2, h2⟩} : (Finset (Fin 13))) := hEq ▸ mim (mss _)
     rcases mimp hm with h | h
     · exact hfne _ h1 h
     · exact hne (congrArg Subtype.val (hfinj (msmp h)))
 refine ⟨Nb, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hmem⟩
 · intro c x hx; rcases hmem c x hx with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩
   · exact mfr ⟨(he0 c h).1, (he0 c h).2.1⟩
   · exact mfr ⟨(he1 c h).1, (he1 c h).2.1⟩
   · exact mfr ⟨(he2 c h).1, (he2 c h).2.1⟩
 · intro c e1 h1 e2 h2 hne
   rcases hmem c e1 h1 with ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
     rcases hmem c e2 h2 with ⟨b, rfl⟩ | ⟨b, rfl⟩ | ⟨b, rfl⟩
   · exact absurd rfl hne
   · have ⟨x1, x2, x3⟩ := hd01 c a b; exact hpair_dj h01 x1 x2 x3
   · have ⟨x1, x2, x3⟩ := hd02 c a b; exact hpair_dj h02 x1 x2 x3
   · have ⟨x1, x2, x3⟩ := hd01 c b a; exact (hpair_dj h01 x1 x2 x3).symm
   · exact absurd rfl hne
   · have ⟨x1, x2, x3⟩ := hd12 c a b; exact hpair_dj h12 x1 x2 x3
   · have ⟨x1, x2, x3⟩ := hd02 c b a; exact (hpair_dj h02 x1 x2 x3).symm
   · have ⟨x1, x2, x3⟩ := hd12 c b a; exact (hpair_dj h12 x1 x2 x3).symm
   · exact absurd rfl hne
 · intro c x hx; rcases hmem c x hx with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩
   · exact (he0 c h).2.2.2
   · exact (he1 c h).2.2.2
   · exact (he2 c h).2.2.2
 · intro c1 c2 hne; refine dlp fun x h1 h2 => ?_
   rcases hmem c1 x h1 with ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
     rcases hmem c2 _ h2 with ⟨b, hEq⟩ | ⟨b, hEq⟩ | ⟨b, hEq⟩
   · exact hsame_inj hf0_inj (fun c h => (he0 c h).2.2.1) a b hne hEq
   · exact hpair_ne h01 (hnc01 ⟨c1, a⟩ ⟨c2, b⟩) hEq
   · exact hpair_ne h02 (hnc02 ⟨c1, a⟩ ⟨c2, b⟩) hEq
   · exact hpair_ne h01 (hnc01 ⟨c2, b⟩ ⟨c1, a⟩) hEq.symm
   · exact hsame_inj hf1_inj (fun c h => (he1 c h).2.2.1) a b hne hEq
   · exact hpair_ne h12 (hnc12 ⟨c1, a⟩ ⟨c2, b⟩) hEq
   · exact hpair_ne h02 (hnc02 ⟨c2, b⟩ ⟨c1, a⟩) hEq.symm
   · exact hpair_ne h12 (hnc12 ⟨c2, b⟩ ⟨c1, a⟩) hEq.symm
   · exact hsame_inj hf2_inj (fun c h => (he2 c h).2.2.1) a b hne hEq
 · intro c hcR; rw [eq_empty_iff_forall_notMem]; intro x hx
   rcases hmem c x hx with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
   · exact hcR (hC0R h)
   · exact hcR (hC1R h)
   · exact hcR (hC2R h)
 · intro c hc; exact ⟨{v0, f0 ⟨c, hc⟩}, by dsimp only [Nb]; exact mul_ _ (mul_ _ (by rw [dif_pos hc]; exact mss _)), mis _ _⟩
 · intro c hc; exact ⟨{v1, f1 ⟨c, hc⟩}, by dsimp only [Nb]; exact mul_ _ (mur_ _ (by rw [dif_pos hc]; exact mss _)), mis _ _⟩
 · intro c hc; exact ⟨{v2, f2 ⟨c, hc⟩}, by dsimp only [Nb]; exact mur_ _ (by rw [dif_pos hc]; exact mss _), mis _ _⟩
 · intro c h0 h1 h2; rw [eq_empty_iff_forall_notMem]; intro x hx
   rcases hmem c x hx with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
   · exact h0 h
   · exact h1 h
   · exact h2 h
lemma add_edge_to_color (e : P3Env) (R : Finset (Fin 7))
   (Nb : Fin 7 -> Finset (Finset (Fin 13)))
   (h1 : ∀ c, Nb c ⊆ e.L.filter fun x => x.card = 2)
   (h2 : ∀ c, ∀ e₁ ∈ Nb c, ∀ e₂ ∈ Nb c, e₁ ≠ e₂ -> Disjoint e₁ e₂)
   (h3 : ∀ c, ∀ x ∈ Nb c, Disjoint x (e.S c))
   (h4 : ∀ c₁ c₂, c₁ ≠ c₂ -> Disjoint (Nb c₁) (Nb c₂))
   (h5 : ∀ c, c ∉ R -> Nb c = ∅)
   {c0 : Fin 7} (hc0R : c0 ∈ R)
   {a b : Fin 13} (hab : a ≠ b) (hLab : ({a, b} : (Finset (Fin 13))) ∈ e.L)
   (hdjS : Disjoint ({a, b} : (Finset (Fin 13))) (e.S c0))
   (hdj_c0 : ∀ x ∈ Nb c0, Disjoint ({a, b} : (Finset (Fin 13))) x)
   (hnot_used : ∀ c, ({a, b} : (Finset (Fin 13))) ∉ Nb c) :
   ∃ Nb' : Fin 7 -> Finset (Finset (Fin 13)),
     (∀ c, Nb' c ⊆ e.L.filter fun x => x.card = 2) /\
     (∀ c, ∀ e₁ ∈ Nb' c, ∀ e₂ ∈ Nb' c, e₁ ≠ e₂ -> Disjoint e₁ e₂) /\
     (∀ c, ∀ x ∈ Nb' c, Disjoint x (e.S c)) /\
     (∀ c₁ c₂, c₁ ≠ c₂ -> Disjoint (Nb' c₁) (Nb' c₂)) /\
     (∀ c, c ∉ R -> Nb' c = ∅) /\
     (∀ c, Nb c ⊆ Nb' c) /\
     ({a, b} : (Finset (Fin 13))) ∈ Nb' c0 /\
     (∀ c, Nb' c = if c = c0 then insert ({a, b} : (Finset (Fin 13))) (Nb c) else Nb c) := by
 let Nb' : Fin 7 -> Finset (Finset (Fin 13)) := fun c => if c = c0 then insert ({a, b} : (Finset (Fin 13))) (Nb c) else Nb c
 refine ⟨Nb', ?_, ?_, ?_, ?_, ?_, fun c => by dsimp only [Nb']; split_ifs; exact subset_insert _ _; exact Subset.rfl, by dsimp only [Nb']; rw [if_pos rfl]; exact mis _ _, fun _ => rfl⟩
 · intro c x hx; dsimp only [Nb'] at hx; split_ifs at hx with h
   · rcases mimp hx with rfl | hx'; exact mfr ⟨hLab, cpair hab⟩; exact h1 c hx'
   · exact h1 c hx
 · intro c e1 he1 e2 he2 hne; dsimp only [Nb'] at he1 he2; split_ifs at he1 he2 with h
   · subst h; rcases mimp he1 with rfl | h1' <;> rcases mimp he2 with rfl | h2'
     · exact absurd rfl hne
     · exact hdj_c0 e2 h2'
     · exact (hdj_c0 e1 h1').symm
     · exact h2 c e1 h1' e2 h2' hne
   · exact h2 c e1 he1 e2 he2 hne
 · intro c x hx; dsimp only [Nb'] at hx; split_ifs at hx with h
   · subst h; rcases mimp hx with rfl | hx'; exact hdjS; exact h3 c x hx'
   · exact h3 c x hx
 · intro c1 c2 hne; refine dlp fun x hx1 hx2 => ?_
   dsimp only [Nb'] at hx1 hx2; split_ifs at hx1 with h1' <;> split_ifs at hx2 with h2'
   · exact hne (h1'.trans h2'.symm)
   · rcases mimp hx1 with rfl | hx1'; exact hnot_used c2 hx2; exact dl_p (h4 c1 c2 hne) hx1' hx2
   · rcases mimp hx2 with rfl | hx2'; exact hnot_used c1 hx1; exact dl_p (h4 c1 c2 hne) hx1 hx2'
   · exact dl_p (h4 c1 c2 hne) hx1 hx2
 · intro c hcR; dsimp only [Nb']; rw [if_neg (fun h : c = c0 => hcR (h ▸ hc0R))]; exact h5 c hcR
lemma hall_two_general (Cp Cq : Finset (Fin 7))
   (Up Uq : Fin 7 -> (Finset (Fin 13)))
   (hp1 : ∀ c ∈ Cp, 1 <= (Up c).card)
   (hp2 : ∀ c1 ∈ Cp, ∀ c2 ∈ Cp, c1 ≠ c2 -> Cp.card + 1 <= (Up c1 ∪ Up c2).card)
   (hq1 : ∀ c ∈ Cq, 1 <= (Uq c).card)
   (hq2 : ∀ c1 ∈ Cq, ∀ c2 ∈ Cq, c1 ≠ c2 -> Cq.card + 1 <= (Uq c1 ∪ Uq c2).card)
   (hno_eq1 : ∀ c ∈ Cp ∩ Cq, ¬ (Up c = Uq c /\ (Up c).card = 1)) :
   ∃ (fp : ↑Cp -> Fin 13) (fq : ↑Cq -> Fin 13),
     Function.Injective fp /\ (∀ c, fp c ∈ Up c.1) /\
     Function.Injective fq /\ (∀ c, fq c ∈ Uq c.1) /\
     ∀ (c : Fin 7) (hp : c ∈ Cp) (hq : c ∈ Cq), fp ⟨c, hp⟩ ≠ fq ⟨c, hq⟩ := by
 by_cases hq12 : ∀ c ∈ Cp ∩ Cq, 2 <= (Uq c).card
 · exact hall_two_vertex_match Cp Cq Up Uq hp1 hp2 hq1 hq12 hq2
 · push Not at hq12
   obtain ⟨c1, hc1_in, hc1_lt⟩ := hq12
   have hc1p := (minp hc1_in).1; have hc1q := (minp hc1_in).2
   have hc1_eq1 : (Uq c1).card = 1 := by have := hq1 c1 hc1q; omega
   obtain ⟨z1, hz1_eq⟩ := ce1p hc1_eq1
   let Up' : Fin 7 -> (Finset (Fin 13)) := fun c => if c = c1 then (Up c).erase z1 else Up c
   have hUp'_1 : ∀ c ∈ Cp, 1 <= (Up' c).card := fun c hc => by
     dsimp only [Up']; split_ifs with h
     · subst h
       by_cases hmem : z1 ∈ Up c
       · by_cases hsz1 : (Up c).card = 1
         · obtain ⟨a, ha⟩ := ce1p hsz1
           have haz : a = z1 := (msmp (ha ▸ hmem)).symm
           exact absurd ⟨by rw [ha, haz, hz1_eq], hsz1⟩ (hno_eq1 c hc1_in)
         · have := hp1 c hc; rw [ceom hmem]; omega
       · rw [eenm hmem]; exact hp1 c hc
     · exact hp1 c hc
   have hUp'_2 : ∀ ca ∈ Cp, ∀ cb ∈ Cp, ca ≠ cb -> Cp.card <= (Up' ca ∪ Up' cb).card := fun ca ha cb hb hne => by
     have hsub : Up ca ∪ Up cb ⊆ insert z1 (Up' ca ∪ Up' cb) := fun x hx => by
       by_cases hxz : x = z1; exact hxz ▸ mis _ _
       refine mim ?_
       rcases mump hx with h | h
       · exact mul_ _ (by dsimp only [Up']; split_ifs; exact memr ⟨hxz, h⟩; exact h)
       · exact mur_ _ (by dsimp only [Up']; split_ifs; exact memr ⟨hxz, h⟩; exact h)
     have := hp2 ca ha cb hb hne; have := clc hsub; have := cil z1 (Up' ca ∪ Up' cb); omega
   obtain ⟨fp, hfp_inj, hfp_mem⟩ := hall_single Cp Up' hUp'_1 hUp'_2
   have hfp_c1_ne : fp ⟨c1, hc1p⟩ ≠ z1 := by
     have hm := hfp_mem ⟨c1, hc1p⟩; dsimp only [Up'] at hm; rw [if_pos rfl] at hm; exact (memp hm).1
   let Cq' := Cq.erase c1
   have hUq_other : ∀ c ∈ Cq', Cq'.card + 1 <= ((Uq c).erase z1).card := fun c hc => by
     have hne : c1 ≠ c := (memp hc).1.symm
     have hu := hq2 c1 hc1q c (mme hc) hne
     have hsub : Uq c1 ∪ Uq c ⊆ insert z1 ((Uq c).erase z1) := fun x hx => by
       by_cases hxz : x = z1; exact hxz ▸ mis _ _
       rcases mump hx with h | h
       · rw [hz1_eq, mem_singleton] at h; exact absurd h hxz
       · exact mim (memr ⟨hxz, h⟩)
     have hpos : 1 <= Cq.card := cp_r ⟨c1, hc1q⟩
     have := clc hsub; have := cil z1 ((Uq c).erase z1); dsimp only [Cq']; rw [ceom hc1q]; omega
   let V : Fin 7 -> (Finset (Fin 13)) := fun c => if hp : c ∈ Cp then ((Uq c).erase z1).erase (fp ⟨c, hp⟩) else (Uq c).erase z1
   have hV_big : ∀ c ∈ Cq', Cq'.card <= (V c).card := fun c hc => by
     have hb := hUq_other c hc; dsimp only [V]; split_ifs with hp
     · by_cases hm : fp ⟨c, hp⟩ ∈ (Uq c).erase z1; rw [ceom hm]; omega; rw [eenm hm]; omega
     · omega
   obtain ⟨fq', hfq'_inj, hfq'_mem⟩ := hall_single Cq' V
     (fun c hc => by have := hV_big c hc; have := cp_r ⟨c, hc⟩; omega)
     (fun ca ha _ _ _ => (hV_big ca ha).trans (clc subset_union_left))
   let fq : ↑Cq -> Fin 13 := fun c => if h : c.1 = c1 then z1 else fq' ⟨c.1, memr ⟨h, c.2⟩⟩
   refine ⟨fp, fq, hfp_inj, fun c => by have hm := hfp_mem c; dsimp only [Up'] at hm; split_ifs at hm; exact mme hm; exact hm,
     fun a b hEq => ?_, fun c => ?_, fun c hp hq hEq => ?_⟩
   · dsimp only [fq] at hEq
     by_cases ha : a.1 = c1 <;> by_cases hb : b.1 = c1
     · exact Subtype.ext (ha.trans hb.symm)
     · rw [dif_pos ha, dif_neg hb] at hEq
       have hm := hfq'_mem ⟨b.1, memr ⟨hb, b.2⟩⟩; dsimp only [V] at hm
       split_ifs at hm
       · exact absurd hEq.symm (memp (mme hm)).1
       · exact absurd hEq.symm (memp hm).1
     · rw [dif_neg ha, dif_pos hb] at hEq
       have hm := hfq'_mem ⟨a.1, memr ⟨ha, a.2⟩⟩; dsimp only [V] at hm
       split_ifs at hm
       · exact absurd hEq (memp (mme hm)).1
       · exact absurd hEq (memp hm).1
     · rw [dif_neg ha, dif_neg hb] at hEq
       exact Subtype.ext (congrArg (fun x : ↑Cq' => x.1) (hfq'_inj hEq))
   · dsimp only [fq]; split_ifs with h
     · rw [h, hz1_eq]; exact mss z1
     · have hm := hfq'_mem ⟨c.1, memr ⟨h, c.2⟩⟩; dsimp only [V] at hm
       split_ifs at hm
       · exact mme (mme hm)
       · exact mme hm
   · dsimp only [fq] at hEq; split_ifs at hEq with h
     · subst h; exact hfp_c1_ne hEq
     · have hm := hfq'_mem ⟨c, memr ⟨h, hq⟩⟩; dsimp only [V] at hm; rw [dif_pos hp] at hm
       exact (memp hm).1 hEq.symm
lemma hall_three_general (C0 C1 C2 : Finset (Fin 7))
   (h012 : ∀ c, c ∈ C0 -> c ∈ C1 -> c ∉ C2)
   (U0 U1 U2 : Fin 7 -> (Finset (Fin 13)))
   (h0_1 : ∀ c ∈ C0, 1 <= (U0 c).card)
   (h0_2 : ∀ c1 ∈ C0, ∀ c2 ∈ C0, c1 ≠ c2 -> C0.card + 1 <= (U0 c1 ∪ U0 c2).card)
   (h1_1 : ∀ c ∈ C1, 1 <= (U1 c).card)
   (h1_2 : ∀ c1 ∈ C1, ∀ c2 ∈ C1, c1 ≠ c2 -> C1.card + 1 <= (U1 c1 ∪ U1 c2).card)
   (h2_1 : ∀ c ∈ C2, 1 <= (U2 c).card)
   (h2_2 : ∀ c1 ∈ C2, ∀ c2 ∈ C2, c1 ≠ c2 -> C2.card + 2 <= (U2 c1 ∪ U2 c2).card)
   (hne01 : ∀ c ∈ C0 ∩ C1, ¬ (U0 c = U1 c /\ (U0 c).card = 1))
   (hne02 : ∀ c ∈ C0 ∩ C2, ¬ (U0 c = U2 c /\ (U0 c).card = 1))
   (hne12 : ∀ c ∈ C1 ∩ C2, ¬ (U1 c = U2 c /\ (U1 c).card = 1))
   (hno_chain : ∀ c ∈ C2, (U2 c).card = 1 ->
     (c ∈ C1 -> 2 <= (C0 ∩ C1).card \/ ∀ k ∈ C0 ∩ C1, 2 <= (U0 k).card) /\
     (c ∈ C0 -> 2 <= (C0 ∩ C1).card \/ ∀ k ∈ C0 ∩ C1, 2 <= (U1 k).card)) :
   ∃ (f0 : ↑C0 -> Fin 13) (f1 : ↑C1 -> Fin 13) (f2 : ↑C2 -> Fin 13),
     Function.Injective f0 /\ (∀ c, f0 c ∈ U0 c.1) /\
     Function.Injective f1 /\ (∀ c, f1 c ∈ U1 c.1) /\
     Function.Injective f2 /\ (∀ c, f2 c ∈ U2 c.1) /\
     (∀ (c : Fin 7) (h0 : c ∈ C0) (h1 : c ∈ C1), f0 ⟨c, h0⟩ ≠ f1 ⟨c, h1⟩) /\
     (∀ (c : Fin 7) (h0 : c ∈ C0) (h2 : c ∈ C2), f0 ⟨c, h0⟩ ≠ f2 ⟨c, h2⟩) /\
     (∀ (c : Fin 7) (h1 : c ∈ C1) (h2 : c ∈ C2), f1 ⟨c, h1⟩ ≠ f2 ⟨c, h2⟩) := by
 by_cases h2_ge2 : ∀ c ∈ C2, c ∈ C0 \/ c ∈ C1 -> 2 <= (U2 c).card
 · obtain ⟨f0, f1, hf0_inj, hf0_mem, hf1_inj, hf1_mem, hd01⟩ :=
     hall_two_general C0 C1 U0 U1 h0_1 h0_2 h1_1 h1_2 hne01
   obtain ⟨f2, hf2_inj, hf2_mem, hd02, hd12⟩ :=
     hall_three_vertex_ext C0 C1 C2 h012 f0 f1 U2
       (fun c hc => by split_ifs with h; exact h2_ge2 c hc h; exact h2_1 c hc) h2_2
   exact ⟨f0, f1, f2, hf0_inj, hf0_mem, hf1_inj, hf1_mem, hf2_inj, hf2_mem, hd01, hd02, hd12⟩
 · push Not at h2_ge2
   obtain ⟨c2, hc2_in, hc2_sh, hc2_lt⟩ := h2_ge2
   have hc2_eq1 : (U2 c2).card = 1 := by have := h2_1 c2 hc2_in; omega
   obtain ⟨z2, hz2_eq⟩ := ce1p hc2_eq1
   have solve_side : ∀ (Ca Cb : Finset (Fin 7)) (Ua Ub : Fin 7 -> (Finset (Fin 13))),
       (∀ c, c ∈ Ca -> c ∈ Cb -> c ∉ C2) ->
       (∀ c ∈ Ca, 1 <= (Ua c).card) -> (∀ c1 ∈ Ca, ∀ c2' ∈ Ca, c1 ≠ c2' -> Ca.card + 1 <= (Ua c1 ∪ Ua c2').card) ->
       (∀ c ∈ Cb, 1 <= (Ub c).card) -> (∀ c1 ∈ Cb, ∀ c2' ∈ Cb, c1 ≠ c2' -> Cb.card + 1 <= (Ub c1 ∪ Ub c2').card) ->
       (∀ c ∈ Ca ∩ Cb, ¬ (Ua c = Ub c /\ (Ua c).card = 1)) ->
       c2 ∈ Cb -> c2 ∉ Ca -> ¬ (Ub c2 = U2 c2 /\ (Ub c2).card = 1) ->
       (2 <= (Ca ∩ Cb).card \/ ∀ k ∈ Ca ∩ Cb, 2 <= (Ua k).card) ->
       ∃ (fa : ↑Ca -> Fin 13) (fb : ↑Cb -> Fin 13) (f2 : ↑C2 -> Fin 13),
         Function.Injective fa /\ (∀ c, fa c ∈ Ua c.1) /\
         Function.Injective fb /\ (∀ c, fb c ∈ Ub c.1) /\
         Function.Injective f2 /\ (∀ c, f2 c ∈ U2 c.1) /\
         (∀ (c : Fin 7) (ha : c ∈ Ca) (hb : c ∈ Cb), fa ⟨c, ha⟩ ≠ fb ⟨c, hb⟩) /\
         (∀ (c : Fin 7) (ha : c ∈ Ca) (h2 : c ∈ C2), fa ⟨c, ha⟩ ≠ f2 ⟨c, h2⟩) /\
         (∀ (c : Fin 7) (hb : c ∈ Cb) (h2 : c ∈ C2), fb ⟨c, hb⟩ ≠ f2 ⟨c, h2⟩) :=
     fun Ca Cb Ua Ub hab2 ha1 ha2 hb1 hb2 hneab hc2b hc2na hneb2 hsw => by
       have hpair_ab : ∃ (fa : ↑Ca -> Fin 13) (fb : ↑Cb -> Fin 13),
           Function.Injective fa /\ (∀ c, fa c ∈ Ua c.1) /\
           Function.Injective fb /\ (∀ c, fb c ∈ Ub c.1) /\
           (∀ (c : Fin 7) (ha : c ∈ Ca) (hb : c ∈ Cb), fa ⟨c, ha⟩ ≠ fb ⟨c, hb⟩) /\
           fb ⟨c2, hc2b⟩ ≠ z2 := by
         by_cases hb12 : ∀ c ∈ Ca ∩ Cb, 2 <= (Ub c).card
         · by_cases hz2_in : z2 ∈ Ub c2
           · have hb_c2_ge2 : 2 <= (Ub c2).card := by
               have h1 := hb1 c2 hc2b; by_contra hlt
               obtain ⟨a, ha⟩ := ce1p (by omega : (Ub c2).card = 1)
               have haz : a = z2 := (msmp (ha ▸ hz2_in)).symm
               exact hneb2 ⟨by rw [ha, haz, hz2_eq], by omega⟩
             exact hall_two_vertex_match_avoid1 Ca Cb Ua Ub ha1 ha2 hb1 hb12 hb2 hc2b hc2na z2 hb_c2_ge2 hsw
           · obtain ⟨fa, fb, h1, h2, h3, h4, h5⟩ := hall_two_vertex_match Ca Cb Ua Ub ha1 ha2 hb1 hb12 hb2
             exact ⟨fa, fb, h1, h2, h3, h4, h5, fun hEq => hz2_in (hEq ▸ h4 ⟨c2, hc2b⟩)⟩
         ·
           push Not at hb12
           obtain ⟨c1, hc1_in, hc1_lt⟩ := hb12
           have hc1a := (minp hc1_in).1; have hc1b := (minp hc1_in).2
           have hc1_ne2 : c1 ≠ c2 := fun h => hc2na (h ▸ hc1a)
           have hc1_eq1 : (Ub c1).card = 1 := by have := hb1 c1 hc1b; omega
           obtain ⟨z1, hz1_eq⟩ := ce1p hc1_eq1
           let Ua' : Fin 7 -> (Finset (Fin 13)) := fun c => if c = c1 then (Ua c).erase z1 else Ua c
           have hUa'_1 : ∀ c ∈ Ca, 1 <= (Ua' c).card := fun c hc => by
             dsimp only [Ua']; split_ifs with h
             · subst h; by_cases hm : z1 ∈ Ua c
               · by_cases hsz1 : (Ua c).card = 1
                 · obtain ⟨a, ha⟩ := ce1p hsz1
                   have haz : a = z1 := (msmp (ha ▸ hm)).symm
                   exact absurd ⟨by rw [ha, haz, hz1_eq], hsz1⟩ (hneab c hc1_in)
                 · have := ha1 c hc; rw [ceom hm]; omega
               · rw [eenm hm]; exact ha1 c hc
             · exact ha1 c hc
           have hUa'_2 : ∀ ca ∈ Ca, ∀ cb ∈ Ca, ca ≠ cb -> Ca.card <= (Ua' ca ∪ Ua' cb).card := fun ca ha cb hb hne => by
             have hsub : Ua ca ∪ Ua cb ⊆ insert z1 (Ua' ca ∪ Ua' cb) := fun x hx => by
               by_cases hxz : x = z1; exact hxz ▸ mis _ _
               refine mim ?_
               rcases mump hx with h | h
               · exact mul_ _ (by dsimp only [Ua']; split_ifs; exact memr ⟨hxz, h⟩; exact h)
               · exact mur_ _ (by dsimp only [Ua']; split_ifs; exact memr ⟨hxz, h⟩; exact h)
             have := ha2 ca ha cb hb hne; have := clc hsub; have := cil z1 (Ua' ca ∪ Ua' cb); omega
           obtain ⟨fa, hfa_inj, hfa_mem⟩ := hall_single Ca Ua' hUa'_1 hUa'_2
           have hfa_c1_ne : fa ⟨c1, hc1a⟩ ≠ z1 := by
             have hm := hfa_mem ⟨c1, hc1a⟩; dsimp only [Ua'] at hm; rw [if_pos rfl] at hm; exact (memp hm).1
           let Cb' := Cb.erase c1
           have hUb_other : ∀ c ∈ Cb', Cb'.card + 1 <= ((Ub c).erase z1).card := fun c hc => by
             have hu := hb2 c1 hc1b c (mme hc) (memp hc).1.symm
             have hsub : Ub c1 ∪ Ub c ⊆ insert z1 ((Ub c).erase z1) := fun x hx => by
               by_cases hxz : x = z1; exact hxz ▸ mis _ _
               rcases mump hx with h | h
               · rw [hz1_eq, mem_singleton] at h; exact absurd h hxz
               · exact mim (memr ⟨hxz, h⟩)
             have hpos : 1 <= Cb.card := cp_r ⟨c1, hc1b⟩
             have := clc hsub; have := cil z1 ((Ub c).erase z1); dsimp only [Cb']; rw [ceom hc1b]; omega
           let V : Fin 7 -> (Finset (Fin 13)) := fun c =>
             if c = c2 then ((Ub c).erase z1).erase z2
             else if ha : c ∈ Ca then ((Ub c).erase z1).erase (fa ⟨c, ha⟩) else (Ub c).erase z1
           have hV_big : ∀ c ∈ Cb', Cb'.card <= (V c).card := fun c hc => by
             have hb := hUb_other c hc; dsimp only [V]; split_ifs with h2 ha
             · by_cases hm : z2 ∈ (Ub c).erase z1; rw [ceom hm]; omega; rw [eenm hm]; omega
             · by_cases hm : fa ⟨c, ha⟩ ∈ (Ub c).erase z1; rw [ceom hm]; omega; rw [eenm hm]; omega
             · omega
           obtain ⟨fb', hfb'_inj, hfb'_mem⟩ := hall_single Cb' V
             (fun c hc => by have := hV_big c hc; have := cp_r ⟨c, hc⟩; omega)
             (fun ca ha _ _ _ => (hV_big ca ha).trans (clc subset_union_left))
           let fb : ↑Cb -> Fin 13 := fun c => if h : c.1 = c1 then z1 else fb' ⟨c.1, memr ⟨h, c.2⟩⟩
           refine ⟨fa, fb, hfa_inj, fun c => by have hm := hfa_mem c; dsimp only [Ua'] at hm; split_ifs at hm; exact mme hm; exact hm,
             fun a b hEq => ?_, fun c => ?_, fun c ha hb hEq => ?_, ?_⟩
           · dsimp only [fb] at hEq
             by_cases ha : a.1 = c1 <;> by_cases hb : b.1 = c1
             · exact Subtype.ext (ha.trans hb.symm)
             · rw [dif_pos ha, dif_neg hb] at hEq
               have hm := hfb'_mem ⟨b.1, memr ⟨hb, b.2⟩⟩; dsimp only [V] at hm
               split_ifs at hm <;> first | exact absurd hEq.symm (memp (mme hm)).1 | exact absurd hEq.symm (memp hm).1
             · rw [dif_neg ha, dif_pos hb] at hEq
               have hm := hfb'_mem ⟨a.1, memr ⟨ha, a.2⟩⟩; dsimp only [V] at hm
               split_ifs at hm <;> first | exact absurd hEq (memp (mme hm)).1 | exact absurd hEq (memp hm).1
             · rw [dif_neg ha, dif_neg hb] at hEq; exact Subtype.ext (congrArg (fun x : ↑Cb' => x.1) (hfb'_inj hEq))
           · dsimp only [fb]; split_ifs with h
             · rw [h, hz1_eq]; exact mss z1
             · have hm := hfb'_mem ⟨c.1, memr ⟨h, c.2⟩⟩; dsimp only [V] at hm
               split_ifs at hm <;> first | exact mme (mme hm) | exact mme hm
           · dsimp only [fb] at hEq; split_ifs at hEq with h
             · subst h; exact hfa_c1_ne hEq
             · have hm := hfb'_mem ⟨c, memr ⟨h, hb⟩⟩; dsimp only [V] at hm
               rw [if_neg (fun heq : c = c2 => hc2na (heq ▸ ha)), dif_pos ha] at hm; exact (memp hm).1 hEq.symm
           · dsimp only [fb]; rw [dif_neg hc1_ne2.symm]
             have hm := hfb'_mem ⟨c2, memr ⟨hc1_ne2.symm, hc2b⟩⟩; dsimp only [V] at hm; rw [if_pos rfl] at hm
             exact (memp hm).1
       obtain ⟨fa, fb, hfa_inj, hfa_mem, hfb_inj, hfb_mem, hdab, hfb_c2_ne⟩ := hpair_ab
       let C2' := C2.erase c2
       let U2' : Fin 7 -> (Finset (Fin 13)) := fun c => (U2 c).erase z2
       have hU2'_big : ∀ c ∈ C2', C2'.card + 2 <= (U2' c).card := fun c hc => by
         have hu := h2_2 c2 hc2_in c (mme hc) (memp hc).1.symm
         have hsub : U2 c2 ∪ U2 c ⊆ insert z2 (U2' c) := fun x hx => by
           by_cases hxz : x = z2; exact hxz ▸ mis _ _
           rcases mump hx with h | h
           · rw [hz2_eq, mem_singleton] at h; exact absurd h hxz
           · exact mim (memr ⟨hxz, h⟩)
         have hpos : 1 <= C2.card := cp_r ⟨c2, hc2_in⟩
         have := clc hsub; have := cil z2 (U2' c); dsimp only [C2']; rw [ceom hc2_in]; omega
       obtain ⟨f2', hf2'_inj, hf2'_mem, hda2', hdb2'⟩ :=
         hall_three_vertex_ext Ca Cb C2' (fun c ha hb h2 => hab2 c ha hb (mme h2)) fa fb U2'
           (fun c hc => by have := hU2'_big c hc; split_ifs <;> omega)
           (fun ca ha _ _ _ => (hU2'_big ca ha).trans (clc subset_union_left))
       let f2 : ↑C2 -> Fin 13 := fun c => if h : c.1 = c2 then z2 else f2' ⟨c.1, memr ⟨h, c.2⟩⟩
       refine ⟨fa, fb, f2, hfa_inj, hfa_mem, hfb_inj, hfb_mem, fun a b hEq => ?_, fun c => ?_, hdab, fun c ha h2 hEq => ?_, fun c hb h2 hEq => ?_⟩
       · dsimp only [f2] at hEq
         by_cases ha : a.1 = c2 <;> by_cases hb : b.1 = c2
         · exact Subtype.ext (ha.trans hb.symm)
         · rw [dif_pos ha, dif_neg hb] at hEq; exact absurd hEq.symm (memp (hf2'_mem ⟨b.1, memr ⟨hb, b.2⟩⟩)).1
         · rw [dif_neg ha, dif_pos hb] at hEq; exact absurd hEq (memp (hf2'_mem ⟨a.1, memr ⟨ha, a.2⟩⟩)).1
         · rw [dif_neg ha, dif_neg hb] at hEq; exact Subtype.ext (congrArg (fun x : ↑C2' => x.1) (hf2'_inj hEq))
       · dsimp only [f2]; split_ifs with h
         · rw [h, hz2_eq]; exact mss z2
         · exact mme (hf2'_mem ⟨c.1, memr ⟨h, c.2⟩⟩)
       · dsimp only [f2] at hEq; split_ifs at hEq with h
         · exact absurd (h ▸ ha) hc2na
         · exact hda2' c ha (memr ⟨h, h2⟩) hEq
       · dsimp only [f2] at hEq; split_ifs at hEq with h
         · subst h; exact hfb_c2_ne hEq
         · exact hdb2' c hb (memr ⟨h, h2⟩) hEq
   rcases hc2_sh with hc2_0 | hc2_1
   · have hc2_n1 : c2 ∉ C1 := fun h1 => h012 c2 hc2_0 h1 hc2_in
     obtain ⟨f1, f0, f2, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
       solve_side C1 C0 U1 U0 (fun c h1 h0 => h012 c h0 h1) h1_1 h1_2 h0_1 h0_2
         (fun c hc ⟨heq, hsz⟩ => hne01 c (inter_comm C1 C0 ▸ hc) ⟨heq.symm, heq ▸ hsz⟩)
         hc2_0 hc2_n1 (hne02 c2 (minr ⟨hc2_0, hc2_in⟩))
         (by rw [inter_comm]; exact (hno_chain c2 hc2_in hc2_eq1).2 hc2_0)
     exact ⟨f0, f1, f2, h3, h4, h1, h2, h5, h6, fun c h0 h1 => (h7 c h1 h0).symm, h9, h8⟩
   · have hc2_n0 : c2 ∉ C0 := fun h0 => h012 c2 h0 hc2_1 hc2_in
     exact solve_side C0 C1 U0 U1 h012 h0_1 h0_2 h1_1 h1_2 hne01
       hc2_1 hc2_n0 (hne12 c2 (minr ⟨hc2_1, hc2_in⟩)) ((hno_chain c2 hc2_in hc2_eq1).1 hc2_1)
lemma branchB_super_av (e : P3Env)
   (A : Fin 7 -> (Finset (Fin 13))) (hAsub : ∀ c, A c ⊆ e.P)
   (hAphi : ∀ v ∈ e.P, ∀ j1 j2 : Fin 7, j1 ≠ j2 ->
     v ∈ A j1 -> 1 <= e.avail v j2 -> v ∉ A j2 -> (A j2).card + 1 <= cap1 e j2 ->
     (A j1).card + 100 * e.avail v j2 <= ((A j2).card + 1) + 100 * e.avail v j1)
   {cL : Fin 7} (hcLw : e.w cL <= 4)
   {v : Fin 13} (hvP : v ∈ e.P) (hvS : v ∉ e.S cL) (hvA : v ∉ A cL)
   {c : Fin 7} (hcne : c ≠ cL) (hvc : v ∈ A c) :
   e.d2 v - 4 <= e.avail v c := by
 have h7 : 7 <= e.d2 v := (mfp hvP).2
 have havL : e.d2 v - 4 <= e.avail v cL := by
   have h := avail_L2_ge_sub_card e.L e.hlin v (e.S cL) hvS
   rw [← e.hw_def cL] at h; change e.d2 v - e.w cL <= e.avail v cL at h; omega
 have hcapL : (A cL).card + 1 <= cap1 e cL := by
   have hsub : A cL ⊆ e.P.erase v := fun x hx => memr ⟨fun h => hvA (h ▸ hx), hAsub cL hx⟩
   have h1 := clc hsub; rw [ceom hvP] at h1; have hP3 : e.P.card <= 3 := e.hP3
   dsimp only [cap1]; rw [if_pos hcLw]; omega
 have hphi := hAphi v hvP c cL hcne hvc (by omega) hvA hcapL
 have hle3 : (A cL).card <= 3 := (clc (hAsub cL)).trans e.hP3
 have hge1 : 1 <= (A c).card := cp_r ⟨v, hvc⟩
 omega
end E19H2H1P3BranchB
namespace E19H2H1P3BranchBMain
open E19H2H1P3 E19H2H1P3Main E19H2H1P3Final E19H2H1P3BranchB
lemma hall_three_seq_last (C0 C1 C2 : Finset (Fin 7))
   (h012 : ∀ c, c ∈ C0 -> c ∈ C1 -> c ∉ C2)
   (f0 : ↑C0 -> Fin 13) (f1 : ↑C1 -> Fin 13) (U2 : Fin 7 -> (Finset (Fin 13)))
   (hbig : ∀ c ∈ C2, C2.card + 1 <= (U2 c).card) :
   ∃ f2 : ↑C2 -> Fin 13,
     Function.Injective f2 /\ (∀ c, f2 c ∈ U2 c.1) /\
     (∀ (c : Fin 7) (h0 : c ∈ C0) (h2 : c ∈ C2), f0 ⟨c, h0⟩ ≠ f2 ⟨c, h2⟩) /\
     (∀ (c : Fin 7) (h1 : c ∈ C1) (h2 : c ∈ C2), f1 ⟨c, h1⟩ ≠ f2 ⟨c, h2⟩) := by
 let V : Fin 7 -> (Finset (Fin 13)) := fun c =>
   if h0 : c ∈ C0 then (U2 c).erase (f0 ⟨c, h0⟩)
   else if h1 : c ∈ C1 then (U2 c).erase (f1 ⟨c, h1⟩)
   else U2 c
 have hV_ge : ∀ c ∈ C2, C2.card <= (V c).card := fun c hc => by
   have hb := hbig c hc; dsimp only [V]
   split_ifs with h0 h1
   · by_cases hm : f0 ⟨c, h0⟩ ∈ U2 c; rw [ceom hm]; omega; rw [eenm hm]; omega
   · by_cases hm : f1 ⟨c, h1⟩ ∈ U2 c; rw [ceom hm]; omega; rw [eenm hm]; omega
   · omega
 obtain ⟨f2, hf2_i, hf2_m⟩ := hall_single C2 V
   (fun c hc => by have := hV_ge c hc; have := cp_r ⟨c, hc⟩; omega)
   (fun ca ha _ _ _ => (hV_ge ca ha).trans (clc subset_union_left))
 refine ⟨f2, hf2_i, fun c => ?_, fun c h0 h2 hEq => ?_, fun c h1 h2 hEq => ?_⟩
 · have hm := hf2_m c; dsimp only [V] at hm; split_ifs at hm <;> first | exact mme hm | exact hm
 · have hm := hf2_m ⟨c, h2⟩; dsimp only [V] at hm; rw [dif_pos h0] at hm; exact (memp hm).1 hEq.symm
 · have hm := hf2_m ⟨c, h2⟩; dsimp only [V] at hm; have h0n : c ∉ C0 := fun h0 => h012 c h0 h1 h2
   rw [dif_neg h0n, dif_pos h1] at hm; exact (memp hm).1 hEq.symm
lemma hall_three_seq3 (C0 C1 C2 : Finset (Fin 7))
   (h012 : ∀ c, c ∈ C0 -> c ∈ C1 -> c ∉ C2)
   (U0 U1 U2 : Fin 7 -> (Finset (Fin 13)))
   (h0_1 : ∀ c ∈ C0, 1 <= (U0 c).card)
   (h0_2 : ∀ c1 ∈ C0, ∀ c2 ∈ C0, c1 ≠ c2 -> C0.card <= (U0 c1 ∪ U0 c2).card)
   (h1_big : ∀ c ∈ C1, C1.card + 1 <= (U1 c).card)
   (h2_big : ∀ c ∈ C2, C2.card + 1 <= (U2 c).card) :
   ∃ (f0 : ↑C0 -> Fin 13) (f1 : ↑C1 -> Fin 13) (f2 : ↑C2 -> Fin 13),
     Function.Injective f0 /\ (∀ c, f0 c ∈ U0 c.1) /\
     Function.Injective f1 /\ (∀ c, f1 c ∈ U1 c.1) /\
     Function.Injective f2 /\ (∀ c, f2 c ∈ U2 c.1) /\
     (∀ (c : Fin 7) (h0 : c ∈ C0) (h1 : c ∈ C1), f0 ⟨c, h0⟩ ≠ f1 ⟨c, h1⟩) /\
     (∀ (c : Fin 7) (h0 : c ∈ C0) (h2 : c ∈ C2), f0 ⟨c, h0⟩ ≠ f2 ⟨c, h2⟩) /\
     (∀ (c : Fin 7) (h1 : c ∈ C1) (h2 : c ∈ C2), f1 ⟨c, h1⟩ ≠ f2 ⟨c, h2⟩) := by
 obtain ⟨f0, hf0_i, hf0_m⟩ := hall_single C0 U0 h0_1 h0_2
 obtain ⟨f1, hf1_i, hf1_m, hd01, _⟩ :=
   hall_three_seq_last C0 ∅ C1 (fun _ _ h => absurd h (nme _)) f0 (fun c => absurd c.2 (nme _)) U1 h1_big
 obtain ⟨f2, hf2_i, hf2_m, hd02, hd12⟩ := hall_three_seq_last C0 C1 C2 h012 f0 f1 U2 h2_big
 exact ⟨f0, f1, f2, hf0_i, hf0_m, hf1_i, hf1_m, hf2_i, hf2_m, hd01, hd02, hd12⟩
lemma branchB_vertex_facts (e : P3Env)
   {cL : Fin 7} (hcLw : e.w cL <= 4)
   (T : (Finset (Fin 13))) (A : Fin 7 -> (Finset (Fin 13)))
   (hAsub : ∀ c, A c ⊆ e.P)
   (hAdeg : ∀ v ∈ e.P, (univ.filter fun c : Fin 7 => v ∈ A c).card = (if v ∈ T then e.d2 v - 6 else e.d2 v - 5))
   (hAphi : ∀ v ∈ e.P, ∀ j1 j2 : Fin 7, j1 ≠ j2 ->
     v ∈ A j1 -> 1 <= e.avail v j2 -> v ∉ A j2 -> (A j2).card + 1 <= cap1 e j2 ->
     (A j1).card + 100 * e.avail v j2 <= ((A j2).card + 1) + 100 * e.avail v j1)
   {v : Fin 13} (hvP : v ∈ e.P) :
   let Cv := (univ.erase cL).filter fun c => v ∈ A c
   Cv.card + (if v ∈ A cL then 1 else 0) = (if v ∈ T then e.d2 v - 6 else e.d2 v - 5) /\
   (v ∉ e.S cL -> v ∉ A cL -> ∀ c ∈ Cv, e.d2 v - 4 <= e.avail v c) := by
 intro Cv
 have h1 : Cv = (univ.filter fun c : Fin 7 => v ∈ A c).erase cL := by
   ext c; simp only [Cv, mem_filter, mem_erase, mem_univ, true_and]
   exact ⟨fun ⟨⟨a, _⟩, b⟩ => ⟨a, b⟩, fun ⟨a, b⟩ => ⟨⟨a, trivial⟩, b⟩⟩
 constructor
 · rw [← hAdeg v hvP, h1]
   by_cases hm : v ∈ A cL
   · have hmem : cL ∈ univ.filter fun c : Fin 7 => v ∈ A c := mfr ⟨mem_univ cL, hm⟩
     rw [if_pos hm, ceom hmem]; have := cp_r ⟨cL, hmem⟩; omega
   · have hnot : cL ∉ univ.filter fun c : Fin 7 => v ∈ A c := fun h => hm (mfp h).2
     rw [if_neg hm, eenm hnot]; omega
 · intro hvS hvA c hc
   exact branchB_super_av e A hAsub hAphi hcLw hvP hvS hvA (memp (mfp hc).1).1 (mfp hc).2
lemma hall_two_slack01_not_sub (Cp Cq : Finset (Fin 7))
   (hCq2 : 2 <= Cq.card) (hnot : ∃ c_out ∈ Cq, c_out ∉ Cp)
   (Up Uq : Fin 7 -> (Finset (Fin 13)))
   (hp1 : ∀ c ∈ Cp, 1 <= (Up c).card)
   (hp2 : ∀ c1 ∈ Cp, ∀ c2 ∈ Cp, c1 ≠ c2 -> Cp.card <= (Up c1 ∪ Up c2).card)
   (hq1 : ∀ c ∈ Cq, 1 <= (Uq c).card)
   (hq12 : ∀ c ∈ Cp ∩ Cq, 2 <= (Uq c).card)
   (hq2 : ∀ c1 ∈ Cq, ∀ c2 ∈ Cq, c1 ≠ c2 -> Cq.card + 1 <= (Uq c1 ∪ Uq c2).card) :
   ∃ (fp : ↑Cp -> Fin 13) (fq : ↑Cq -> Fin 13),
     Function.Injective fp /\ (∀ c, fp c ∈ Up c.1) /\
     Function.Injective fq /\ (∀ c, fq c ∈ Uq c.1) /\
     ∀ (c : Fin 7) (hp : c ∈ Cp) (hq : c ∈ Cq), fp ⟨c, hp⟩ ≠ fq ⟨c, hq⟩ := by
 obtain ⟨fp, hfp_i, hfp_m⟩ := hall_single Cp Up hp1 hp2
 obtain ⟨c_out, hco_q, hco_np⟩ := hnot
 let V : ↑Cq -> (Finset (Fin 13)) := fun c => if h : c.1 ∈ Cp then (Uq c.1).erase (fp ⟨c.1, h⟩) else Uq c.1
 obtain ⟨fq, hfq_i, hfq_m⟩ :=
   (Finset.all_card_le_biUnion_card_iff_exists_injective V).mp fun S => by
     by_cases h0 : S.card = 0; omega
     by_cases h1 : S.card = 1
     · obtain ⟨c, rfl⟩ := ce1p h1; rw [csing, singleton_biUnion]
       dsimp only [V]; split_ifs with hp
       · have h2 := hq12 c.1 (minr ⟨hp, c.2⟩)
         by_cases hm : fp ⟨c.1, hp⟩ ∈ Uq c.1; rw [ceom hm]; omega; rw [eenm hm]; omega
       · exact hq1 c.1 c.2
     · by_cases hlt : S.card < Cq.card
       · obtain ⟨a, ha⟩ := cp_p (by omega : 0 < S.card)
         obtain ⟨b, hb⟩ := cp_p (by rw [ceom ha]; omega : 0 < (S.erase a).card)
         have hne : a.1 ≠ b.1 := fun h => (memp hb).1 (Subtype.ext h.symm)
         have hu := hq2 a.1 a.2 b.1 b.2 hne
         have hsub : Uq a.1 ∪ Uq b.1 ⊆ (V a ∪ V b) ∪
             ((if h : a.1 ∈ Cp then ({fp ⟨a.1, h⟩} : (Finset (Fin 13))) else ∅) ∪
              (if h : b.1 ∈ Cp then ({fp ⟨b.1, h⟩} : (Finset (Fin 13))) else ∅)) := fun x hx => by
           rcases mump hx with hx1 | hx2
           · by_cases hp1' : a.1 ∈ Cp
             · by_cases heq : x = fp ⟨a.1, hp1'⟩
               · exact mur_ _ (mul_ _ (by rw [dif_pos hp1', heq]; exact mss _))
               · exact mul_ _ (mul_ _ (by dsimp only [V]; rw [dif_pos hp1']; exact memr ⟨heq, hx1⟩))
             · exact mul_ _ (mul_ _ (by dsimp only [V]; rw [dif_neg hp1']; exact hx1))
           · by_cases hp2' : b.1 ∈ Cp
             · by_cases heq : x = fp ⟨b.1, hp2'⟩
               · exact mur_ _ (mur_ _ (by rw [dif_pos hp2', heq]; exact mss _))
               · exact mul_ _ (mur_ _ (by dsimp only [V]; rw [dif_pos hp2']; exact memr ⟨heq, hx2⟩))
             · exact mul_ _ (mur_ _ (by dsimp only [V]; rw [dif_neg hp2']; exact hx2))
         have hsub2 : V a ∪ V b ⊆ S.biUnion V :=
           usub (sbum V ha) (sbum V (mme hb))
         have := clc hsub; have := clc hsub2
         have := cul (V a ∪ V b) ((if h : a.1 ∈ Cp then ({fp ⟨a.1, h⟩} : (Finset (Fin 13))) else ∅) ∪ (if h : b.1 ∈ Cp then ({fp ⟨b.1, h⟩} : (Finset (Fin 13))) else ∅))
         have := cul (if h : a.1 ∈ Cp then ({fp ⟨a.1, h⟩} : (Finset (Fin 13))) else ∅) (if h : b.1 ∈ Cp then ({fp ⟨b.1, h⟩} : (Finset (Fin 13))) else ∅)
         have hb1 : (if h : a.1 ∈ Cp then ({fp ⟨a.1, h⟩} : (Finset (Fin 13))) else ∅).card <= 1 := by split_ifs <;> simp
         have hb2 : (if h : b.1 ∈ Cp then ({fp ⟨b.1, h⟩} : (Finset (Fin 13))) else ∅).card <= 1 := by split_ifs <;> simp
         omega
       · have hSle : S.card <= Cq.card := (clc (suniv S)).trans (by rw [cuniv, Fintype.card_coe])
         have hSu : S = univ := eoscl (suniv S) (by rw [cuniv, Fintype.card_coe]; omega)
         let a : ↑Cq := ⟨c_out, hco_q⟩
         obtain ⟨b, hb⟩ := cp_p (by rw [ceom (mem_univ a), cuniv, Fintype.card_coe]; omega : 0 < ((univ : Finset ↑Cq).erase a).card)
         have hne : a.1 ≠ b.1 := fun h => (memp hb).1 (Subtype.ext h.symm)
         have hu := hq2 a.1 a.2 b.1 b.2 hne
         have hsub : Uq a.1 ∪ Uq b.1 ⊆ (V a ∪ V b) ∪ (if h : b.1 ∈ Cp then ({fp ⟨b.1, h⟩} : (Finset (Fin 13))) else ∅) := fun x hx => by
           rcases mump hx with hx1 | hx2
           · exact mul_ _ (mul_ _ (by dsimp only [V, a]; rw [dif_neg hco_np]; exact hx1))
           · by_cases hp2' : b.1 ∈ Cp
             · by_cases heq : x = fp ⟨b.1, hp2'⟩
               · exact mur_ _ (by rw [dif_pos hp2', heq]; exact mss _)
               · exact mul_ _ (mur_ _ (by dsimp only [V]; rw [dif_pos hp2']; exact memr ⟨heq, hx2⟩))
             · exact mul_ _ (mur_ _ (by dsimp only [V]; rw [dif_neg hp2']; exact hx2))
         have hsub2 : V a ∪ V b ⊆ S.biUnion V := by
           rw [hSu]; exact usub (sbum V (mem_univ a)) (sbum V (mem_univ b))
         have := clc hsub; have := clc hsub2
         have := cul (V a ∪ V b) (if h : b.1 ∈ Cp then ({fp ⟨b.1, h⟩} : (Finset (Fin 13))) else ∅)
         have hb2 : (if h : b.1 ∈ Cp then ({fp ⟨b.1, h⟩} : (Finset (Fin 13))) else ∅).card <= 1 := by split_ifs <;> simp
         omega
 refine ⟨fp, fq, hfp_i, hfp_m, hfq_i, fun c => ?_, fun c hp hq hEq => ?_⟩
 · have hm := hfq_m c; dsimp only [V] at hm; split_ifs at hm; exact mme hm; exact hm
 · have hm := hfq_m ⟨c, hq⟩; dsimp only [V] at hm; rw [dif_pos hp] at hm; exact (memp hm).1 hEq.symm
private lemma mk_E3_3 (e : P3Env)
   {cL : Fin 7} (hrest : ∀ c : Fin 7, c ≠ cL -> e.m c = 2 /\ 6 <= e.w c /\ e.w c <= 8 /\ cap1 e c = 2)
   (A : Fin 7 -> (Finset (Fin 13))) (hAsub : ∀ c, A c ⊆ e.P) (hAcap : ∀ c, (A c).card <= cap1 e c)
   {v0 v1 v2 : Fin 13} (h01 : v0 ≠ v1) (h02 : v0 ≠ v2) (h12 : v1 ≠ v2) (hPeq : e.P = {v0, v1, v2})
   (h0_av2 : ∀ c ∈ (univ.erase cL).filter fun c => v0 ∈ A c, 2 <= e.avail v0 c)
   (h1_av2 : ∀ c ∈ (univ.erase cL).filter fun c => v1 ∈ A c, 2 <= e.avail v1 c)
   (h2_av2 : ∀ c ∈ (univ.erase cL).filter fun c => v2 ∈ A c, 2 <= e.avail v2 c)
   (hL01 : ({v0, v1} : (Finset (Fin 13))) ∈ e.L) (hL02 : ({v0, v2} : (Finset (Fin 13))) ∈ e.L) (hL12 : ({v1, v2} : (Finset (Fin 13))) ∈ e.L)
   (c01 c02 c12 : Fin 7) (hc01R : c01 ∈ univ.erase cL) (hc02R : c02 ∈ univ.erase cL) (hc12R : c12 ∈ univ.erase cL)
   (hne01_02 : c01 ≠ c02) (hne01_12 : c01 ≠ c12) (hne02_12 : c02 ≠ c12)
   (h0_n01 : v0 ∉ e.S c01) (h1_n01 : v1 ∉ e.S c01)
   (h0_n02 : v0 ∉ e.S c02) (h2_n02 : v2 ∉ e.S c02)
   (h1_n12 : v1 ∉ e.S c12) (h2_n12 : v2 ∉ e.S c12)
   (f0 : ↑((((univ.erase cL).filter fun c => v0 ∈ A c).erase c01).erase c02) -> Fin 13)
   (f1 : ↑((((univ.erase cL).filter fun c => v1 ∈ A c).erase c01).erase c12) -> Fin 13)
   (f2 : ↑((((univ.erase cL).filter fun c => v2 ∈ A c).erase c02).erase c12) -> Fin 13)
   (i0 : Function.Injective f0)
   (m0 : ∀ c, f0 c ∈ (((e.L.filter fun z => z.card = 2 /\ v0 ∈ z).biUnion fun z => z.erase v0) \ e.S c.1) \ {v1, v2})
   (i1 : Function.Injective f1)
   (m1 : ∀ c, f1 c ∈ (((e.L.filter fun z => z.card = 2 /\ v1 ∈ z).biUnion fun z => z.erase v1) \ e.S c.1) \ {v0, v2})
   (i2 : Function.Injective f2)
   (m2 : ∀ c, f2 c ∈ (((e.L.filter fun z => z.card = 2 /\ v2 ∈ z).biUnion fun z => z.erase v2) \ e.S c.1) \ {v0, v1})
   (d01 : ∀ (c : Fin 7) (ha : c ∈ (((univ.erase cL).filter fun c => v0 ∈ A c).erase c01).erase c02)
     (hb : c ∈ (((univ.erase cL).filter fun c => v1 ∈ A c).erase c01).erase c12), f0 ⟨c, ha⟩ ≠ f1 ⟨c, hb⟩)
   (d02 : ∀ (c : Fin 7) (ha : c ∈ (((univ.erase cL).filter fun c => v0 ∈ A c).erase c01).erase c02)
     (hb : c ∈ (((univ.erase cL).filter fun c => v2 ∈ A c).erase c02).erase c12), f0 ⟨c, ha⟩ ≠ f2 ⟨c, hb⟩)
   (d12 : ∀ (c : Fin 7) (ha : c ∈ (((univ.erase cL).filter fun c => v1 ∈ A c).erase c01).erase c12)
     (hb : c ∈ (((univ.erase cL).filter fun c => v2 ∈ A c).erase c02).erase c12), f1 ⟨c, ha⟩ ≠ f2 ⟨c, hb⟩) :
   ∃ N_base : Fin 7 -> Finset (Finset (Fin 13)),
     (∀ c, N_base c ⊆ e.L.filter fun z => z.card = 2) /\
     (∀ c, ∀ e₁ ∈ N_base c, ∀ e₂ ∈ N_base c, e₁ ≠ e₂ -> Disjoint e₁ e₂) /\
     (∀ c, ∀ z ∈ N_base c, Disjoint z (e.S c)) /\
     (∀ c₁ c₂, c₁ ≠ c₂ -> Disjoint (N_base c₁) (N_base c₂)) /\
     (∀ c, c ∉ (univ.erase cL) -> N_base c = ∅) /\
     (∀ c ∈ (univ.erase cL), ∀ x ∈ A c, ∃ z ∈ N_base c, x ∈ z) := by
 let R := (univ : Finset (Fin 7)).erase cL
 let C0 := R.filter fun c => v0 ∈ A c
 let C1 := R.filter fun c => v1 ∈ A c
 let C2 := R.filter fun c => v2 ∈ A c
 let C0' := (C0.erase c01).erase c02
 let C1' := (C1.erase c01).erase c12
 let C2' := (C2.erase c02).erase c12
 have hAcap2 : ∀ c ∈ R, (A c).card <= 2 := fun c hc => by have := hAcap c; rw [(hrest c (memp hc).1).2.2.2] at this; exact this
 have h012 : ∀ c, c ∈ C0 -> c ∈ C1 -> c ∉ C2 := fun c h0 h1 h2 => by
   have hsub : ({v0, v1, v2} : (Finset (Fin 13))) ⊆ A c := isub (mfp h0).2 (isub (mfp h1).2 (ssir (mfp h2).2))
   have hc3 : ({v0, v1, v2} : (Finset (Fin 13))).card = 3 := by
     rw [cinm (by simp only [mem_insert, mem_singleton, h01, h02, or_self, not_false_eq_true]), cpair h12]
   have := clc hsub; have := hAcap2 c (mfp h0).1; omega
 have h0S : ∀ c ∈ C0, v0 ∉ e.S c := fun c hc => not_mem_S_of_avail_pos e.L (e.S c) v0 (show 1 <= e.avail v0 c by have := h0_av2 c hc; omega)
 have h1S : ∀ c ∈ C1, v1 ∉ e.S c := fun c hc => not_mem_S_of_avail_pos e.L (e.S c) v1 (show 1 <= e.avail v1 c by have := h1_av2 c hc; omega)
 have h2S : ∀ c ∈ C2, v2 ∉ e.S c := fun c hc => not_mem_S_of_avail_pos e.L (e.S c) v2 (show 1 <= e.avail v2 c by have := h2_av2 c hc; omega)
 have f0n1 : ∀ c, f0 c ≠ v1 := fun c h => (msdp (m0 c)).2 (h ▸ mis _ _)
 have f0n2 : ∀ c, f0 c ≠ v2 := fun c h => (msdp (m0 c)).2 (h ▸ mim (mss _))
 have f1n0 : ∀ c, f1 c ≠ v0 := fun c h => (msdp (m1 c)).2 (h ▸ mis _ _)
 have f1n2 : ∀ c, f1 c ≠ v2 := fun c h => (msdp (m1 c)).2 (h ▸ mim (mss _))
 have f2n0 : ∀ c, f2 c ≠ v0 := fun c h => (msdp (m2 c)).2 (h ▸ mis _ _)
 have f2n1 : ∀ c, f2 c ≠ v1 := fun c h => (msdp (m2 c)).2 (h ▸ mim (mss _))
 obtain ⟨Nb0, a1, a2, a3, a4, a5, hc0, hc1, hc2, _, hmem0⟩ :=
   mk_nb_three e R h01 h02 h12 C0' C1' C2'
     (((esub _ _).trans (esub _ _)).trans (fsub _ _))
     (((esub _ _).trans (esub _ _)).trans (fsub _ _))
     (((esub _ _).trans (esub _ _)).trans (fsub _ _))
     (fun c h0 h1 h2 => h012 c (mme (mme h0)) (mme (mme h1)) (mme (mme h2)))
     (fun c hc => h0S c (mme (mme hc)))
     (fun c hc => h1S c (mme (mme hc)))
     (fun c hc => h2S c (mme (mme hc)))
     f0 i0 (fun c => (msdp (m0 c)).1)
     f1 i1 (fun c => (msdp (m1 c)).1)
     f2 i2 (fun c => (msdp (m2 c)).1)
     (fun c h0 h1 => ⟨d01 c h0 h1, f0n1 ⟨c, h0⟩, f1n0 ⟨c, h1⟩⟩)
     (fun c h0 h2 => ⟨d02 c h0 h2, f0n2 ⟨c, h0⟩, f2n0 ⟨c, h2⟩⟩)
     (fun c h1 h2 => ⟨d12 c h1 h2, f1n2 ⟨c, h1⟩, f2n1 ⟨c, h2⟩⟩)
     (fun c _ h => f0n1 c h.1) (fun c _ h => f0n2 c h.1) (fun c _ h => f1n2 c h.1)
 have hnu01 : ∀ c, ({v0, v1} : (Finset (Fin 13))) ∉ Nb0 c := fun c hm => by
   rcases hmem0 c {v0, v1} hm with ⟨h0, hEq⟩ | ⟨h1, hEq⟩ | ⟨h2, hEq⟩
   · have h : v1 ∈ ({v0, f0 ⟨c, h0⟩} : (Finset (Fin 13))) := hEq.symm ▸ mim (mss _)
     rcases mimp h with h' | h'; exact h01 h'.symm; exact f0n1 ⟨c, h0⟩ (msmp h').symm
   · have h : v0 ∈ ({v1, f1 ⟨c, h1⟩} : (Finset (Fin 13))) := hEq.symm ▸ mis _ _
     rcases mimp h with h' | h'; exact h01 h'; exact f1n0 ⟨c, h1⟩ (msmp h').symm
   · have h : v2 ∈ ({v0, v1} : (Finset (Fin 13))) := hEq ▸ mis _ _
     rcases mimp h with h' | h'; exact h02 h'.symm; exact h12 (msmp h').symm
 have hnu02 : ∀ c, ({v0, v2} : (Finset (Fin 13))) ∉ Nb0 c := fun c hm => by
   rcases hmem0 c {v0, v2} hm with ⟨h0, hEq⟩ | ⟨h1, hEq⟩ | ⟨h2, hEq⟩
   · have h : v2 ∈ ({v0, f0 ⟨c, h0⟩} : (Finset (Fin 13))) := hEq.symm ▸ mim (mss _)
     rcases mimp h with h' | h'; exact h02 h'.symm; exact f0n2 ⟨c, h0⟩ (msmp h').symm
   · have h : v1 ∈ ({v0, v2} : (Finset (Fin 13))) := hEq ▸ mis _ _
     rcases mimp h with h' | h'; exact h01 h'.symm; exact h12 (msmp h')
   · have h : v0 ∈ ({v2, f2 ⟨c, h2⟩} : (Finset (Fin 13))) := hEq.symm ▸ mis _ _
     rcases mimp h with h' | h'; exact h02 h'; exact f2n0 ⟨c, h2⟩ (msmp h').symm
 have hnu12 : ∀ c, ({v1, v2} : (Finset (Fin 13))) ∉ Nb0 c := fun c hm => by
   rcases hmem0 c {v1, v2} hm with ⟨h0, hEq⟩ | ⟨h1, hEq⟩ | ⟨h2, hEq⟩
   · have h : v0 ∈ ({v1, v2} : (Finset (Fin 13))) := hEq ▸ mis _ _
     rcases mimp h with h' | h'; exact h01 h'; exact h02 (msmp h')
   · have h : v2 ∈ ({v1, f1 ⟨c, h1⟩} : (Finset (Fin 13))) := hEq.symm ▸ mim (mss _)
     rcases mimp h with h' | h'; exact h12 h'.symm; exact f1n2 ⟨c, h1⟩ (msmp h').symm
   · have h : v1 ∈ ({v2, f2 ⟨c, h2⟩} : (Finset (Fin 13))) := hEq.symm ▸ mis _ _
     rcases mimp h with h' | h'; exact h12 h'; exact f2n1 ⟨c, h2⟩ (msmp h').symm
 have hdj_S01 : Disjoint ({v0, v1} : (Finset (Fin 13))) (e.S c01) := dlp fun x hx hxS => by
   rcases mimp hx with rfl | hx'; exact h0_n01 hxS; rw [msmp hx'] at hxS; exact h1_n01 hxS
 obtain ⟨Nb1, b1, b2, b3, b4, b5, hsub1, hm01, hdef1⟩ :=
   add_edge_to_color e R Nb0 a1 a2 a3 a4 a5 hc01R h01 hL01 hdj_S01
     (fun z hz => by
       rcases hmem0 c01 z hz with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨h2, rfl⟩
       · exact absurd (mme h0) (nmer _ _)
       · exact absurd (mme h1) (nmer _ _)
       · refine dlp fun u hu1 hu2 => ?_
         rcases mimp hu1 with h1' | h1'
         · rcases mimp hu2 with h2' | h2'; exact h02 (h1'.symm.trans h2'); exact f2n0 ⟨c01, h2⟩ ((msmp h2').symm.trans h1')
         · rcases mimp hu2 with h2' | h2'; exact h12 ((msmp h1').symm.trans h2'); exact f2n1 ⟨c01, h2⟩ ((msmp h2').symm.trans (msmp h1')))
     hnu01
 have hdj_S02 : Disjoint ({v0, v2} : (Finset (Fin 13))) (e.S c02) := dlp fun x hx hxS => by
   rcases mimp hx with rfl | hx'; exact h0_n02 hxS; rw [msmp hx'] at hxS; exact h2_n02 hxS
 obtain ⟨Nb2, c1', c2', c3', c4', c5', hsub2, hm02, hdef2⟩ :=
   add_edge_to_color e R Nb1 b1 b2 b3 b4 b5 hc02R h02 hL02 hdj_S02
     (fun z hz => by
       rw [hdef1 c02, if_neg hne01_02.symm] at hz
       rcases hmem0 c02 z hz with ⟨h0, _⟩ | ⟨h1, rfl⟩ | ⟨h2, _⟩
       · exact absurd h0 (nmer _ _)
       · refine dlp fun u hu1 hu2 => ?_
         rcases mimp hu1 with h1' | h1'
         · rcases mimp hu2 with h2' | h2'; exact h01 (h1'.symm.trans h2'); exact f1n0 ⟨c02, h1⟩ ((msmp h2').symm.trans h1')
         · rcases mimp hu2 with h2' | h2'; exact h12.symm ((msmp h1').symm.trans h2'); exact f1n2 ⟨c02, h1⟩ ((msmp h2').symm.trans (msmp h1'))
       · exact absurd (mme h2) (nmer _ _))
     (fun c hm => by
       rw [hdef1 c] at hm; split_ifs at hm with hc
       · rcases mimp hm with hEq | h'
         · have h : v2 ∈ ({v0, v1} : (Finset (Fin 13))) := hEq ▸ mim (mss _)
           rcases mimp h with h1' | h1'; exact h02 h1'.symm; exact h12 (msmp h1').symm
         · exact hnu02 c h'
       · exact hnu02 c hm)
 have hdj_S12 : Disjoint ({v1, v2} : (Finset (Fin 13))) (e.S c12) := dlp fun x hx hxS => by
   rcases mimp hx with rfl | hx'; exact h1_n12 hxS; rw [msmp hx'] at hxS; exact h2_n12 hxS
 obtain ⟨Nb3, d1, d2, d3, d4, d5, hsub3, hm12, _⟩ :=
   add_edge_to_color e R Nb2 c1' c2' c3' c4' c5' hc12R h12 hL12 hdj_S12
     (fun z hz => by
       rw [hdef2 c12, if_neg hne02_12.symm, hdef1 c12, if_neg hne01_12.symm] at hz
       rcases hmem0 c12 z hz with ⟨h0, rfl⟩ | ⟨h1, _⟩ | ⟨h2, _⟩
       · refine dlp fun u hu1 hu2 => ?_
         rcases mimp hu1 with h1' | h1'
         · rcases mimp hu2 with h2' | h2'; exact h01.symm (h1'.symm.trans h2'); exact f0n1 ⟨c12, h0⟩ ((msmp h2').symm.trans h1')
         · rcases mimp hu2 with h2' | h2'; exact h02.symm ((msmp h1').symm.trans h2'); exact f0n2 ⟨c12, h0⟩ ((msmp h2').symm.trans (msmp h1'))
       · exact absurd h1 (nmer _ _)
       · exact absurd h2 (nmer _ _))
     (fun c hm => by
       rw [hdef2 c, hdef1 c] at hm; split_ifs at hm with hc2' hc1'
       · exact hne01_02 (hc1'.symm.trans hc2')
       · rcases mimp hm with hEq | h'
         · have h : v1 ∈ ({v0, v2} : (Finset (Fin 13))) := hEq ▸ mis _ _
           rcases mimp h with h1' | h1'; exact h01 h1'.symm; exact h12 (msmp h1')
         · exact hnu12 c h'
       · rcases mimp hm with hEq | h'
         · have h : v2 ∈ ({v0, v1} : (Finset (Fin 13))) := hEq ▸ mim (mss _)
           rcases mimp h with h1' | h1'; exact h02 h1'.symm; exact h12 (msmp h1').symm
         · exact hnu12 c h'
       · exact hnu12 c hm)
 refine ⟨Nb3, d1, d2, d3, d4, d5, fun c hcR x hxA => ?_⟩
 have hxP : x ∈ ({v0, v1, v2} : (Finset (Fin 13))) := hPeq ▸ hAsub c hxA
 rcases mimp hxP with hx0 | hx'
 · rw [hx0] at hxA ⊢
   by_cases h1 : c = c01; exact ⟨({v0, v1} : (Finset (Fin 13))), h1 ▸ hsub3 c01 (hsub2 c01 hm01), mis _ _⟩
   by_cases h2 : c = c02; exact ⟨({v0, v2} : (Finset (Fin 13))), h2 ▸ hsub3 c02 hm02, mis _ _⟩
   obtain ⟨z, hz, hxz⟩ := hc0 c (memr ⟨h2, memr ⟨h1, mfr ⟨hcR, hxA⟩⟩⟩)
   exact ⟨z, hsub3 c (hsub2 c (hsub1 c hz)), hxz⟩
 · rcases mimp hx' with hx1 | hx''
   · rw [hx1] at hxA ⊢
     by_cases h1 : c = c01; exact ⟨({v0, v1} : (Finset (Fin 13))), h1 ▸ hsub3 c01 (hsub2 c01 hm01), mim (mss _)⟩
     by_cases h2 : c = c12; exact ⟨({v1, v2} : (Finset (Fin 13))), h2 ▸ hm12, mis _ _⟩
     obtain ⟨z, hz, hxz⟩ := hc1 c (memr ⟨h2, memr ⟨h1, mfr ⟨hcR, hxA⟩⟩⟩)
     exact ⟨z, hsub3 c (hsub2 c (hsub1 c hz)), hxz⟩
   · rw [msmp hx''] at hxA ⊢
     by_cases h1 : c = c02; exact ⟨({v0, v2} : (Finset (Fin 13))), h1 ▸ hsub3 c02 hm02, mim (mss _)⟩
     by_cases h2 : c = c12; exact ⟨({v1, v2} : (Finset (Fin 13))), h2 ▸ hm12, mim (mss _)⟩
     obtain ⟨z, hz, hxz⟩ := hc2 c (memr ⟨h2, memr ⟨h1, mfr ⟨hcR, hxA⟩⟩⟩)
     exact ⟨z, hsub3 c (hsub2 c (hsub1 c hz)), hxz⟩
private lemma mk_E3_2 (e : P3Env)
   {cL : Fin 7} (hrest : ∀ c : Fin 7, c ≠ cL -> e.m c = 2 /\ 6 <= e.w c /\ e.w c <= 8 /\ cap1 e c = 2)
   (A : Fin 7 -> (Finset (Fin 13))) (hAsub : ∀ c, A c ⊆ e.P) (hAcap : ∀ c, (A c).card <= cap1 e c)
   {v0 v1 v2 : Fin 13} (h01 : v0 ≠ v1) (h02 : v0 ≠ v2) (h12 : v1 ≠ v2) (hPeq : e.P = {v0, v1, v2})
   (h0_av2 : ∀ c ∈ (univ.erase cL).filter fun c => v0 ∈ A c, 2 <= e.avail v0 c)
   (h1_av2 : ∀ c ∈ (univ.erase cL).filter fun c => v1 ∈ A c, 2 <= e.avail v1 c)
   (h2_av2 : ∀ c ∈ (univ.erase cL).filter fun c => v2 ∈ A c, 2 <= e.avail v2 c)
   (hL01 : ({v0, v1} : (Finset (Fin 13))) ∈ e.L) (hL02 : ({v0, v2} : (Finset (Fin 13))) ∈ e.L)
   (c01 c02 : Fin 7) (hc01R : c01 ∈ univ.erase cL) (hc02R : c02 ∈ univ.erase cL) (hne : c01 ≠ c02)
   (hc01_n2 : c01 ∉ (univ.erase cL).filter fun c => v2 ∈ A c)
   (h0_n01 : v0 ∉ e.S c01) (h1_n01 : v1 ∉ e.S c01)
   (h0_n02 : v0 ∉ e.S c02) (h2_n02 : v2 ∉ e.S c02)
   (f0 : ↑((((univ.erase cL).filter fun c => v0 ∈ A c).erase c01).erase c02) -> Fin 13)
   (f1 : ↑(((univ.erase cL).filter fun c => v1 ∈ A c).erase c01) -> Fin 13)
   (f2 : ↑(((univ.erase cL).filter fun c => v2 ∈ A c).erase c02) -> Fin 13)
   (i0 : Function.Injective f0)
   (m0 : ∀ c, f0 c ∈ (((e.L.filter fun z => z.card = 2 /\ v0 ∈ z).biUnion fun z => z.erase v0) \ e.S c.1) \ {v1, v2})
   (i1 : Function.Injective f1)
   (m1 : ∀ c, f1 c ∈ (((e.L.filter fun z => z.card = 2 /\ v1 ∈ z).biUnion fun z => z.erase v1) \ e.S c.1) \ {v0, v2})
   (i2 : Function.Injective f2)
   (m2 : ∀ c, f2 c ∈ (((e.L.filter fun z => z.card = 2 /\ v2 ∈ z).biUnion fun z => z.erase v2) \ e.S c.1) \ {v0})
   (d01 : ∀ (c : Fin 7) (ha : c ∈ (((univ.erase cL).filter fun c => v0 ∈ A c).erase c01).erase c02)
     (hb : c ∈ ((univ.erase cL).filter fun c => v1 ∈ A c).erase c01), f0 ⟨c, ha⟩ ≠ f1 ⟨c, hb⟩)
   (d02 : ∀ (c : Fin 7) (ha : c ∈ (((univ.erase cL).filter fun c => v0 ∈ A c).erase c01).erase c02)
     (hb : c ∈ ((univ.erase cL).filter fun c => v2 ∈ A c).erase c02), f0 ⟨c, ha⟩ ≠ f2 ⟨c, hb⟩)
   (d12 : ∀ (c : Fin 7) (ha : c ∈ ((univ.erase cL).filter fun c => v1 ∈ A c).erase c01)
     (hb : c ∈ ((univ.erase cL).filter fun c => v2 ∈ A c).erase c02), f1 ⟨c, ha⟩ ≠ f2 ⟨c, hb⟩ /\ f2 ⟨c, hb⟩ ≠ v1) :
   ∃ N_base : Fin 7 -> Finset (Finset (Fin 13)),
     (∀ c, N_base c ⊆ e.L.filter fun z => z.card = 2) /\
     (∀ c, ∀ e₁ ∈ N_base c, ∀ e₂ ∈ N_base c, e₁ ≠ e₂ -> Disjoint e₁ e₂) /\
     (∀ c, ∀ z ∈ N_base c, Disjoint z (e.S c)) /\
     (∀ c₁ c₂, c₁ ≠ c₂ -> Disjoint (N_base c₁) (N_base c₂)) /\
     (∀ c, c ∉ (univ.erase cL) -> N_base c = ∅) /\
     (∀ c ∈ (univ.erase cL), ∀ x ∈ A c, ∃ z ∈ N_base c, x ∈ z) := by
 let R := (univ : Finset (Fin 7)).erase cL
 let C0 := R.filter fun c => v0 ∈ A c
 let C1 := R.filter fun c => v1 ∈ A c
 let C2 := R.filter fun c => v2 ∈ A c
 let C0' := (C0.erase c01).erase c02
 let C1' := C1.erase c01
 let C2' := C2.erase c02
 have hAcap2 : ∀ c ∈ R, (A c).card <= 2 := fun c hc => by have := hAcap c; rw [(hrest c (memp hc).1).2.2.2] at this; exact this
 have h012 : ∀ c, c ∈ C0 -> c ∈ C1 -> c ∉ C2 := fun c h0 h1 h2 => by
   have hsub : ({v0, v1, v2} : (Finset (Fin 13))) ⊆ A c := isub (mfp h0).2 (isub (mfp h1).2 (ssir (mfp h2).2))
   have hc3 : ({v0, v1, v2} : (Finset (Fin 13))).card = 3 := by
     rw [cinm (by simp only [mem_insert, mem_singleton, h01, h02, or_self, not_false_eq_true]), cpair h12]
   have := clc hsub; have := hAcap2 c (mfp h0).1; omega
 have h0S : ∀ c ∈ C0, v0 ∉ e.S c := fun c hc => not_mem_S_of_avail_pos e.L (e.S c) v0 (show 1 <= e.avail v0 c by have := h0_av2 c hc; omega)
 have h1S : ∀ c ∈ C1, v1 ∉ e.S c := fun c hc => not_mem_S_of_avail_pos e.L (e.S c) v1 (show 1 <= e.avail v1 c by have := h1_av2 c hc; omega)
 have h2S : ∀ c ∈ C2, v2 ∉ e.S c := fun c hc => not_mem_S_of_avail_pos e.L (e.S c) v2 (show 1 <= e.avail v2 c by have := h2_av2 c hc; omega)
 have f0n1 : ∀ c, f0 c ≠ v1 := fun c h => (msdp (m0 c)).2 (h ▸ mis _ _)
 have f0n2 : ∀ c, f0 c ≠ v2 := fun c h => (msdp (m0 c)).2 (h ▸ mim (mss _))
 have f1n0 : ∀ c, f1 c ≠ v0 := fun c h => (msdp (m1 c)).2 (h ▸ mis _ _)
 have f1n2 : ∀ c, f1 c ≠ v2 := fun c h => (msdp (m1 c)).2 (h ▸ mim (mss _))
 have f2n0 : ∀ c, f2 c ≠ v0 := fun c h => (msdp (m2 c)).2 (h ▸ mss _)
 obtain ⟨Nb0, a1, a2, a3, a4, a5, hc0, hc1, hc2, hemp0, hmem0⟩ :=
   mk_nb_three e R h01 h02 h12 C0' C1' C2'
     (((esub _ _).trans (esub _ _)).trans (fsub _ _))
     ((esub _ _).trans (fsub _ _)) ((esub _ _).trans (fsub _ _))
     (fun c h0 h1 h2 => h012 c (mme (mme h0)) (mme h1) (mme h2))
     (fun c hc => h0S c (mme (mme hc)))
     (fun c hc => h1S c (mme hc)) (fun c hc => h2S c (mme hc))
     f0 i0 (fun c => (msdp (m0 c)).1)
     f1 i1 (fun c => (msdp (m1 c)).1)
     f2 i2 (fun c => (msdp (m2 c)).1)
     (fun c h0 h1 => ⟨d01 c h0 h1, f0n1 ⟨c, h0⟩, f1n0 ⟨c, h1⟩⟩)
     (fun c h0 h2 => ⟨d02 c h0 h2, f0n2 ⟨c, h0⟩, f2n0 ⟨c, h2⟩⟩)
     (fun c h1 h2 => ⟨(d12 c h1 h2).1, f1n2 ⟨c, h1⟩, (d12 c h1 h2).2⟩)
     (fun c _ h => f0n1 c h.1) (fun c _ h => f0n2 c h.1) (fun c _ h => f1n2 c h.1)
 have hNb0_01 : Nb0 c01 = ∅ := hemp0 c01 (fun h => (memp (mme h)).1 rfl) (nmer _ _) (fun h => hc01_n2 (mme h))
 have hnu01 : ∀ c, ({v0, v1} : (Finset (Fin 13))) ∉ Nb0 c := fun c hm => by
   rcases hmem0 c {v0, v1} hm with ⟨h0, hEq⟩ | ⟨h1, hEq⟩ | ⟨h2, hEq⟩
   · have h : v1 ∈ ({v0, f0 ⟨c, h0⟩} : (Finset (Fin 13))) := hEq.symm ▸ mim (mss _)
     rcases mimp h with h' | h'; exact h01 h'.symm; exact f0n1 ⟨c, h0⟩ (msmp h').symm
   · have h : v0 ∈ ({v1, f1 ⟨c, h1⟩} : (Finset (Fin 13))) := hEq.symm ▸ mis _ _
     rcases mimp h with h' | h'; exact h01 h'; exact f1n0 ⟨c, h1⟩ (msmp h').symm
   · have h : v2 ∈ ({v0, v1} : (Finset (Fin 13))) := hEq ▸ mis _ _
     rcases mimp h with h' | h'; exact h02 h'.symm; exact h12 (msmp h').symm
 have hnu02 : ∀ c, ({v0, v2} : (Finset (Fin 13))) ∉ Nb0 c := fun c hm => by
   rcases hmem0 c {v0, v2} hm with ⟨h0, hEq⟩ | ⟨h1, hEq⟩ | ⟨h2, hEq⟩
   · have h : v2 ∈ ({v0, f0 ⟨c, h0⟩} : (Finset (Fin 13))) := hEq.symm ▸ mim (mss _)
     rcases mimp h with h' | h'; exact h02 h'.symm; exact f0n2 ⟨c, h0⟩ (msmp h').symm
   · have h : v1 ∈ ({v0, v2} : (Finset (Fin 13))) := hEq ▸ mis _ _
     rcases mimp h with h' | h'; exact h01 h'.symm; exact h12 (msmp h')
   · have h : v0 ∈ ({v2, f2 ⟨c, h2⟩} : (Finset (Fin 13))) := hEq.symm ▸ mis _ _
     rcases mimp h with h' | h'; exact h02 h'; exact f2n0 ⟨c, h2⟩ (msmp h').symm
 have hdj_S01 : Disjoint ({v0, v1} : (Finset (Fin 13))) (e.S c01) := dlp fun x hx hxS => by
   rcases mimp hx with rfl | hx'; exact h0_n01 hxS; rw [msmp hx'] at hxS; exact h1_n01 hxS
 obtain ⟨Nb1, b1, b2, b3, b4, b5, hsub1, hm01, hdef1⟩ :=
   add_edge_to_color e R Nb0 a1 a2 a3 a4 a5 hc01R h01 hL01 hdj_S01
     (fun z hz => by rw [hNb0_01] at hz; exact absurd hz (nme _)) hnu01
 have hdj_S02 : Disjoint ({v0, v2} : (Finset (Fin 13))) (e.S c02) := dlp fun x hx hxS => by
   rcases mimp hx with rfl | hx'; exact h0_n02 hxS; rw [msmp hx'] at hxS; exact h2_n02 hxS
 obtain ⟨Nb2, c1', c2', c3', c4', c5', hsub2, hm02, _⟩ :=
   add_edge_to_color e R Nb1 b1 b2 b3 b4 b5 hc02R h02 hL02 hdj_S02
     (fun z hz => by
       rw [hdef1 c02, if_neg hne.symm] at hz
       rcases hmem0 c02 z hz with ⟨h0, _⟩ | ⟨h1, rfl⟩ | ⟨h2, _⟩
       · exact absurd h0 (nmer _ _)
       · refine dlp fun u hu1 hu2 => ?_
         rcases mimp hu1 with h1' | h1'
         · rcases mimp hu2 with h2' | h2'; exact h01 (h1'.symm.trans h2'); exact f1n0 ⟨c02, h1⟩ ((msmp h2').symm.trans h1')
         · rcases mimp hu2 with h2' | h2'; exact h12.symm ((msmp h1').symm.trans h2'); exact f1n2 ⟨c02, h1⟩ ((msmp h2').symm.trans (msmp h1'))
       · exact absurd h2 (nmer _ _))
     (fun c hm => by
       rw [hdef1 c] at hm; split_ifs at hm with hc
       · rcases mimp hm with hEq | h'
         · have h : v2 ∈ ({v0, v1} : (Finset (Fin 13))) := hEq ▸ mim (mss _)
           rcases mimp h with h1' | h1'; exact h02 h1'.symm; exact h12 (msmp h1').symm
         · exact hnu02 c h'
       · exact hnu02 c hm)
 refine ⟨Nb2, c1', c2', c3', c4', c5', fun c hcR x hxA => ?_⟩
 have hxP : x ∈ ({v0, v1, v2} : (Finset (Fin 13))) := hPeq ▸ hAsub c hxA
 rcases mimp hxP with hx0 | hx'
 · rw [hx0] at hxA ⊢
   by_cases h1 : c = c01; exact ⟨({v0, v1} : (Finset (Fin 13))), h1 ▸ hsub2 c01 hm01, mis _ _⟩
   by_cases h2 : c = c02; exact ⟨({v0, v2} : (Finset (Fin 13))), h2 ▸ hm02, mis _ _⟩
   obtain ⟨z, hz, hxz⟩ := hc0 c (memr ⟨h2, memr ⟨h1, mfr ⟨hcR, hxA⟩⟩⟩)
   exact ⟨z, hsub2 c (hsub1 c hz), hxz⟩
 · rcases mimp hx' with hx1 | hx''
   · rw [hx1] at hxA ⊢
     by_cases h1 : c = c01; exact ⟨({v0, v1} : (Finset (Fin 13))), h1 ▸ hsub2 c01 hm01, mim (mss _)⟩
     obtain ⟨z, hz, hxz⟩ := hc1 c (memr ⟨h1, mfr ⟨hcR, hxA⟩⟩)
     exact ⟨z, hsub2 c (hsub1 c hz), hxz⟩
   · rw [msmp hx''] at hxA ⊢
     by_cases h2 : c = c02; exact ⟨({v0, v2} : (Finset (Fin 13))), h2 ▸ hm02, mim (mss _)⟩
     obtain ⟨z, hz, hxz⟩ := hc2 c (memr ⟨h2, mfr ⟨hcR, hxA⟩⟩)
     exact ⟨z, hsub2 c (hsub1 c hz), hxz⟩
set_option maxHeartbeats 800000 in
private lemma deg2_main_E3_case4_0z
   (e : P3Env)
   {cL : Fin 7} (hcLw : e.w cL <= 4)
   (hrest : ∀ c : Fin 7, c ≠ cL -> e.m c = 2 /\ 6 <= e.w c /\ e.w c <= 8 /\ cap1 e c = 2)
   (T : (Finset (Fin 13))) (hTP : T ⊆ e.P) (hsT : e.s ∈ T)
   (hT_spec :
     (T = {e.s} /\ (∀ v ∈ e.P, v ≠ e.s -> 8 <= e.d2 v) /\ (e.P.card = 3 -> ∀ v ∈ e.P, e.d2 v = 9)) \/
     (∃ y2 ∈ e.P, e.s ≠ y2 /\ T = {e.s, y2} /\
       (e.d2 e.s = 7 \/ e.d2 y2 = 7 \/ (univ.filter fun u : Fin 13 => u ∉ e.P /\ e.d4 u = 0).card <= 1) /\
       True))
   (A : Fin 7 -> (Finset (Fin 13)))
   (hAsub : ∀ c, A c ⊆ e.P) (hAcap : ∀ c, (A c).card <= cap1 e c)
   (hAdeg : ∀ v ∈ e.P, (univ.filter fun c => v ∈ A c).card = if v ∈ T then e.d2 v - 6 else e.d2 v - 5)
   (hAphi : ∀ v ∈ e.P, ∀ j1 j2 : Fin 7, j1 ≠ j2 -> v ∈ A j1 -> 1 <= e.avail v j2 ->
     v ∉ A j2 -> (A j2).card + 1 <= cap1 e j2 -> (A j1).card + 100 * e.avail v j2 <= (A j2).card + 1 + 100 * e.avail v j1)
   (a b d : Fin 13) (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) (hP' : e.P = {a, b, d})
   (hLab : ({a, b} : (Finset (Fin 13))) ∈ e.L) (hLad : ({a, d} : (Finset (Fin 13))) ∈ e.L) (hLbd : ({b, d} : (Finset (Fin 13))) ∈ e.L)
   (ha_av : ∀ c ∈ (univ.erase cL).filter fun c => a ∈ A c, 2 <= e.avail a c)
   (hb_av : ∀ c ∈ (univ.erase cL).filter fun c => b ∈ A c, 2 <= e.avail b c)
   (hd_av : ∀ c ∈ (univ.erase cL).filter fun c => d ∈ A c, 2 <= e.avail d c)
   (ha_ge2 : 2 <= ((univ.erase cL).filter fun c => a ∈ A c).card)
   (hb_ge2 : 2 <= ((univ.erase cL).filter fun c => b ∈ A c).card)
   (hd_ge2 : 2 <= ((univ.erase cL).filter fun c => d ∈ A c).card)
   (hab_ne' : (((univ.erase cL).filter fun c => a ∈ A c) ∩ ((univ.erase cL).filter fun c => b ∈ A c)).Nonempty)
   (had_ne' : (((univ.erase cL).filter fun c => a ∈ A c) ∩ ((univ.erase cL).filter fun c => d ∈ A c)).Nonempty)
   (hbd_ne' : (((univ.erase cL).filter fun c => b ∈ A c) ∩ ((univ.erase cL).filter fun c => d ∈ A c)).Nonempty)
   (hsd2 : ((univ.erase cL).filter fun c => d ∈ A c).card + 2 <= e.d2 d - 4)
   (hUa1 : ∀ c ∈ (univ.erase cL).filter fun c => a ∈ A c, 1 <= ((((e.L.filter fun z => z.card = 2 /\ a ∈ z).biUnion fun z => z.erase a) \ e.S c) \ {b, d}).card)
   (hUb1 : ∀ c ∈ (univ.erase cL).filter fun c => b ∈ A c, 1 <= ((((e.L.filter fun z => z.card = 2 /\ b ∈ z).biUnion fun z => z.erase b) \ e.S c) \ {a, d}).card)
   (hUd1 : ∀ c ∈ (univ.erase cL).filter fun c => d ∈ A c, 1 <= ((((e.L.filter fun z => z.card = 2 /\ d ∈ z).biUnion fun z => z.erase d) \ e.S c) \ {a, b}).card) :
     ∃ N_base : Fin 7 -> Finset (Finset (Fin 13)),
       (∀ c, N_base c ⊆ e.L.filter fun z => z.card = 2) /\
       (∀ c, ∀ e₁ ∈ N_base c, ∀ e₂ ∈ N_base c, e₁ ≠ e₂ -> Disjoint e₁ e₂) /\
       (∀ c, ∀ z ∈ N_base c, Disjoint z (e.S c)) /\
       (∀ c₁ c₂, c₁ ≠ c₂ -> Disjoint (N_base c₁) (N_base c₂)) /\
       (∀ c, c ∉ (univ.erase cL) -> N_base c = ∅) /\
       (∀ c ∈ (univ.erase cL), ∀ x ∈ A c, ∃ z ∈ N_base c, x ∈ z) := by
 let R := (univ : Finset (Fin 7)).erase cL
 let N2 : Fin 13 -> (Finset (Fin 13)) := fun v => (e.L.filter fun z => z.card = 2 /\ v ∈ z).biUnion fun z => z.erase v
 let U : Fin 13 -> Fin 7 -> (Finset (Fin 13)) := fun v c => N2 v \ e.S c
 have hP3 : e.P.card = 3 := by
   rw [hP', cinm (by simp only [mem_insert, mem_singleton, hab, had, or_self, not_false_eq_true]), cpair hbd]
 have hRm2 : ∀ c ∈ R, e.m c = 2 := fun c hc => (hrest c (memp hc).1).1
 have hAcap2 : ∀ c ∈ R, (A c).card <= 2 := fun c hc => by have := hAcap c; rw [(hrest c (memp hc).1).2.2.2] at this; exact this
 have hU_pair : ∀ v ca cb, ca ∈ R -> cb ∈ R -> ca ≠ cb -> e.d2 v - 4 <= (U v ca ∪ U v cb).card := fun v ca cb h1 h2 hne => by
   have h := p3_union_pair e v ca cb hne; rw [hRm2 ca h1, hRm2 cb h2] at h; exact h
 have hpair_sub2 : ∀ (v z1 z2 : Fin 13) (ca cb : Fin 7), ca ∈ R -> cb ∈ R -> ca ≠ cb ->
     e.d2 v - 6 <= ((U v ca \ {z1, z2}) ∪ (U v cb \ {z1, z2})).card := fun v z1 z2 ca cb h1 h2 hne => by
   have hu := hU_pair v ca cb h1 h2 hne
   have hsub : U v ca ∪ U v cb ⊆ ((U v ca \ {z1, z2}) ∪ (U v cb \ {z1, z2})) ∪ ({z1, z2} : (Finset (Fin 13))) := fun x hx => by
     by_cases hxz : x ∈ ({z1, z2} : (Finset (Fin 13))); exact mur_ _ hxz
     rcases mump hx with h | h
     · exact mul_ _ (mul_ _ (msdr ⟨h, hxz⟩))
     · exact mul_ _ (mur_ _ (msdr ⟨h, hxz⟩))
   have := clc hsub; have := cul ((U v ca \ {z1, z2}) ∪ (U v cb \ {z1, z2})) ({z1, z2} : (Finset (Fin 13)))
   have := cil z1 ({z2} : (Finset (Fin 13))); rw [csing] at this; omega
 have hzero_big : ∀ (v z1 z2 : Fin 13) (hz : z1 ≠ z2) (c_b : Fin 7) (hcbR : c_b ∈ R), U v c_b = {z1, z2} ->
     ∀ c ∈ R, c ≠ c_b -> e.d2 v - 6 <= (U v c \ {z1, z2}).card := fun v z1 z2 hz c_b hcbR heq c hcR hne => by
   have hu := hU_pair v c_b c hcbR hcR hne.symm
   have hsub : U v c_b ∪ U v c ⊆ (U v c \ {z1, z2}) ∪ ({z1, z2} : (Finset (Fin 13))) := fun x hx => by
     by_cases hx2 : x ∈ ({z1, z2} : (Finset (Fin 13))); exact mur_ _ hx2
     rcases mump hx with h | h; rw [heq] at h; exact absurd h hx2; exact mul_ _ (msdr ⟨h, hx2⟩)
   have := clc hsub; have := cul (U v c \ {z1, z2}) ({z1, z2} : (Finset (Fin 13))); rw [cpair hz] at this; omega
 have hnsup_of_zero : ∀ {v z1 z2 : Fin 13} {Cv : Finset (Fin 7)}, z1 ≠ z2 ->
     (∀ c ∈ Cv, v ∉ e.S c) -> (v ∉ e.S cL -> v ∉ A cL -> ∀ c ∈ Cv, e.d2 v - 4 <= e.avail v c) -> 7 <= e.d2 v ->
     (∃ c ∈ Cv, U v c = {z1, z2}) -> v ∈ e.S cL \/ v ∈ A cL := fun {v z1 z2 Cv} hz hvS hvsup hd7 ⟨c, hc, heq⟩ => by
   by_contra h; push Not at h
   have h1 := hvsup h.1 h.2 c hc
   have h2 : (U v c).card = e.avail v c := card_N2_sdiff_eq_avail e.L e.hlin v (e.S c) (hvS c hc)
   rw [heq, cpair hz] at h2; omega
 let Ca := R.filter fun c => a ∈ A c
 let Cb := R.filter fun c => b ∈ A c
 let Cd := R.filter fun c => d ∈ A c
 have haP : a ∈ e.P := hP' ▸ mis _ _
 have hbP : b ∈ e.P := hP' ▸ mim (mis _ _)
 have hdP : d ∈ e.P := hP' ▸ mim (mim (mss _))
 have ⟨hfa_d, hfa_s⟩ := branchB_vertex_facts e hcLw T A hAsub hAdeg hAphi haP
 have ⟨hfb_d, hfb_s⟩ := branchB_vertex_facts e hcLw T A hAsub hAdeg hAphi hbP
 have ⟨hfd_d, _⟩ := branchB_vertex_facts e hcLw T A hAsub hAdeg hAphi hdP
 change Ca.card + (if a ∈ A cL then 1 else 0) = (if a ∈ T then e.d2 a - 6 else e.d2 a - 5) at hfa_d
 change Cb.card + (if b ∈ A cL then 1 else 0) = (if b ∈ T then e.d2 b - 6 else e.d2 b - 5) at hfb_d
 change Cd.card + (if d ∈ A cL then 1 else 0) = (if d ∈ T then e.d2 d - 6 else e.d2 d - 5) at hfd_d
 change 2 <= Ca.card at ha_ge2; change 2 <= Cb.card at hb_ge2; change 2 <= Cd.card at hd_ge2
 change Cd.card + 2 <= e.d2 d - 4 at hsd2
 change (Ca ∩ Cb).Nonempty at hab_ne'; change (Ca ∩ Cd).Nonempty at had_ne'; change (Cb ∩ Cd).Nonempty at hbd_ne'
 have hda7 : 7 <= e.d2 a := (mfp haP).2; have hdb7 : 7 <= e.d2 b := (mfp hbP).2; have hdd7 : 7 <= e.d2 d := (mfp hdP).2
 have hsa1 : Ca.card + 1 <= e.d2 a - 4 := by split_ifs at hfa_d <;> omega
 have hsb1 : Cb.card + 1 <= e.d2 b - 4 := by split_ifs at hfb_d <;> omega
 have habd : ∀ c, c ∈ Ca -> c ∈ Cb -> c ∉ Cd := fun c h0 h1 h2 => by
   have hsub : ({a, b, d} : (Finset (Fin 13))) ⊆ A c := isub (mfp h0).2 (isub (mfp h1).2 (ssir (mfp h2).2))
   have hc3 : ({a, b, d} : (Finset (Fin 13))).card = 3 := by
     rw [cinm (by simp only [mem_insert, mem_singleton, hab, had, or_self, not_false_eq_true]), cpair hbd]
   have := clc hsub; have := hAcap2 c (mfp h0).1; omega
 have haS : ∀ c ∈ Ca, a ∉ e.S c := fun c hc => not_mem_S_of_avail_pos e.L (e.S c) a (show 1 <= e.avail a c by have := ha_av c hc; omega)
 have hbS : ∀ c ∈ Cb, b ∉ e.S c := fun c hc => not_mem_S_of_avail_pos e.L (e.S c) b (show 1 <= e.avail b c by have := hb_av c hc; omega)
 have hdS : ∀ c ∈ Cd, d ∉ e.S c := fun c hc => not_mem_S_of_avail_pos e.L (e.S c) d (show 1 <= e.avail d c by have := hd_av c hc; omega)
 obtain ⟨cad, hcad_in, cbd, hcbd_in, hUd_ge2⟩ :
     ∃ cad ∈ Ca ∩ Cd, ∃ cbd ∈ Cb ∩ Cd,
       ∀ c ∈ (Cd.erase cad).erase cbd, c ∈ Ca \/ c ∈ Cb -> 2 <= (U d c \ {a, b}).card := by
   by_cases h9d : 9 <= e.d2 d
   · by_cases hs : ∃ c0 ∈ Ca ∩ Cd, (U d c0 \ {a, b}).card <= 1
     · obtain ⟨c0, hc0, hlt⟩ := hs; obtain ⟨c1, hc1⟩ := hbd_ne'
       refine ⟨c0, hc0, c1, hc1, fun c hc _ => ?_⟩
       have hne : c0 ≠ c := (memp (mme hc)).1.symm
       have hu := hpair_sub2 d a b c0 c (mfp (minp hc0).2).1 (mfp (mme (mme hc))).1 hne
       have := cul (U d c0 \ {a, b}) (U d c \ {a, b}); omega
     · push Not at hs
       by_cases hs2 : ∃ c1 ∈ Cb ∩ Cd, (U d c1 \ {a, b}).card <= 1
       · obtain ⟨c1, hc1, hlt⟩ := hs2; obtain ⟨c0, hc0⟩ := had_ne'
         refine ⟨c0, hc0, c1, hc1, fun c hc _ => ?_⟩
         have hne : c1 ≠ c := (memp hc).1.symm
         have hu := hpair_sub2 d a b c1 c (mfp (minp hc1).2).1 (mfp (mme (mme hc))).1 hne
         have := cul (U d c1 \ {a, b}) (U d c \ {a, b}); omega
       · push Not at hs2; obtain ⟨c0, hc0⟩ := had_ne'; obtain ⟨c1, hc1⟩ := hbd_ne'
         refine ⟨c0, hc0, c1, hc1, fun c hc hm => ?_⟩
         have hcd := mme (mme hc)
         rcases hm with ha' | hb'; exact hs c (minr ⟨ha', hcd⟩); exact hs2 c (minr ⟨hb', hcd⟩)
   · obtain ⟨c0, hc0⟩ := had_ne'; obtain ⟨c1, hc1⟩ := hbd_ne'
     have hne : c0 ≠ c1 := fun h => habd c0 (minp hc0).1 (h ▸ (minp hc1).1) (minp hc0).2
     refine ⟨c0, hc0, c1, hc1, fun c hc _ => False.elim ?_⟩
     have hpos : 1 <= ((Cd.erase c0).erase c1).card := cp_r ⟨c, hc⟩
     rw [ceom (memr ⟨hne.symm, (minp hc1).2⟩), ceom (minp hc0).2] at hpos; omega
 obtain ⟨cab, hcab_in, hno_ab1⟩ :
     ∃ cab ∈ Ca ∩ Cb, ∀ c ∈ ((Ca.erase cab).erase cad) ∩ ((Cb.erase cab).erase cbd),
       2 <= (U a c \ {b, d}).card \/ 2 <= (U b c \ {a, d}).card := by
   by_cases h9a : 9 <= e.d2 a
   · by_cases hs : ∃ c0 ∈ Ca ∩ Cb, (U a c0 \ {b, d}).card <= 1
     · obtain ⟨c0, hc0, hlt⟩ := hs; refine ⟨c0, hc0, fun c hc => Or.inl ?_⟩
       have hne : c0 ≠ c := (memp (mme (minp hc).1)).1.symm
       have hu := hpair_sub2 a b d c0 c (mfp (minp hc0).1).1 (mfp (mme (mme (minp hc).1))).1 hne
       have := cul (U a c0 \ {b, d}) (U a c \ {b, d}); omega
     · push Not at hs; obtain ⟨c0, hc0⟩ := hab_ne'
       exact ⟨c0, hc0, fun c hc => Or.inl (hs c (minr ⟨mme (mme (minp hc).1), mme (mme (minp hc).2)⟩))⟩
   · by_cases h9b : 9 <= e.d2 b
     · by_cases hs : ∃ c0 ∈ Ca ∩ Cb, (U b c0 \ {a, d}).card <= 1
       · obtain ⟨c0, hc0, hlt⟩ := hs; refine ⟨c0, hc0, fun c hc => Or.inr ?_⟩
         have hne : c0 ≠ c := (memp (mme (minp hc).1)).1.symm
         have hu := hpair_sub2 b a d c0 c (mfp (minp hc0).2).1 (mfp (mme (mme (minp hc).2))).1 hne
         have := cul (U b c0 \ {a, d}) (U b c \ {a, d}); omega
       · push Not at hs; obtain ⟨c0, hc0⟩ := hab_ne'
         exact ⟨c0, hc0, fun c hc => Or.inr (hs c (minr ⟨mme (mme (minp hc).1), mme (mme (minp hc).2)⟩))⟩
     ·
       obtain ⟨c0, hc0⟩ := hab_ne'
       refine ⟨c0, hc0, fun c hc => ?_⟩
       have h0a := (minp hc0).1; have h0b := (minp hc0).2
       have had_a := (minp hcad_in).1; have hbd_b := (minp hcbd_in).1
       have hne_0ad : c0 ≠ cad := fun h => habd c0 h0a h0b (h ▸ (minp hcad_in).2)
       have hne_0bd : c0 ≠ cbd := fun h => habd c0 h0a h0b (h ▸ (minp hcbd_in).2)
       have ha_pos : 1 <= ((Ca.erase c0).erase cad).card := cp_r ⟨c, (minp hc).1⟩
       have hb_pos : 1 <= ((Cb.erase c0).erase cbd).card := cp_r ⟨c, (minp hc).2⟩
       rw [ceom (memr ⟨hne_0ad.symm, had_a⟩), ceom h0a] at ha_pos
       rw [ceom (memr ⟨hne_0bd.symm, hbd_b⟩), ceom h0b] at hb_pos
       have ha_nA : a ∉ A cL := fun h => by rw [if_pos h] at hfa_d; split_ifs at hfa_d <;> omega
       have hb_nA : b ∉ A cL := fun h => by rw [if_pos h] at hfb_d; split_ifs at hfb_d <;> omega
       have h8a : e.d2 a = 8 := by split_ifs at hfa_d <;> omega
       have h8b : e.d2 b = 8 := by split_ifs at hfb_d <;> omega
       by_cases haSL : a ∈ e.S cL
       · right
         have hb_nSL : b ∉ e.S cL := fun h => branchB_no_edge_in_ScL e hcLw hab haSL h hLab
         have hcb := mme (mme (minp hc).2)
         have hsup := hfb_s hb_nSL hb_nA c hcb
         have hcard : (U b c).card = e.avail b c := card_N2_sdiff_eq_avail e.L e.hlin b (e.S c) (hbS c hcb)
         have := csdi (U b c) ({a, d} : (Finset (Fin 13)))
         have := clc (inter_subset_right : U b c ∩ ({a, d} : (Finset (Fin 13))) ⊆ ({a, d} : (Finset (Fin 13)))); rw [cpair had] at this; omega
       · left
         have hca := mme (mme (minp hc).1)
         have hsup := hfa_s haSL ha_nA c hca
         have hcard : (U a c).card = e.avail a c := card_N2_sdiff_eq_avail e.L e.hlin a (e.S c) (haS c hca)
         have := csdi (U a c) ({b, d} : (Finset (Fin 13)))
         have := clc (inter_subset_right : U a c ∩ ({b, d} : (Finset (Fin 13))) ⊆ ({b, d} : (Finset (Fin 13)))); rw [cpair hbd] at this; omega
 have hcab_a := (minp hcab_in).1; have hcab_b := (minp hcab_in).2
 have hcad_a := (minp hcad_in).1; have hcad_d := (minp hcad_in).2
 have hcbd_b := (minp hcbd_in).1; have hcbd_d := (minp hcbd_in).2
 have hne_ab_ad : cab ≠ cad := fun h => habd cab hcab_a hcab_b (h ▸ hcad_d)
 have hne_ab_bd : cab ≠ cbd := fun h => habd cab hcab_a hcab_b (h ▸ hcbd_d)
 have hne_ad_bd : cad ≠ cbd := fun h => habd cad hcad_a (h ▸ hcbd_b) hcad_d
 obtain ⟨fa, fb, fd, ia, ma, ib, mb, id_, md, d01, d02, d12⟩ :=
   hall_three_general ((Ca.erase cab).erase cad) ((Cb.erase cab).erase cbd) ((Cd.erase cad).erase cbd)
     (fun c h0 h1 h2 => habd c (mme (mme h0)) (mme (mme h1)) (mme (mme h2)))
     (fun c => U a c \ {b, d}) (fun c => U b c \ {a, d}) (fun c => U d c \ {a, b})
     (fun c hc => hUa1 c (mme (mme hc)))
     (fun ca ha cb hb hne => by have := hpair_sub2 a b d ca cb (mfp (mme (mme ha))).1 (mfp (mme (mme hb))).1 hne; rw [ceom (memr ⟨hne_ab_ad.symm, hcad_a⟩), ceom hcab_a]; omega)
     (fun c hc => hUb1 c (mme (mme hc)))
     (fun ca ha cb hb hne => by have := hpair_sub2 b a d ca cb (mfp (mme (mme ha))).1 (mfp (mme (mme hb))).1 hne; rw [ceom (memr ⟨hne_ab_bd.symm, hcbd_b⟩), ceom hcab_b]; omega)
     (fun c hc => hUd1 c (mme (mme hc)))
     (fun ca ha cb hb hne => by have := hpair_sub2 d a b ca cb (mfp (mme (mme ha))).1 (mfp (mme (mme hb))).1 hne; rw [ceom (memr ⟨hne_ad_bd.symm, hcbd_d⟩), ceom hcad_d]; omega)
     (fun c hc ⟨hEq, h1⟩ => by rcases hno_ab1 c hc with h | h; omega; rw [hEq] at h1; omega)
     (fun c hc ⟨hEq, h1⟩ => by have := hUd_ge2 c (minp hc).2 (Or.inl (mme (mme (minp hc).1))); rw [hEq] at h1; omega)
     (fun c hc ⟨hEq, h1⟩ => by have := hUd_ge2 c (minp hc).2 (Or.inr (mme (mme (minp hc).1))); rw [hEq] at h1; omega)
     (fun c hc h1 => ⟨fun hb' => by have := hUd_ge2 c hc (Or.inr (mme (mme hb'))); omega,
       fun ha' => by have := hUd_ge2 c hc (Or.inl (mme (mme ha'))); omega⟩)
 exact mk_E3_3 e hrest A hAsub hAcap hab had hbd hP' ha_av hb_av hd_av hLab hLad hLbd
   cab cad cbd (mfp hcab_a).1 (mfp hcad_a).1 (mfp hcbd_b).1 hne_ab_ad hne_ab_bd hne_ad_bd
   (haS cab hcab_a) (hbS cab hcab_b) (haS cad hcad_a) (hdS cad hcad_d) (hbS cbd hcbd_b) (hdS cbd hcbd_d)
   fa fb fd ia ma ib mb id_ md d01 d02 d12
set_option maxHeartbeats 1200000 in
private lemma deg2_main_E3_case4_1z
   (e : P3Env)
   {cL : Fin 7} (hcLw : e.w cL <= 4)
   (hrest : ∀ c : Fin 7, c ≠ cL -> e.m c = 2 /\ 6 <= e.w c /\ e.w c <= 8 /\ cap1 e c = 2)
   (T : (Finset (Fin 13))) (hTP : T ⊆ e.P) (hsT : e.s ∈ T)
   (hT_spec :
     (T = {e.s} /\ (∀ v ∈ e.P, v ≠ e.s -> 8 <= e.d2 v) /\ (e.P.card = 3 -> ∀ v ∈ e.P, e.d2 v = 9)) \/
     (∃ y2 ∈ e.P, e.s ≠ y2 /\ T = {e.s, y2} /\
       (e.d2 e.s = 7 \/ e.d2 y2 = 7 \/ (univ.filter fun u : Fin 13 => u ∉ e.P /\ e.d4 u = 0).card <= 1) /\
       True))
   (A : Fin 7 -> (Finset (Fin 13)))
   (hAsub : ∀ c, A c ⊆ e.P) (hAcap : ∀ c, (A c).card <= cap1 e c)
   (hAdeg : ∀ v ∈ e.P, (univ.filter fun c => v ∈ A c).card = if v ∈ T then e.d2 v - 6 else e.d2 v - 5)
   (hAphi : ∀ v ∈ e.P, ∀ j1 j2 : Fin 7, j1 ≠ j2 -> v ∈ A j1 -> 1 <= e.avail v j2 ->
     v ∉ A j2 -> (A j2).card + 1 <= cap1 e j2 -> (A j1).card + 100 * e.avail v j2 <= (A j2).card + 1 + 100 * e.avail v j1)
   (a b d : Fin 13) (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) (hP' : e.P = {a, b, d})
   (hLab : ({a, b} : (Finset (Fin 13))) ∈ e.L) (hLad : ({a, d} : (Finset (Fin 13))) ∈ e.L) (hLbd : ({b, d} : (Finset (Fin 13))) ∈ e.L)
   (ha_av : ∀ c ∈ (univ.erase cL).filter fun c => a ∈ A c, 2 <= e.avail a c)
   (hb_av : ∀ c ∈ (univ.erase cL).filter fun c => b ∈ A c, 2 <= e.avail b c)
   (hd_av : ∀ c ∈ (univ.erase cL).filter fun c => d ∈ A c, 2 <= e.avail d c)
   (ha_ge2 : 2 <= ((univ.erase cL).filter fun c => a ∈ A c).card)
   (hb_ge2 : 2 <= ((univ.erase cL).filter fun c => b ∈ A c).card)
   (hd_ge2 : 2 <= ((univ.erase cL).filter fun c => d ∈ A c).card)
   (hab_ne' : (((univ.erase cL).filter fun c => a ∈ A c) ∩ ((univ.erase cL).filter fun c => b ∈ A c)).Nonempty)
   (had_ne' : (((univ.erase cL).filter fun c => a ∈ A c) ∩ ((univ.erase cL).filter fun c => d ∈ A c)).Nonempty)
   (hbd_ne' : (((univ.erase cL).filter fun c => b ∈ A c) ∩ ((univ.erase cL).filter fun c => d ∈ A c)).Nonempty)
   (c_ba : Fin 7) (hcba_a : c_ba ∈ (univ.erase cL).filter fun c => a ∈ A c)
   (hcba_eq : ((e.L.filter fun z => z.card = 2 /\ a ∈ z).biUnion fun z => z.erase a) \ e.S c_ba = {b, d})
   (hUb1 : ∀ c ∈ (univ.erase cL).filter fun c => b ∈ A c, 1 <= ((((e.L.filter fun z => z.card = 2 /\ b ∈ z).biUnion fun z => z.erase b) \ e.S c) \ {a, d}).card)
   (hUd1 : ∀ c ∈ (univ.erase cL).filter fun c => d ∈ A c, 1 <= ((((e.L.filter fun z => z.card = 2 /\ d ∈ z).biUnion fun z => z.erase d) \ e.S c) \ {a, b}).card) :
     ∃ N_base : Fin 7 -> Finset (Finset (Fin 13)),
       (∀ c, N_base c ⊆ e.L.filter fun z => z.card = 2) /\
       (∀ c, ∀ e₁ ∈ N_base c, ∀ e₂ ∈ N_base c, e₁ ≠ e₂ -> Disjoint e₁ e₂) /\
       (∀ c, ∀ z ∈ N_base c, Disjoint z (e.S c)) /\
       (∀ c₁ c₂, c₁ ≠ c₂ -> Disjoint (N_base c₁) (N_base c₂)) /\
       (∀ c, c ∉ (univ.erase cL) -> N_base c = ∅) /\
       (∀ c ∈ (univ.erase cL), ∀ x ∈ A c, ∃ z ∈ N_base c, x ∈ z) := by
 let R := (univ : Finset (Fin 7)).erase cL
 let N2 : Fin 13 -> (Finset (Fin 13)) := fun v => (e.L.filter fun z => z.card = 2 /\ v ∈ z).biUnion fun z => z.erase v
 let U : Fin 13 -> Fin 7 -> (Finset (Fin 13)) := fun v c => N2 v \ e.S c
 have hP3 : e.P.card = 3 := by
   rw [hP', cinm (by simp only [mem_insert, mem_singleton, hab, had, or_self, not_false_eq_true]), cpair hbd]
 have hRm2 : ∀ c ∈ R, e.m c = 2 := fun c hc => (hrest c (memp hc).1).1
 have hAcap2 : ∀ c ∈ R, (A c).card <= 2 := fun c hc => by have := hAcap c; rw [(hrest c (memp hc).1).2.2.2] at this; exact this
 have hU_pair : ∀ v ca cb, ca ∈ R -> cb ∈ R -> ca ≠ cb -> e.d2 v - 4 <= (U v ca ∪ U v cb).card := fun v ca cb h1 h2 hne => by
   have h := p3_union_pair e v ca cb hne; rw [hRm2 ca h1, hRm2 cb h2] at h; exact h
 have hpair_sub2 : ∀ (v z1 z2 : Fin 13) (ca cb : Fin 7), ca ∈ R -> cb ∈ R -> ca ≠ cb ->
     e.d2 v - 6 <= ((U v ca \ {z1, z2}) ∪ (U v cb \ {z1, z2})).card := fun v z1 z2 ca cb h1 h2 hne => by
   have hu := hU_pair v ca cb h1 h2 hne
   have hsub : U v ca ∪ U v cb ⊆ ((U v ca \ {z1, z2}) ∪ (U v cb \ {z1, z2})) ∪ ({z1, z2} : (Finset (Fin 13))) := fun x hx => by
     by_cases hxz : x ∈ ({z1, z2} : (Finset (Fin 13))); exact mur_ _ hxz
     rcases mump hx with h | h
     · exact mul_ _ (mul_ _ (msdr ⟨h, hxz⟩))
     · exact mul_ _ (mur_ _ (msdr ⟨h, hxz⟩))
   have := clc hsub; have := cul ((U v ca \ {z1, z2}) ∪ (U v cb \ {z1, z2})) ({z1, z2} : (Finset (Fin 13)))
   have := cil z1 ({z2} : (Finset (Fin 13))); rw [csing] at this; omega
 have hzero_big : ∀ (v z1 z2 : Fin 13) (hz : z1 ≠ z2) (c_b : Fin 7) (hcbR : c_b ∈ R), U v c_b = {z1, z2} ->
     ∀ c ∈ R, c ≠ c_b -> e.d2 v - 6 <= (U v c \ {z1, z2}).card := fun v z1 z2 hz c_b hcbR heq c hcR hne => by
   have hu := hU_pair v c_b c hcbR hcR hne.symm
   have hsub : U v c_b ∪ U v c ⊆ (U v c \ {z1, z2}) ∪ ({z1, z2} : (Finset (Fin 13))) := fun x hx => by
     by_cases hx2 : x ∈ ({z1, z2} : (Finset (Fin 13))); exact mur_ _ hx2
     rcases mump hx with h | h; rw [heq] at h; exact absurd h hx2; exact mul_ _ (msdr ⟨h, hx2⟩)
   have := clc hsub; have := cul (U v c \ {z1, z2}) ({z1, z2} : (Finset (Fin 13))); rw [cpair hz] at this; omega
 have hnsup_of_zero : ∀ {v z1 z2 : Fin 13} {Cv : Finset (Fin 7)}, z1 ≠ z2 ->
     (∀ c ∈ Cv, v ∉ e.S c) -> (v ∉ e.S cL -> v ∉ A cL -> ∀ c ∈ Cv, e.d2 v - 4 <= e.avail v c) -> 7 <= e.d2 v ->
     (∃ c ∈ Cv, U v c = {z1, z2}) -> v ∈ e.S cL \/ v ∈ A cL := fun {v z1 z2 Cv} hz hvS hvsup hd7 ⟨c, hc, heq⟩ => by
   by_contra h; push Not at h
   have h1 := hvsup h.1 h.2 c hc
   have h2 : (U v c).card = e.avail v c := card_N2_sdiff_eq_avail e.L e.hlin v (e.S c) (hvS c hc)
   rw [heq, cpair hz] at h2; omega
 let Ca := R.filter fun c => a ∈ A c
 let Cb := R.filter fun c => b ∈ A c
 let Cd := R.filter fun c => d ∈ A c
 have haP : a ∈ e.P := hP' ▸ mis _ _
 have hbP : b ∈ e.P := hP' ▸ mim (mis _ _)
 have hdP : d ∈ e.P := hP' ▸ mim (mim (mss _))
 have ⟨hfa_d, hfa_s⟩ := branchB_vertex_facts e hcLw T A hAsub hAdeg hAphi haP
 have ⟨hfb_d, hfb_s⟩ := branchB_vertex_facts e hcLw T A hAsub hAdeg hAphi hbP
 have ⟨hfd_d, hfd_s⟩ := branchB_vertex_facts e hcLw T A hAsub hAdeg hAphi hdP
 change Ca.card + (if a ∈ A cL then 1 else 0) = (if a ∈ T then e.d2 a - 6 else e.d2 a - 5) at hfa_d
 change Cb.card + (if b ∈ A cL then 1 else 0) = (if b ∈ T then e.d2 b - 6 else e.d2 b - 5) at hfb_d
 change Cd.card + (if d ∈ A cL then 1 else 0) = (if d ∈ T then e.d2 d - 6 else e.d2 d - 5) at hfd_d
 change 2 <= Ca.card at ha_ge2; change 2 <= Cb.card at hb_ge2; change 2 <= Cd.card at hd_ge2
 change c_ba ∈ Ca at hcba_a
 change (Ca ∩ Cb).Nonempty at hab_ne'; change (Ca ∩ Cd).Nonempty at had_ne'; change (Cb ∩ Cd).Nonempty at hbd_ne'
 have hda7 : 7 <= e.d2 a := (mfp haP).2; have hdb7 : 7 <= e.d2 b := (mfp hbP).2; have hdd7 : 7 <= e.d2 d := (mfp hdP).2
 have hsa1 : Ca.card + 1 <= e.d2 a - 4 := by split_ifs at hfa_d <;> omega
 have hsb1 : Cb.card + 1 <= e.d2 b - 4 := by split_ifs at hfb_d <;> omega
 have hsd1 : Cd.card + 1 <= e.d2 d - 4 := by split_ifs at hfd_d <;> omega
 have habd : ∀ c, c ∈ Ca -> c ∈ Cb -> c ∉ Cd := fun c h0 h1 h2 => by
   have hsub : ({a, b, d} : (Finset (Fin 13))) ⊆ A c := isub (mfp h0).2 (isub (mfp h1).2 (ssir (mfp h2).2))
   have hc3 : ({a, b, d} : (Finset (Fin 13))).card = 3 := by
     rw [cinm (by simp only [mem_insert, mem_singleton, hab, had, or_self, not_false_eq_true]), cpair hbd]
   have := clc hsub; have := hAcap2 c (mfp h0).1; omega
 have haS : ∀ c ∈ Ca, a ∉ e.S c := fun c hc => not_mem_S_of_avail_pos e.L (e.S c) a (show 1 <= e.avail a c by have := ha_av c hc; omega)
 have hbS : ∀ c ∈ Cb, b ∉ e.S c := fun c hc => not_mem_S_of_avail_pos e.L (e.S c) b (show 1 <= e.avail b c by have := hb_av c hc; omega)
 have hdS : ∀ c ∈ Cd, d ∉ e.S c := fun c hc => not_mem_S_of_avail_pos e.L (e.S c) d (show 1 <= e.avail d c by have := hd_av c hc; omega)
 have hb_nScba : b ∉ e.S c_ba := (msdp (hcba_eq ▸ mis b {d})).2
 have hd_nScba : d ∉ e.S c_ba := (msdp (hcba_eq ▸ mim (mss d))).2
 have hdo_ab : ∀ (x y : Fin 13) (hax : a ≠ x) (hay : a ≠ y) (hxy : x ≠ y)
     (hPxy : e.P = {a, x, y}) (hLax : ({a, x} : (Finset (Fin 13))) ∈ e.L) (hLay : ({a, y} : (Finset (Fin 13))) ∈ e.L) (hLxy : ({x, y} : (Finset (Fin 13))) ∈ e.L)
     (hx_av : ∀ c ∈ R.filter fun c => x ∈ A c, 2 <= e.avail x c)
     (hy_av : ∀ c ∈ R.filter fun c => y ∈ A c, 2 <= e.avail y c)
     (hx_ge2 : 2 <= (R.filter fun c => x ∈ A c).card) (hy_ge2 : 2 <= (R.filter fun c => y ∈ A c).card)
     (hax_ne : ((R.filter fun c => a ∈ A c) ∩ (R.filter fun c => x ∈ A c)).Nonempty)
     (hay_ne : ((R.filter fun c => a ∈ A c) ∩ (R.filter fun c => y ∈ A c)).Nonempty)
     (hxy_ne : ((R.filter fun c => x ∈ A c) ∩ (R.filter fun c => y ∈ A c)).Nonempty)
     (hcba_ny : c_ba ∉ R.filter fun c => y ∈ A c) (hx_nScba : x ∉ e.S c_ba)
     (hUx1 : ∀ c ∈ R.filter fun c => x ∈ A c, 1 <= (U x c \ {a, y}).card)
     (hUy1 : ∀ c ∈ R.filter fun c => y ∈ A c, 1 <= (U y c \ {a, x}).card)
     (hxy_eq : (x = b /\ y = d) \/ (x = d /\ y = b))
     (hx_sl : ((R.filter fun c => x ∈ A c).erase c_ba).card + 1 <= e.d2 x - 5),
     ∃ N_base : Fin 7 -> Finset (Finset (Fin 13)),
       (∀ c, N_base c ⊆ e.L.filter fun z => z.card = 2) /\
       (∀ c, ∀ e₁ ∈ N_base c, ∀ e₂ ∈ N_base c, e₁ ≠ e₂ -> Disjoint e₁ e₂) /\
       (∀ c, ∀ z ∈ N_base c, Disjoint z (e.S c)) /\
       (∀ c₁ c₂, c₁ ≠ c₂ -> Disjoint (N_base c₁) (N_base c₂)) /\
       (∀ c, c ∉ R -> N_base c = ∅) /\
       (∀ c ∈ R, ∀ x ∈ A c, ∃ z ∈ N_base c, x ∈ z) :=
   fun x y hax hay hxy hPxy hLax hLay hLxy hx_av hy_av hx_ge2 hy_ge2 hax_ne hay_ne hxy_ne hcba_ny hx_nScba hUx1 hUy1 hxy_eq hx_sl => by
     let Cx := R.filter fun c => x ∈ A c
     let Cy := R.filter fun c => y ∈ A c
     have hxP : x ∈ e.P := hPxy ▸ mim (mis _ _)
     have hyP : y ∈ e.P := hPxy ▸ mim (mim (mss _))
     have ⟨hfx_d, hfx_s⟩ := branchB_vertex_facts e hcLw T A hAsub hAdeg hAphi hxP
     have ⟨hfy_d, hfy_s⟩ := branchB_vertex_facts e hcLw T A hAsub hAdeg hAphi hyP
     change Cx.card + (if x ∈ A cL then 1 else 0) = (if x ∈ T then e.d2 x - 6 else e.d2 x - 5) at hfx_d
     change Cy.card + (if y ∈ A cL then 1 else 0) = (if y ∈ T then e.d2 y - 6 else e.d2 y - 5) at hfy_d
     change 2 <= Cx.card at hx_ge2; change 2 <= Cy.card at hy_ge2
     change (Cx.erase c_ba).card + 1 <= e.d2 x - 5 at hx_sl
     change (Ca ∩ Cx).Nonempty at hax_ne; change (Ca ∩ Cy).Nonempty at hay_ne; change (Cx ∩ Cy).Nonempty at hxy_ne
     change c_ba ∉ Cy at hcba_ny
     have hdx7 : 7 <= e.d2 x := (mfp hxP).2; have hdy7 : 7 <= e.d2 y := (mfp hyP).2
     have hsy1 : Cy.card + 1 <= e.d2 y - 4 := by split_ifs at hfy_d <;> omega
     have hxS : ∀ c ∈ Cx, x ∉ e.S c := fun c hc => not_mem_S_of_avail_pos e.L (e.S c) x (show 1 <= e.avail x c by have := hx_av c hc; omega)
     have hyS : ∀ c ∈ Cy, y ∉ e.S c := fun c hc => not_mem_S_of_avail_pos e.L (e.S c) y (show 1 <= e.avail y c by have := hy_av c hc; omega)
     have haxy : ∀ c, c ∈ Ca -> c ∈ Cx -> c ∉ Cy := fun c h0 h1 h2 => by
       rcases hxy_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact habd c h0 h1 h2; exact habd c h0 h2 h1
     obtain ⟨cay, hcay_in⟩ := hay_ne
     have hcay_a := (minp hcay_in).1; have hcay_y := (minp hcay_in).2
     have hne_ba_ay : c_ba ≠ cay := fun h => hcba_ny (h ▸ hcay_y)
     obtain ⟨cxy, hcxy_in, hno_xy1⟩ :
         ∃ cxy ∈ Cx ∩ Cy, ∀ c ∈ ((Cx.erase c_ba).erase cxy) ∩ ((Cy.erase cay).erase cxy),
           2 <= (U x c \ {a, y}).card \/ 2 <= (U y c \ {a, x}).card := by
       by_cases h9x : 9 <= e.d2 x
       · by_cases hs : ∃ c0 ∈ Cx ∩ Cy, (U x c0 \ {a, y}).card <= 1
         · obtain ⟨c0, hc0, hlt⟩ := hs; refine ⟨c0, hc0, fun c hc => Or.inl ?_⟩
           have hne : c0 ≠ c := (memp (minp hc).1).1.symm
           have hu := hpair_sub2 x a y c0 c (mfp (minp hc0).1).1 (mfp (mme (mme (minp hc).1))).1 hne
           have := cul (U x c0 \ {a, y}) (U x c \ {a, y}); omega
         · push Not at hs; obtain ⟨c0, hc0⟩ := hxy_ne
           exact ⟨c0, hc0, fun c hc => Or.inl (hs c (minr ⟨mme (mme (minp hc).1), mme (mme (minp hc).2)⟩))⟩
       · by_cases h9y : 9 <= e.d2 y
         · by_cases hs : ∃ c0 ∈ Cx ∩ Cy, (U y c0 \ {a, x}).card <= 1
           · obtain ⟨c0, hc0, hlt⟩ := hs; refine ⟨c0, hc0, fun c hc => Or.inr ?_⟩
             have hne : c0 ≠ c := (memp (minp hc).1).1.symm
             have hu := hpair_sub2 y a x c0 c (mfp (minp hc0).2).1 (mfp (mme (mme (minp hc).2))).1 hne
             have := cul (U y c0 \ {a, x}) (U y c \ {a, x}); omega
           · push Not at hs; obtain ⟨c0, hc0⟩ := hxy_ne
             exact ⟨c0, hc0, fun c hc => Or.inr (hs c (minr ⟨mme (mme (minp hc).1), mme (mme (minp hc).2)⟩))⟩
         ·
           obtain ⟨c0, hc0⟩ := hxy_ne; refine ⟨c0, hc0, fun c hc => ?_⟩
           have h0x := (minp hc0).1; have h0y := (minp hc0).2
           have hne_0ay : cay ≠ c0 := fun h => haxy cay hcay_a (h ▸ h0x) hcay_y
           have hy_pos : 1 <= ((Cy.erase cay).erase c0).card := cp_r ⟨c, (minp hc).2⟩
           rw [ceom (memr ⟨hne_0ay.symm, h0y⟩), ceom hcay_y] at hy_pos
           have hy_nA : y ∉ A cL := fun h => by rw [if_pos h] at hfy_d; split_ifs at hfy_d <;> omega
           have h8y : e.d2 y = 8 := by split_ifs at hfy_d <;> omega
           by_cases hx2' : Cx.card = 2
           · obtain ⟨cax, hcax⟩ := hax_ne
             have hne_ax0 : cax ≠ c0 := fun h => haxy cax (minp hcax).1 (minp hcax).2 (h ▸ h0y)
             have hCx_eq : Cx = {cax, c0} := (eoscl (isub (minp hcax).2 (ssir h0x)) (by rw [cpair hne_ax0]; omega)).symm
             have hc_x : c ∈ Cx := mme (mme (minp hc).1)
             have hc_y : c ∈ Cy := mme (mme (minp hc).2)
             rw [hCx_eq] at hc_x
             rcases mimp hc_x with h1 | h1
             · exact absurd hc_y (h1 ▸ haxy cax (minp hcax).1 (minp hcax).2)
             · exact absurd (msmp h1) (memp (minp hc).1).1
           · have hx_nA : x ∉ A cL := fun h => by rw [if_pos h] at hfx_d; split_ifs at hfx_d <;> omega
             have h8x : e.d2 x = 8 := by split_ifs at hfx_d <;> omega
             by_cases hxSL : x ∈ e.S cL
             · right
               have hy_nSL : y ∉ e.S cL := fun h => branchB_no_edge_in_ScL e hcLw hxy hxSL h hLxy
               have hcy := mme (mme (minp hc).2)
               have hsup := hfy_s hy_nSL hy_nA c hcy
               have hcard : (U y c).card = e.avail y c := card_N2_sdiff_eq_avail e.L e.hlin y (e.S c) (hyS c hcy)
               have := csdi (U y c) ({a, x} : (Finset (Fin 13)))
               have := clc (inter_subset_right : U y c ∩ ({a, x} : (Finset (Fin 13))) ⊆ ({a, x} : (Finset (Fin 13)))); rw [cpair hax] at this; omega
             · left
               have hcx := mme (mme (minp hc).1)
               have hsup := hfx_s hxSL hx_nA c hcx
               have hcard : (U x c).card = e.avail x c := card_N2_sdiff_eq_avail e.L e.hlin x (e.S c) (hxS c hcx)
               have := csdi (U x c) ({a, y} : (Finset (Fin 13)))
               have := clc (inter_subset_right : U x c ∩ ({a, y} : (Finset (Fin 13))) ⊆ ({a, y} : (Finset (Fin 13)))); rw [cpair hay] at this; omega
     have hcxy_x := (minp hcxy_in).1; have hcxy_y := (minp hcxy_in).2
     have hne_ba_xy : c_ba ≠ cxy := fun h => hcba_ny (h ▸ hcxy_y)
     have hne_ay_xy : cay ≠ cxy := fun h => haxy cay hcay_a (h ▸ hcxy_x) hcay_y
     obtain ⟨fx, fy, ix, mx, iy, my, dxy⟩ :=
       hall_two_general ((Cx.erase c_ba).erase cxy) ((Cy.erase cay).erase cxy)
         (fun c => U x c \ {a, y}) (fun c => U y c \ {a, x})
         (fun c hc => hUx1 c (mme (mme hc)))
         (fun ca ha cb hb hne => by
           have := hpair_sub2 x a y ca cb (mfp (mme (mme ha))).1 (mfp (mme (mme hb))).1 hne
           rw [ceom (memr ⟨hne_ba_xy.symm, hcxy_x⟩)]; omega)
         (fun c hc => hUy1 c (mme (mme hc)))
         (fun ca ha cb hb hne => by
           have := hpair_sub2 y a x ca cb (mfp (mme (mme ha))).1 (mfp (mme (mme hb))).1 hne
           rw [ceom (memr ⟨hne_ay_xy.symm, hcxy_y⟩), ceom hcay_y]; omega)
         (fun c hc ⟨hEq, h1⟩ => by rcases hno_xy1 c hc with h | h; omega; rw [hEq] at h1; omega)
     obtain ⟨fa, ia, ma, dax, day⟩ :=
       hall_three_seq_last ((Cx.erase c_ba).erase cxy) ((Cy.erase cay).erase cxy) ((Ca.erase c_ba).erase cay)
         (fun c h1 h2 h0 => haxy c (mme (mme h0)) (mme (mme h1)) (mme (mme h2)))
         fx fy (fun c => U a c \ {x, y})
         (fun c hc => by
           have hcba_eq' : U a c_ba = {x, y} := by rcases hxy_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hcba_eq; rw [pair_comm]; exact hcba_eq
           have hb := hzero_big a x y hxy c_ba (mfp hcba_a).1 hcba_eq' c (mfp (mme (mme hc))).1 (memp (mme hc)).1
           rw [ceom (memr ⟨hne_ba_ay.symm, hcay_a⟩), ceom hcba_a]; omega)
     exact mk_E3_3 e hrest A hAsub hAcap hax hay hxy hPxy ha_av hx_av hy_av hLax hLay hLxy
       c_ba cay cxy (mfp hcba_a).1 (mfp hcay_a).1 (mfp hcxy_x).1 hne_ba_ay hne_ba_xy hne_ay_xy
       (haS c_ba hcba_a) hx_nScba (haS cay hcay_a) (hyS cay hcay_y) (hxS cxy hcxy_x) (hyS cxy hcxy_y)
       fa fx fy ia ma ix mx iy my (fun c h0 h1 => (dax c h1 h0).symm) (fun c h0 h2 => (day c h2 h0).symm) dxy
 by_cases hcb_b : c_ba ∈ Cb
 · exact hdo_ab b d hab had hbd hP' hLab hLad hLbd hb_av hd_av hb_ge2 hd_ge2 hab_ne' had_ne' hbd_ne'
     (habd c_ba hcba_a hcb_b) hb_nScba hUb1 hUd1 (Or.inl ⟨rfl, rfl⟩) (by rw [ceom hcb_b]; omega)
 · by_cases hcb_d : c_ba ∈ Cd
   · exact hdo_ab d b had hab hbd.symm
       (by rw [hP']; ext w; simp only [mem_insert, mem_singleton]; exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl | rfl <;> simp⟩)
       hLad hLab (by rw [pair_comm]; exact hLbd) hd_av hb_av hd_ge2 hb_ge2 had_ne' hab_ne' (by rw [inter_comm]; exact hbd_ne')
       hcb_b hd_nScba hUd1 hUb1 (Or.inr ⟨rfl, rfl⟩) (by rw [ceom hcb_d]; omega)
   ·
     by_cases hsb2 : Cb.card + 2 <= e.d2 b - 4
     · exact hdo_ab b d hab had hbd hP' hLab hLad hLbd hb_av hd_av hb_ge2 hd_ge2 hab_ne' had_ne' hbd_ne'
         hcb_d hb_nScba hUb1 hUd1 (Or.inl ⟨rfl, rfl⟩) (by rw [eenm hcb_b]; omega)
     · by_cases hsd2 : Cd.card + 2 <= e.d2 d - 4
       · exact hdo_ab d b had hab hbd.symm
           (by rw [hP']; ext w; simp only [mem_insert, mem_singleton]; exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl | rfl <;> simp⟩)
           hLad hLab (by rw [pair_comm]; exact hLbd) hd_av hb_av hd_ge2 hb_ge2 had_ne' hab_ne' (by rw [inter_comm]; exact hbd_ne')
           hcb_b hd_nScba hUd1 hUb1 (Or.inr ⟨rfl, rfl⟩) (by rw [eenm hcb_d]; omega)
       ·
         have hb_nT : b ∉ T := fun h => hsb2 (by split_ifs at hfb_d <;> omega)
         have hd_nT : d ∉ T := fun h => hsd2 (by split_ifs at hfd_d <;> omega)
         have hb_nA : b ∉ A cL := fun h => hsb2 (by split_ifs at hfb_d <;> omega)
         have hd_nA : d ∉ A cL := fun h => hsd2 (by split_ifs at hfd_d <;> omega)
         have ha_nsup : a ∈ e.S cL \/ a ∈ A cL := hnsup_of_zero hbd haS hfa_s hda7 ⟨c_ba, hcba_a, hcba_eq⟩
         obtain ⟨cab', hcab'_in⟩ := hab_ne'; obtain ⟨cad, hcad_in⟩ := had_ne'; obtain ⟨cbd, hcbd_in⟩ := hbd_ne'
         have hne1 : c_ba ≠ cab' := fun h => hcb_b (h ▸ (minp hcab'_in).2)
         have hne2 : c_ba ≠ cad := fun h => hcb_d (h ▸ (minp hcad_in).2)
         have hne3 : cab' ≠ cad := fun h => habd cab' (minp hcab'_in).1 (minp hcab'_in).2 (h ▸ (minp hcad_in).2)
         have hCa3 : 3 <= Ca.card := by
           have hsub : ({c_ba, cab', cad} : Finset (Fin 7)) ⊆ Ca := isub hcba_a (isub (minp hcab'_in).1 (ssir (minp hcad_in).1))
           have h3 : ({c_ba, cab', cad} : Finset (Fin 7)).card = 3 := by
             rw [cinm (by simp only [mem_insert, mem_singleton, hne1, hne2, or_self, not_false_eq_true]), cpair hne3]
           have := clc hsub; omega
         have ⟨hda9, hdb9, hdd9, haT⟩ : e.d2 a = 9 /\ e.d2 b = 9 /\ e.d2 d = 9 /\ a ∈ T := by
           rcases hT_spec with ⟨_, _, hall9⟩ | ⟨y2, hy2P, hsy2, hTeq, _, _⟩
           · have hsP : e.s ∈ ({a, b, d} : (Finset (Fin 13))) := hP' ▸ hTP hsT
             have hsa : e.s = a := by
               rcases mimp hsP with h | h; exact h
               rcases mimp h with h' | h'; exact absurd (h' ▸ hsT) hb_nT; exact absurd (msmp h' ▸ hsT) hd_nT
             exact ⟨hall9 hP3 a haP, hall9 hP3 b hbP, hall9 hP3 d hdP, hsa ▸ hsT⟩
           · have hsP : e.s ∈ ({a, b, d} : (Finset (Fin 13))) := hP' ▸ hTP hsT
             have hyP : y2 ∈ ({a, b, d} : (Finset (Fin 13))) := hP' ▸ hy2P
             have hyT : y2 ∈ T := hTeq ▸ mim (mss _)
             have hsa : e.s = a := by
               rcases mimp hsP with h | h; exact h
               rcases mimp h with h' | h'; exact absurd (h' ▸ hsT) hb_nT; exact absurd (msmp h' ▸ hsT) hd_nT
             have hya : y2 = a := by
               rcases mimp hyP with h | h; exact h
               rcases mimp h with h' | h'; exact absurd (h' ▸ hyT) hb_nT; exact absurd (msmp h' ▸ hyT) hd_nT
             exact absurd (hsa.trans hya.symm) hsy2
         have ha_nA : a ∉ A cL := fun h => by rw [if_pos h, if_pos haT, hda9] at hfa_d; omega
         have haSL : a ∈ e.S cL := ha_nsup.resolve_right ha_nA
         have hb_nSL : b ∉ e.S cL := fun h => branchB_no_edge_in_ScL e hcLw hab haSL h hLab
         have hd_nSL : d ∉ e.S cL := fun h => branchB_no_edge_in_ScL e hcLw had haSL h hLad
         have hcad_a := (minp hcad_in).1; have hcad_d := (minp hcad_in).2
         have hcbd_b := (minp hcbd_in).1; have hcbd_d := (minp hcbd_in).2
         have hne_ba_bd : c_ba ≠ cbd := fun h => hcb_d (h ▸ hcbd_d)
         have hne_ad_bd : cad ≠ cbd := fun h => habd cad hcad_a (h ▸ hcbd_b) hcad_d
         obtain ⟨fb, fd, fa, ib, mb, id_, md, ia, ma, d12, d10, d20⟩ :=
           hall_three_seq3 ((Cb.erase c_ba).erase cbd) ((Cd.erase cad).erase cbd) ((Ca.erase c_ba).erase cad)
             (fun c h1 h2 h0 => habd c (mme (mme h0)) (mme (mme h1)) (mme (mme h2)))
             (fun c => U b c \ {a, d}) (fun c => U d c \ {a, b}) (fun c => U a c \ {b, d})
             (fun c hc => hUb1 c (mme (mme hc)))
             (fun ca ha cb hb hne => by
               have := hpair_sub2 b a d ca cb (mfp (mme (mme ha))).1 (mfp (mme (mme hb))).1 hne
               rw [eenm hcb_b, ceom hcbd_b]; split_ifs at hfb_d <;> omega)
             (fun c hc => by
               have hcd := mme (mme hc)
               have hsup := hfd_s hd_nSL hd_nA c hcd
               have hcard : (U d c).card = e.avail d c := card_N2_sdiff_eq_avail e.L e.hlin d (e.S c) (hdS c hcd)
               have := csdi (U d c) ({a, b} : (Finset (Fin 13)))
               have := clc (inter_subset_right : U d c ∩ ({a, b} : (Finset (Fin 13))) ⊆ ({a, b} : (Finset (Fin 13)))); rw [cpair hab] at this
               rw [ceom (memr ⟨hne_ad_bd.symm, hcbd_d⟩), ceom hcad_d]; split_ifs at hfd_d <;> omega)
             (fun c hc => by
               have hb := hzero_big a b d hbd c_ba (mfp hcba_a).1 hcba_eq c (mfp (mme (mme hc))).1 (memp (mme hc)).1
               rw [ceom (memr ⟨hne2.symm, hcad_a⟩), ceom hcba_a]; omega)
         exact mk_E3_3 e hrest A hAsub hAcap hab had hbd hP' ha_av hb_av hd_av hLab hLad hLbd
           c_ba cad cbd (mfp hcba_a).1 (mfp hcad_a).1 (mfp hcbd_b).1 hne2 hne_ba_bd hne_ad_bd
           (haS c_ba hcba_a) hb_nScba (haS cad hcad_a) (hdS cad hcad_d) (hbS cbd hcbd_b) (hdS cbd hcbd_d)
           fa fb fd ia ma ib mb id_ md (fun c h0 h1 => (d10 c h1 h0).symm) (fun c h0 h2 => (d20 c h2 h0).symm) d12
set_option maxHeartbeats 800000 in
private lemma deg2_main_E3_case4_2z
   (e : P3Env)
   {cL : Fin 7} (hcLw : e.w cL <= 4)
   (hrest : ∀ c : Fin 7, c ≠ cL -> e.m c = 2 /\ 6 <= e.w c /\ e.w c <= 8 /\ cap1 e c = 2)
   (T : (Finset (Fin 13))) (hTP : T ⊆ e.P) (hsT : e.s ∈ T)
   (hT_spec :
     (T = {e.s} /\ (∀ v ∈ e.P, v ≠ e.s -> 8 <= e.d2 v) /\ (e.P.card = 3 -> ∀ v ∈ e.P, e.d2 v = 9)) \/
     (∃ y2 ∈ e.P, e.s ≠ y2 /\ T = {e.s, y2} /\
       (e.d2 e.s = 7 \/ e.d2 y2 = 7 \/ (univ.filter fun u : Fin 13 => u ∉ e.P /\ e.d4 u = 0).card <= 1) /\
       True))
   (A : Fin 7 -> (Finset (Fin 13)))
   (hAsub : ∀ c, A c ⊆ e.P) (hAcap : ∀ c, (A c).card <= cap1 e c)
   (hAdeg : ∀ v ∈ e.P, (univ.filter fun c => v ∈ A c).card = if v ∈ T then e.d2 v - 6 else e.d2 v - 5)
   (hAphi : ∀ v ∈ e.P, ∀ j1 j2 : Fin 7, j1 ≠ j2 -> v ∈ A j1 -> 1 <= e.avail v j2 ->
     v ∉ A j2 -> (A j2).card + 1 <= cap1 e j2 -> (A j1).card + 100 * e.avail v j2 <= (A j2).card + 1 + 100 * e.avail v j1)
   (a b d : Fin 13) (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) (hP' : e.P = {a, b, d})
   (hLab : ({a, b} : (Finset (Fin 13))) ∈ e.L) (hLad : ({a, d} : (Finset (Fin 13))) ∈ e.L) (hLbd : ({b, d} : (Finset (Fin 13))) ∈ e.L)
   (ha_av : ∀ c ∈ (univ.erase cL).filter fun c => a ∈ A c, 2 <= e.avail a c)
   (hb_av : ∀ c ∈ (univ.erase cL).filter fun c => b ∈ A c, 2 <= e.avail b c)
   (hd_av : ∀ c ∈ (univ.erase cL).filter fun c => d ∈ A c, 2 <= e.avail d c)
   (ha_ge2 : 2 <= ((univ.erase cL).filter fun c => a ∈ A c).card)
   (hb_ge2 : 2 <= ((univ.erase cL).filter fun c => b ∈ A c).card)
   (hd_ge2 : 2 <= ((univ.erase cL).filter fun c => d ∈ A c).card)
   (hab_ne' : (((univ.erase cL).filter fun c => a ∈ A c) ∩ ((univ.erase cL).filter fun c => b ∈ A c)).Nonempty)
   (had_ne' : (((univ.erase cL).filter fun c => a ∈ A c) ∩ ((univ.erase cL).filter fun c => d ∈ A c)).Nonempty)
   (hbd_ne' : (((univ.erase cL).filter fun c => b ∈ A c) ∩ ((univ.erase cL).filter fun c => d ∈ A c)).Nonempty)
   (c_ba : Fin 7) (hcba_a : c_ba ∈ (univ.erase cL).filter fun c => a ∈ A c)
   (hcba_eq : ((e.L.filter fun z => z.card = 2 /\ a ∈ z).biUnion fun z => z.erase a) \ e.S c_ba = {b, d})
   (c_bb : Fin 7) (hcbb_b : c_bb ∈ (univ.erase cL).filter fun c => b ∈ A c)
   (hcbb_eq : ((e.L.filter fun z => z.card = 2 /\ b ∈ z).biUnion fun z => z.erase b) \ e.S c_bb = {a, d})
   (hUd1 : ∀ c ∈ (univ.erase cL).filter fun c => d ∈ A c, 1 <= ((((e.L.filter fun z => z.card = 2 /\ d ∈ z).biUnion fun z => z.erase d) \ e.S c) \ {a, b}).card) :
     ∃ N_base : Fin 7 -> Finset (Finset (Fin 13)),
       (∀ c, N_base c ⊆ e.L.filter fun z => z.card = 2) /\
       (∀ c, ∀ e₁ ∈ N_base c, ∀ e₂ ∈ N_base c, e₁ ≠ e₂ -> Disjoint e₁ e₂) /\
       (∀ c, ∀ z ∈ N_base c, Disjoint z (e.S c)) /\
       (∀ c₁ c₂, c₁ ≠ c₂ -> Disjoint (N_base c₁) (N_base c₂)) /\
       (∀ c, c ∉ (univ.erase cL) -> N_base c = ∅) /\
       (∀ c ∈ (univ.erase cL), ∀ x ∈ A c, ∃ z ∈ N_base c, x ∈ z) := by
 let R := (univ : Finset (Fin 7)).erase cL
 let N2 : Fin 13 -> (Finset (Fin 13)) := fun v => (e.L.filter fun z => z.card = 2 /\ v ∈ z).biUnion fun z => z.erase v
 let U : Fin 13 -> Fin 7 -> (Finset (Fin 13)) := fun v c => N2 v \ e.S c
 have hP3 : e.P.card = 3 := by
   rw [hP', cinm (by simp only [mem_insert, mem_singleton, hab, had, or_self, not_false_eq_true]), cpair hbd]
 have hRm2 : ∀ c ∈ R, e.m c = 2 := fun c hc => (hrest c (memp hc).1).1
 have hAcap2 : ∀ c ∈ R, (A c).card <= 2 := fun c hc => by have := hAcap c; rw [(hrest c (memp hc).1).2.2.2] at this; exact this
 have hU_pair : ∀ v ca cb, ca ∈ R -> cb ∈ R -> ca ≠ cb -> e.d2 v - 4 <= (U v ca ∪ U v cb).card := fun v ca cb h1 h2 hne => by
   have h := p3_union_pair e v ca cb hne; rw [hRm2 ca h1, hRm2 cb h2] at h; exact h
 have hpair_sub2 : ∀ (v z1 z2 : Fin 13) (ca cb : Fin 7), ca ∈ R -> cb ∈ R -> ca ≠ cb ->
     e.d2 v - 6 <= ((U v ca \ {z1, z2}) ∪ (U v cb \ {z1, z2})).card := fun v z1 z2 ca cb h1 h2 hne => by
   have hu := hU_pair v ca cb h1 h2 hne
   have hsub : U v ca ∪ U v cb ⊆ ((U v ca \ {z1, z2}) ∪ (U v cb \ {z1, z2})) ∪ ({z1, z2} : (Finset (Fin 13))) := fun x hx => by
     by_cases hxz : x ∈ ({z1, z2} : (Finset (Fin 13))); exact mur_ _ hxz
     rcases mump hx with h | h
     · exact mul_ _ (mul_ _ (msdr ⟨h, hxz⟩))
     · exact mul_ _ (mur_ _ (msdr ⟨h, hxz⟩))
   have := clc hsub; have := cul ((U v ca \ {z1, z2}) ∪ (U v cb \ {z1, z2})) ({z1, z2} : (Finset (Fin 13)))
   have := cil z1 ({z2} : (Finset (Fin 13))); rw [csing] at this; omega
 have hzero_big : ∀ (v z1 z2 : Fin 13) (hz : z1 ≠ z2) (c_b : Fin 7) (hcbR : c_b ∈ R), U v c_b = {z1, z2} ->
     ∀ c ∈ R, c ≠ c_b -> e.d2 v - 6 <= (U v c \ {z1, z2}).card := fun v z1 z2 hz c_b hcbR heq c hcR hne => by
   have hu := hU_pair v c_b c hcbR hcR hne.symm
   have hsub : U v c_b ∪ U v c ⊆ (U v c \ {z1, z2}) ∪ ({z1, z2} : (Finset (Fin 13))) := fun x hx => by
     by_cases hx2 : x ∈ ({z1, z2} : (Finset (Fin 13))); exact mur_ _ hx2
     rcases mump hx with h | h; rw [heq] at h; exact absurd h hx2; exact mul_ _ (msdr ⟨h, hx2⟩)
   have := clc hsub; have := cul (U v c \ {z1, z2}) ({z1, z2} : (Finset (Fin 13))); rw [cpair hz] at this; omega
 have hnsup_of_zero : ∀ {v z1 z2 : Fin 13} {Cv : Finset (Fin 7)}, z1 ≠ z2 ->
     (∀ c ∈ Cv, v ∉ e.S c) -> (v ∉ e.S cL -> v ∉ A cL -> ∀ c ∈ Cv, e.d2 v - 4 <= e.avail v c) -> 7 <= e.d2 v ->
     (∃ c ∈ Cv, U v c = {z1, z2}) -> v ∈ e.S cL \/ v ∈ A cL := fun {v z1 z2 Cv} hz hvS hvsup hd7 ⟨c, hc, heq⟩ => by
   by_contra h; push Not at h
   have h1 := hvsup h.1 h.2 c hc
   have h2 : (U v c).card = e.avail v c := card_N2_sdiff_eq_avail e.L e.hlin v (e.S c) (hvS c hc)
   rw [heq, cpair hz] at h2; omega
 have haP : a ∈ e.P := hP' ▸ mis _ _
 have hbP : b ∈ e.P := hP' ▸ mim (mis _ _)
 have hdP : d ∈ e.P := hP' ▸ mim (mim (mss _))
 have ⟨hfa_d, hfa_s⟩ := branchB_vertex_facts e hcLw T A hAsub hAdeg hAphi haP
 have ⟨hfb_d, hfb_s⟩ := branchB_vertex_facts e hcLw T A hAsub hAdeg hAphi hbP
 have ⟨hfd_d, _⟩ := branchB_vertex_facts e hcLw T A hAsub hAdeg hAphi hdP
 change (R.filter fun c => a ∈ A c).card + (if a ∈ A cL then 1 else 0) = (if a ∈ T then e.d2 a - 6 else e.d2 a - 5) at hfa_d
 change (R.filter fun c => b ∈ A c).card + (if b ∈ A cL then 1 else 0) = (if b ∈ T then e.d2 b - 6 else e.d2 b - 5) at hfb_d
 change (R.filter fun c => d ∈ A c).card + (if d ∈ A cL then 1 else 0) = (if d ∈ T then e.d2 d - 6 else e.d2 d - 5) at hfd_d
 have hda7 : 7 <= e.d2 a := (mfp haP).2; have hdb7 : 7 <= e.d2 b := (mfp hbP).2; have hdd7 : 7 <= e.d2 d := (mfp hdP).2
 have haS : ∀ c ∈ R.filter fun c => a ∈ A c, a ∉ e.S c := fun c hc => not_mem_S_of_avail_pos e.L (e.S c) a (show 1 <= e.avail a c by have := ha_av c hc; omega)
 have hbS : ∀ c ∈ R.filter fun c => b ∈ A c, b ∉ e.S c := fun c hc => not_mem_S_of_avail_pos e.L (e.S c) b (show 1 <= e.avail b c by have := hb_av c hc; omega)
 have ha_nsup : a ∈ e.S cL \/ a ∈ A cL := hnsup_of_zero hbd haS hfa_s hda7 ⟨c_ba, hcba_a, hcba_eq⟩
 have hb_nsup : b ∈ e.S cL \/ b ∈ A cL := hnsup_of_zero had hbS hfb_s hdb7 ⟨c_bb, hcbb_b, hcbb_eq⟩
 have hab_s2 : (R.filter fun c => b ∈ A c).card + 2 <= e.d2 b - 4 \/ (R.filter fun c => a ∈ A c).card + 2 <= e.d2 a - 4 := by
   rcases ha_nsup with haSL | haA
   · left; have hbA := hb_nsup.resolve_left fun h => branchB_no_edge_in_ScL e hcLw hab haSL h hLab
     rw [if_pos hbA] at hfb_d; split_ifs at hfb_d <;> omega
   · right; rw [if_pos haA] at hfa_d; split_ifs at hfa_d <;> omega
 have hord : ∀ (x y : Fin 13) (hxy : x ≠ y) (hxd : x ≠ d) (hyd : y ≠ d)
     (hPxy : e.P = {x, y, d}) (hLxy : ({x, y} : (Finset (Fin 13))) ∈ e.L) (hLxd : ({x, d} : (Finset (Fin 13))) ∈ e.L) (hLyd : ({y, d} : (Finset (Fin 13))) ∈ e.L)
     (hx_av : ∀ c ∈ R.filter fun c => x ∈ A c, 2 <= e.avail x c)
     (hy_av : ∀ c ∈ R.filter fun c => y ∈ A c, 2 <= e.avail y c)
     (hx_ge2 : 2 <= (R.filter fun c => x ∈ A c).card) (hy_ge2 : 2 <= (R.filter fun c => y ∈ A c).card)
     (hxy_ne : ((R.filter fun c => x ∈ A c) ∩ (R.filter fun c => y ∈ A c)).Nonempty)
     (hxd_ne : ((R.filter fun c => x ∈ A c) ∩ (R.filter fun c => d ∈ A c)).Nonempty)
     (hyd_ne : ((R.filter fun c => y ∈ A c) ∩ (R.filter fun c => d ∈ A c)).Nonempty)
     (c_bx : Fin 7) (hcbx_x : c_bx ∈ R.filter fun c => x ∈ A c) (hcbx_eq : U x c_bx = {y, d})
     (c_by : Fin 7) (hcby_y : c_by ∈ R.filter fun c => y ∈ A c) (hcby_eq : U y c_by = {x, d})
     (hsy2 : (R.filter fun c => y ∈ A c).card + 2 <= e.d2 y - 4)
     (hUd1' : ∀ c ∈ R.filter fun c => d ∈ A c, 1 <= (U d c \ {x, y}).card),
     ∃ N_base : Fin 7 -> Finset (Finset (Fin 13)),
       (∀ c, N_base c ⊆ e.L.filter fun z => z.card = 2) /\
       (∀ c, ∀ e₁ ∈ N_base c, ∀ e₂ ∈ N_base c, e₁ ≠ e₂ -> Disjoint e₁ e₂) /\
       (∀ c, ∀ z ∈ N_base c, Disjoint z (e.S c)) /\
       (∀ c₁ c₂, c₁ ≠ c₂ -> Disjoint (N_base c₁) (N_base c₂)) /\
       (∀ c, c ∉ R -> N_base c = ∅) /\
       (∀ c ∈ R, ∀ u ∈ A c, ∃ z ∈ N_base c, u ∈ z) :=
   fun x y hxy hxd hyd hPxy hLxy hLxd hLyd hx_av hy_av hx_ge2 hy_ge2 hxy_ne hxd_ne hyd_ne c_bx hcbx_x hcbx_eq c_by hcby_y hcby_eq hsy2 hUd1' => by
     let Cx := R.filter fun c => x ∈ A c
     let Cy := R.filter fun c => y ∈ A c
     let Cd := R.filter fun c => d ∈ A c
     have hxP : x ∈ e.P := hPxy ▸ mis _ _
     have hyP : y ∈ e.P := hPxy ▸ mim (mis _ _)
     have ⟨hfx_d, _⟩ := branchB_vertex_facts e hcLw T A hAsub hAdeg hAphi hxP
     change Cx.card + (if x ∈ A cL then 1 else 0) = (if x ∈ T then e.d2 x - 6 else e.d2 x - 5) at hfx_d
     have hfd_d' : Cd.card + (if d ∈ A cL then 1 else 0) = (if d ∈ T then e.d2 d - 6 else e.d2 d - 5) := hfd_d
     change 2 <= Cx.card at hx_ge2; change 2 <= Cy.card at hy_ge2; change 2 <= Cd.card at hd_ge2
     change c_bx ∈ Cx at hcbx_x; change c_by ∈ Cy at hcby_y; change Cy.card + 2 <= e.d2 y - 4 at hsy2
     change (Cx ∩ Cy).Nonempty at hxy_ne; change (Cx ∩ Cd).Nonempty at hxd_ne; change (Cy ∩ Cd).Nonempty at hyd_ne
     have hdx7 : 7 <= e.d2 x := (mfp hxP).2; have hdy7 : 7 <= e.d2 y := (mfp hyP).2
     have hsx1 : Cx.card + 1 <= e.d2 x - 4 := by split_ifs at hfx_d <;> omega
     have hsd1 : Cd.card + 1 <= e.d2 d - 4 := by split_ifs at hfd_d' <;> omega
     have hxS : ∀ c ∈ Cx, x ∉ e.S c := fun c hc => not_mem_S_of_avail_pos e.L (e.S c) x (show 1 <= e.avail x c by have := hx_av c hc; omega)
     have hyS : ∀ c ∈ Cy, y ∉ e.S c := fun c hc => not_mem_S_of_avail_pos e.L (e.S c) y (show 1 <= e.avail y c by have := hy_av c hc; omega)
     have hdS : ∀ c ∈ Cd, d ∉ e.S c := fun c hc => not_mem_S_of_avail_pos e.L (e.S c) d (show 1 <= e.avail d c by have := hd_av c hc; omega)
     have hxyd : ∀ c, c ∈ Cx -> c ∈ Cy -> c ∉ Cd := fun c h0 h1 h2 => by
       have hsub : ({x, y, d} : (Finset (Fin 13))) ⊆ A c := isub (mfp h0).2 (isub (mfp h1).2 (ssir (mfp h2).2))
       have hc3 : ({x, y, d} : (Finset (Fin 13))).card = 3 := by
         rw [cinm (by simp only [mem_insert, mem_singleton, hxy, hxd, or_self, not_false_eq_true]), cpair hyd]
       have := clc hsub; have := hAcap2 c (mfp h0).1; omega
     have hy_nSbx : y ∉ e.S c_bx := (msdp (hcbx_eq ▸ mis y {d})).2
     have hd_nSbx : d ∉ e.S c_bx := (msdp (hcbx_eq ▸ mim (mss d))).2
     have hx_nSby : x ∉ e.S c_by := (msdp (hcby_eq ▸ mis x {d})).2
     have hd_nSby : d ∉ e.S c_by := (msdp (hcby_eq ▸ mim (mss d))).2
     obtain ⟨cxy, cxd, cyd, h1R, h2R, h3R, hne12, hne13, hne23, hx1, hy1, hx2, hd2, hy3, hd3, hcov_x, hcov_y, hcov_d⟩ :
         ∃ cxy cxd cyd : Fin 7, cxy ∈ R /\ cxd ∈ R /\ cyd ∈ R /\ cxy ≠ cxd /\ cxy ≠ cyd /\ cxd ≠ cyd /\
           x ∉ e.S cxy /\ y ∉ e.S cxy /\ x ∉ e.S cxd /\ d ∉ e.S cxd /\ y ∉ e.S cyd /\ d ∉ e.S cyd /\
           (c_bx = cxy /\ cxd ∈ Cx \/ c_bx = cxd /\ cxy ∈ Cx) /\
           (c_by = cxy \/ c_by = cyd) /\
           (cxd ∈ Cd \/ cyd ∈ Cd) := by
       by_cases heq_b : c_bx = c_by
       · obtain ⟨c2, hc2⟩ := hxd_ne; obtain ⟨c3, hc3⟩ := hyd_ne
         have hc2x := (minp hc2).1; have hc2d := (minp hc2).2
         have hc3y := (minp hc3).1; have hc3d := (minp hc3).2
         have hbx_y : c_bx ∈ Cy := heq_b ▸ hcby_y
         exact ⟨c_bx, c2, c3, (mfp hcbx_x).1, (mfp hc2x).1, (mfp hc3y).1,
           fun h => hxyd c_bx hcbx_x hbx_y (h ▸ hc2d),
           fun h => hxyd c_bx hcbx_x hbx_y (h ▸ hc3d),
           fun h => hxyd c2 hc2x (h ▸ hc3y) hc2d,
           hxS c_bx hcbx_x, hyS c_bx hbx_y, hxS c2 hc2x, hdS c2 hc2d, hyS c3 hc3y, hdS c3 hc3d,
           Or.inl ⟨rfl, hc2x⟩, Or.inl heq_b.symm, Or.inl hc2d⟩
       · by_cases hbx_d : c_bx ∈ Cd
         · by_cases hby_x : c_by ∈ Cx
           · obtain ⟨c3, hc3⟩ := hyd_ne
             have hc3y := (minp hc3).1; have hc3d := (minp hc3).2
             exact ⟨c_by, c_bx, c3, (mfp hcby_y).1, (mfp hcbx_x).1, (mfp hc3y).1,
               fun h => heq_b h.symm,
               fun h => hxyd c_by hby_x hcby_y (h ▸ hc3d),
               fun h => hxyd c_bx hcbx_x (h ▸ hc3y) hbx_d,
               hxS c_by hby_x, hyS c_by hcby_y, hxS c_bx hcbx_x, hdS c_bx hbx_d, hyS c3 hc3y, hdS c3 hc3d,
               Or.inr ⟨rfl, hby_x⟩, Or.inl rfl, Or.inl hbx_d⟩
           · obtain ⟨c1, hc1⟩ := hxy_ne
             have hc1x := (minp hc1).1; have hc1y := (minp hc1).2
             exact ⟨c1, c_bx, c_by, (mfp hc1x).1, (mfp hcbx_x).1, (mfp hcby_y).1,
               fun h => hxyd c1 hc1x hc1y (h ▸ hbx_d),
               fun h => hby_x (h ▸ hc1x),
               heq_b,
               hxS c1 hc1x, hyS c1 hc1y, hxS c_bx hcbx_x, hdS c_bx hbx_d, hyS c_by hcby_y, hd_nSby,
               Or.inr ⟨rfl, hc1x⟩, Or.inr rfl, Or.inl hbx_d⟩
         · obtain ⟨c2, hc2⟩ := hxd_ne
           have hc2x := (minp hc2).1; have hc2d := (minp hc2).2
           exact ⟨c_bx, c2, c_by, (mfp hcbx_x).1, (mfp hc2x).1, (mfp hcby_y).1,
             fun h => hbx_d (h ▸ hc2d),
             heq_b,
             fun h => hxyd c2 hc2x (h ▸ hcby_y) hc2d,
             hxS c_bx hcbx_x, hy_nSbx, hxS c2 hc2x, hdS c2 hc2d, hyS c_by hcby_y, hd_nSby,
             Or.inl ⟨rfl, hc2x⟩, Or.inr rfl, Or.inl hc2d⟩
     obtain ⟨fd, fy, fx, id_, md, iy, my, ix, mx, d21, d20, d10⟩ :=
       hall_three_seq3 ((Cd.erase cxd).erase cyd) ((Cy.erase cxy).erase cyd) ((Cx.erase cxy).erase cxd)
         (fun c h2 h1 h0 => hxyd c (mme (mme h0)) (mme (mme h1)) (mme (mme h2)))
         (fun c => U d c \ {x, y}) (fun c => U y c \ {x, d}) (fun c => U x c \ {y, d})
         (fun c hc => hUd1' c (mme (mme hc)))
         (fun ca ha cb hb hne => by
           have := hpair_sub2 d x y ca cb (mfp (mme (mme ha))).1 (mfp (mme (mme hb))).1 hne
           have hle : ((Cd.erase cxd).erase cyd).card <= Cd.card - 1 := by
             rcases hcov_d with h2d | h3d
             · exact (clc (esub _ _)).trans (by rw [ceom h2d])
             · by_cases h2d : cxd ∈ Cd
               · rw [ceom (memr ⟨hne23.symm, h3d⟩), ceom h2d]; omega
               · rw [eenm h2d, ceom h3d]
           omega)
         (fun c hc => by
           have hneq : c ≠ c_by := by
             rcases hcov_y with rfl | rfl; exact (memp (mme hc)).1; exact (memp hc).1
           have hb := hzero_big y x d hxd c_by (mfp hcby_y).1 hcby_eq c (mfp (mme (mme hc))).1 hneq
           have hle : ((Cy.erase cxy).erase cyd).card <= Cy.card - 1 := by
             rcases hcov_y with rfl | rfl
             · exact (clc (esub _ _)).trans (by rw [ceom hcby_y])
             · by_cases h1y : cxy ∈ Cy
               · rw [ceom (memr ⟨hne13.symm, hcby_y⟩), ceom h1y]; omega
               · rw [eenm h1y, ceom hcby_y]
           omega)
         (fun c hc => by
           have hneq : c ≠ c_bx := by
             rcases hcov_x with ⟨rfl, _⟩ | ⟨rfl, _⟩; exact (memp (mme hc)).1; exact (memp hc).1
           have hb := hzero_big x y d hyd c_bx (mfp hcbx_x).1 hcbx_eq c (mfp (mme (mme hc))).1 hneq
           have hcard : ((Cx.erase cxy).erase cxd).card = Cx.card - 2 := by
             rcases hcov_x with ⟨rfl, h2x⟩ | ⟨rfl, h1x⟩
             · rw [ceom (memr ⟨hne12.symm, h2x⟩), ceom hcbx_x]; omega
             · rw [ceom (memr ⟨hne12.symm, hcbx_x⟩), ceom h1x]; omega
           omega)
     exact mk_E3_3 e hrest A hAsub hAcap hxy hxd hyd hPxy hx_av hy_av hd_av hLxy hLxd hLyd
       cxy cxd cyd h1R h2R h3R hne12 hne13 hne23 hx1 hy1 hx2 hd2 hy3 hd3
       fx fy fd ix mx iy my id_ md (fun c h0 h1 => (d10 c h1 h0).symm) (fun c h0 h2 => (d20 c h2 h0).symm) (fun c h1 h2 => (d21 c h2 h1).symm)
 rcases hab_s2 with hsb2 | hsa2
 · exact hord a b hab had hbd hP' hLab hLad hLbd ha_av hb_av ha_ge2 hb_ge2 hab_ne' had_ne' hbd_ne'
     c_ba hcba_a hcba_eq c_bb hcbb_b hcbb_eq hsb2 hUd1
 · exact hord b a hab.symm hbd had
     (by rw [hP']; ext w; simp only [mem_insert, mem_singleton]; exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl | rfl <;> simp⟩)
     (by rw [pair_comm]; exact hLab) hLbd hLad hb_av ha_av hb_ge2 ha_ge2 (by rw [inter_comm]; exact hab_ne') hbd_ne' had_ne'
     c_bb hcbb_b hcbb_eq c_ba hcba_a hcba_eq hsa2 (fun c hc => by rw [pair_comm]; exact hUd1 c hc)
set_option maxHeartbeats 1200000 in
private lemma deg2_main_E3_case4 (e : P3Env)
   {cL : Fin 7} (hcLw : e.w cL <= 4)
   (hrest : ∀ c : Fin 7, c ≠ cL -> e.m c = 2 /\ 6 <= e.w c /\ e.w c <= 8 /\ cap1 e c = 2)
   (T : (Finset (Fin 13))) (hTP : T ⊆ e.P) (hsT : e.s ∈ T)
   (hT_spec :
     (T = {e.s} /\ (∀ v ∈ e.P, v ≠ e.s -> 8 <= e.d2 v) /\ (e.P.card = 3 -> ∀ v ∈ e.P, e.d2 v = 9)) \/
     (∃ y2 ∈ e.P, e.s ≠ y2 /\ T = {e.s, y2} /\
       (e.d2 e.s = 7 \/ e.d2 y2 = 7 \/ (univ.filter fun u : Fin 13 => u ∉ e.P /\ e.d4 u = 0).card <= 1) /\
       True))
   (A : Fin 7 -> (Finset (Fin 13))) (hAsub : ∀ c, A c ⊆ e.P) (hAcap : ∀ c, (A c).card <= cap1 e c)
   (hAdeg : ∀ v ∈ e.P, (univ.filter fun c : Fin 7 => v ∈ A c).card = (if v ∈ T then e.d2 v - 6 else e.d2 v - 5))
   (hAphi : ∀ v ∈ e.P, ∀ j1 j2 : Fin 7, j1 ≠ j2 ->
     v ∈ A j1 -> 1 <= e.avail v j2 -> v ∉ A j2 -> (A j2).card + 1 <= cap1 e j2 ->
     (A j1).card + 100 * e.avail v j2 <= ((A j2).card + 1) + 100 * e.avail v j1)
   {v0 v1 v2 : Fin 13} (h01 : v0 ≠ v1) (h02 : v0 ≠ v2) (h12 : v1 ≠ v2)
   (hPeq : e.P = {v0, v1, v2})
   (h0_ge2 : 2 <= ((univ.erase cL).filter fun c => v0 ∈ A c).card)
   (h1_ge2 : 2 <= ((univ.erase cL).filter fun c => v1 ∈ A c).card)
   (h2_ge2 : 2 <= ((univ.erase cL).filter fun c => v2 ∈ A c).card)
   (h0_av2 : ∀ c ∈ (univ.erase cL).filter fun c => v0 ∈ A c, 2 <= e.avail v0 c)
   (h1_av2 : ∀ c ∈ (univ.erase cL).filter fun c => v1 ∈ A c, 2 <= e.avail v1 c)
   (h2_av2 : ∀ c ∈ (univ.erase cL).filter fun c => v2 ∈ A c, 2 <= e.avail v2 c)
   (hL01 : ({v0, v1} : (Finset (Fin 13))) ∈ e.L) (hL02 : ({v0, v2} : (Finset (Fin 13))) ∈ e.L) (hL12 : ({v1, v2} : (Finset (Fin 13))) ∈ e.L)
   (h01_ne : (((univ.erase cL).filter fun c => v0 ∈ A c) ∩ ((univ.erase cL).filter fun c => v1 ∈ A c)).Nonempty)
   (h02_ne : (((univ.erase cL).filter fun c => v0 ∈ A c) ∩ ((univ.erase cL).filter fun c => v2 ∈ A c)).Nonempty)
   (h12_ne : (((univ.erase cL).filter fun c => v1 ∈ A c) ∩ ((univ.erase cL).filter fun c => v2 ∈ A c)).Nonempty) :
   ∃ N_base : Fin 7 -> Finset (Finset (Fin 13)),
     (∀ c, N_base c ⊆ e.L.filter fun z => z.card = 2) /\
     (∀ c, ∀ e₁ ∈ N_base c, ∀ e₂ ∈ N_base c, e₁ ≠ e₂ -> Disjoint e₁ e₂) /\
     (∀ c, ∀ z ∈ N_base c, Disjoint z (e.S c)) /\
     (∀ c₁ c₂, c₁ ≠ c₂ -> Disjoint (N_base c₁) (N_base c₂)) /\
     (∀ c, c ∉ (univ.erase cL) -> N_base c = ∅) /\
     (∀ c ∈ (univ.erase cL), ∀ x ∈ A c, ∃ z ∈ N_base c, x ∈ z) := by
 let R := (univ : Finset (Fin 7)).erase cL
 let C0 := R.filter fun c => v0 ∈ A c
 let C1 := R.filter fun c => v1 ∈ A c
 let C2 := R.filter fun c => v2 ∈ A c
 let N2 : Fin 13 -> (Finset (Fin 13)) := fun v => (e.L.filter fun z => z.card = 2 /\ v ∈ z).biUnion fun z => z.erase v
 let U : Fin 13 -> Fin 7 -> (Finset (Fin 13)) := fun v c => N2 v \ e.S c
 change 2 <= C0.card at h0_ge2; change 2 <= C1.card at h1_ge2; change 2 <= C2.card at h2_ge2
 change (C0 ∩ C1).Nonempty at h01_ne; change (C0 ∩ C2).Nonempty at h02_ne; change (C1 ∩ C2).Nonempty at h12_ne
 have h0P : v0 ∈ e.P := hPeq ▸ mis _ _
 have h1P : v1 ∈ e.P := hPeq ▸ mim (mis _ _)
 have h2P : v2 ∈ e.P := hPeq ▸ mim (mim (mss _))
 have hP3 : e.P.card = 3 := by
   rw [hPeq, cinm (by simp only [mem_insert, mem_singleton, h01, h02, or_self, not_false_eq_true]), cpair h12]
 have hd07 : 7 <= e.d2 v0 := (mfp h0P).2; have hd17 : 7 <= e.d2 v1 := (mfp h1P).2; have hd27 : 7 <= e.d2 v2 := (mfp h2P).2
 have ⟨hf0_deg, hf0_sup⟩ := branchB_vertex_facts e hcLw T A hAsub hAdeg hAphi h0P
 have ⟨hf1_deg, hf1_sup⟩ := branchB_vertex_facts e hcLw T A hAsub hAdeg hAphi h1P
 have ⟨hf2_deg, hf2_sup⟩ := branchB_vertex_facts e hcLw T A hAsub hAdeg hAphi h2P
 change C0.card + (if v0 ∈ A cL then 1 else 0) = (if v0 ∈ T then e.d2 v0 - 6 else e.d2 v0 - 5) at hf0_deg
 change C1.card + (if v1 ∈ A cL then 1 else 0) = (if v1 ∈ T then e.d2 v1 - 6 else e.d2 v1 - 5) at hf1_deg
 change C2.card + (if v2 ∈ A cL then 1 else 0) = (if v2 ∈ T then e.d2 v2 - 6 else e.d2 v2 - 5) at hf2_deg
 have hs01 : C0.card + 1 <= e.d2 v0 - 4 := by split_ifs at hf0_deg <;> omega
 have hs11 : C1.card + 1 <= e.d2 v1 - 4 := by split_ifs at hf1_deg <;> omega
 have hs21 : C2.card + 1 <= e.d2 v2 - 4 := by split_ifs at hf2_deg <;> omega
 have hRm2 : ∀ c ∈ R, e.m c = 2 := fun c hc => (hrest c (memp hc).1).1
 have hAcap2 : ∀ c ∈ R, (A c).card <= 2 := fun c hc => by have := hAcap c; rw [(hrest c (memp hc).1).2.2.2] at this; exact this
 have h012 : ∀ c, c ∈ C0 -> c ∈ C1 -> c ∉ C2 := fun c h0 h1 h2 => by
   have hsub : ({v0, v1, v2} : (Finset (Fin 13))) ⊆ A c := isub (mfp h0).2 (isub (mfp h1).2 (ssir (mfp h2).2))
   have hc3 : ({v0, v1, v2} : (Finset (Fin 13))).card = 3 := by
     rw [cinm (by simp only [mem_insert, mem_singleton, h01, h02, or_self, not_false_eq_true]), cpair h12]
   have := clc hsub; have := hAcap2 c (mfp h0).1; omega
 have hU_card2 : ∀ {v : Fin 13} {Cv : Finset (Fin 7)}, (∀ c ∈ Cv, 2 <= e.avail v c) -> ∀ c ∈ Cv, 2 <= (U v c).card :=
   fun {v Cv} hv2 c hc => by
     rw [card_N2_sdiff_eq_avail e.L e.hlin v (e.S c) (not_mem_S_of_avail_pos e.L (e.S c) v (show 1 <= e.avail v c by have := hv2 c hc; omega))]
     exact hv2 c hc
 have hU_pair : ∀ v ca cb, ca ∈ R -> cb ∈ R -> ca ≠ cb -> e.d2 v - 4 <= (U v ca ∪ U v cb).card := fun v ca cb h1 h2 hne => by
   have h := p3_union_pair e v ca cb hne; rw [hRm2 ca h1, hRm2 cb h2] at h; exact h
 have h0S : ∀ c ∈ C0, v0 ∉ e.S c := fun c hc => not_mem_S_of_avail_pos e.L (e.S c) v0 (show 1 <= e.avail v0 c by have := h0_av2 c hc; omega)
 have h1S : ∀ c ∈ C1, v1 ∉ e.S c := fun c hc => not_mem_S_of_avail_pos e.L (e.S c) v1 (show 1 <= e.avail v1 c by have := h1_av2 c hc; omega)
 have h2S : ∀ c ∈ C2, v2 ∉ e.S c := fun c hc => not_mem_S_of_avail_pos e.L (e.S c) v2 (show 1 <= e.avail v2 c by have := h2_av2 c hc; omega)
 have hpair_sub2 : ∀ (v z1 z2 : Fin 13) (ca cb : Fin 7), ca ∈ R -> cb ∈ R -> ca ≠ cb ->
     e.d2 v - 6 <= ((U v ca \ {z1, z2}) ∪ (U v cb \ {z1, z2})).card := fun v z1 z2 ca cb h1 h2 hne => by
   have hu := hU_pair v ca cb h1 h2 hne
   have hsub : U v ca ∪ U v cb ⊆ ((U v ca \ {z1, z2}) ∪ (U v cb \ {z1, z2})) ∪ ({z1, z2} : (Finset (Fin 13))) := fun x hx => by
     by_cases hxz : x ∈ ({z1, z2} : (Finset (Fin 13))); exact mur_ _ hxz
     rcases mump hx with h | h
     · exact mul_ _ (mul_ _ (msdr ⟨h, hxz⟩))
     · exact mul_ _ (mur_ _ (msdr ⟨h, hxz⟩))
   have := clc hsub; have := cul ((U v ca \ {z1, z2}) ∪ (U v cb \ {z1, z2})) ({z1, z2} : (Finset (Fin 13)))
   have := cil z1 ({z2} : (Finset (Fin 13))); rw [csing] at this; omega
 have hzero_big : ∀ (v z1 z2 : Fin 13) (hz : z1 ≠ z2) (c_b : Fin 7) (hcbR : c_b ∈ R), U v c_b = {z1, z2} ->
     ∀ c ∈ R, c ≠ c_b -> e.d2 v - 6 <= (U v c \ {z1, z2}).card := fun v z1 z2 hz c_b hcbR heq c hcR hne => by
   have hu := hU_pair v c_b c hcbR hcR hne.symm
   have hsub : U v c_b ∪ U v c ⊆ (U v c \ {z1, z2}) ∪ ({z1, z2} : (Finset (Fin 13))) := fun x hx => by
     by_cases hx2 : x ∈ ({z1, z2} : (Finset (Fin 13))); exact mur_ _ hx2
     rcases mump hx with h | h; rw [heq] at h; exact absurd h hx2; exact mul_ _ (msdr ⟨h, hx2⟩)
   have := clc hsub; have := cul (U v c \ {z1, z2}) ({z1, z2} : (Finset (Fin 13))); rw [cpair hz] at this; omega
 have hnsup_of_zero : ∀ {v z1 z2 : Fin 13} {Cv : Finset (Fin 7)}, z1 ≠ z2 ->
     (∀ c ∈ Cv, v ∉ e.S c) -> (v ∉ e.S cL -> v ∉ A cL -> ∀ c ∈ Cv, e.d2 v - 4 <= e.avail v c) -> 7 <= e.d2 v ->
     (∃ c ∈ Cv, U v c = {z1, z2}) -> v ∈ e.S cL \/ v ∈ A cL := fun {v z1 z2 Cv} hz hvS hvsup hd7 ⟨c, hc, heq⟩ => by
   by_contra h; push Not at h
   have h1 := hvsup h.1 h.2 c hc
   have h2 : (U v c).card = e.avail v c := card_N2_sdiff_eq_avail e.L e.hlin v (e.S c) (hvS c hc)
   rw [heq, cpair hz] at h2; omega
 have hT_one_s2 : C0.card + 2 <= e.d2 v0 - 4 \/ C1.card + 2 <= e.d2 v1 - 4 \/ C2.card + 2 <= e.d2 v2 - 4 := by
   have hsP : e.s ∈ ({v0, v1, v2} : (Finset (Fin 13))) := hPeq ▸ hTP hsT
   rcases mimp hsP with h | h
   · left; have ht : v0 ∈ T := h ▸ hsT; simp only [ht, ↓reduceIte] at hf0_deg; split_ifs at hf0_deg <;> omega
   · rcases mimp h with h' | h'
     · right; left; have ht : v1 ∈ T := h' ▸ hsT; simp only [ht, ↓reduceIte] at hf1_deg; split_ifs at hf1_deg <;> omega
     · right; right; have ht : v2 ∈ T := msmp h' ▸ hsT; simp only [ht, ↓reduceIte] at hf2_deg; split_ifs at hf2_deg <;> omega
 have h1_of_nz : ∀ {v z1 z2 : Fin 13} {Cv : Finset (Fin 7)}, z1 ≠ z2 -> (∀ c ∈ Cv, 2 <= e.avail v c) ->
     (¬ ∃ c ∈ Cv, U v c = {z1, z2}) -> ∀ c ∈ Cv, 1 <= (U v c \ {z1, z2}).card := fun {v z1 z2 Cv} hz hv2 hno c hc => by
   have h2 := hU_card2 hv2 c hc; by_contra hlt
   exact hno ⟨c, hc, eoscl (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega))) (by rw [cpair hz]; exact h2)⟩
 by_cases hz0 : ∃ c0 ∈ C0, U v0 c0 = {v1, v2}
 · by_cases hz1 : ∃ c1 ∈ C1, U v1 c1 = {v0, v2}
   · by_cases hz2 : ∃ c2 ∈ C2, U v2 c2 = {v0, v1}
     ·
       obtain ⟨c_b0, hcb0_0, hcb0_eq⟩ := hz0
       obtain ⟨c_b1, hcb1_1, hcb1_eq⟩ := hz1
       obtain ⟨c_b2, hcb2_2, hcb2_eq⟩ := hz2
       have h0ns : v0 ∈ e.S cL \/ v0 ∈ A cL := hnsup_of_zero h12 h0S hf0_sup hd07 ⟨c_b0, hcb0_0, hcb0_eq⟩
       have h1ns : v1 ∈ e.S cL \/ v1 ∈ A cL := hnsup_of_zero h02 h1S hf1_sup hd17 ⟨c_b1, hcb1_1, hcb1_eq⟩
       have h2ns : v2 ∈ e.S cL \/ v2 ∈ A cL := hnsup_of_zero h01 h2S hf2_sup hd27 ⟨c_b2, hcb2_2, hcb2_eq⟩
       have h1_nSb0 : v1 ∉ e.S c_b0 := (msdp (hcb0_eq ▸ mis v1 {v2})).2
       have h2_nSb0 : v2 ∉ e.S c_b0 := (msdp (hcb0_eq ▸ mim (mss v2))).2
       have h0_nSb1 : v0 ∉ e.S c_b1 := (msdp (hcb1_eq ▸ mis v0 {v2})).2
       have h2_nSb1 : v2 ∉ e.S c_b1 := (msdp (hcb1_eq ▸ mim (mss v2))).2
       have h0_nSb2 : v0 ∉ e.S c_b2 := (msdp (hcb2_eq ▸ mis v0 {v1})).2
       have h1_nSb2 : v1 ∉ e.S c_b2 := (msdp (hcb2_eq ▸ mim (mss v1))).2
       obtain ⟨c01, c02, c12, h1R, h2R, h3R, hne12, hne13, hne23, h0_1, h1_1, h0_2, h2_2, h1_3, h2_3, hcov0, hcov1, hcov2⟩ :
           ∃ c01 c02 c12 : Fin 7, c01 ∈ R /\ c02 ∈ R /\ c12 ∈ R /\ c01 ≠ c02 /\ c01 ≠ c12 /\ c02 ≠ c12 /\
             v0 ∉ e.S c01 /\ v1 ∉ e.S c01 /\ v0 ∉ e.S c02 /\ v2 ∉ e.S c02 /\ v1 ∉ e.S c12 /\ v2 ∉ e.S c12 /\
             (c_b0 = c01 \/ c_b0 = c02) /\ (c_b1 = c01 \/ c_b1 = c12) /\ (c_b2 = c02 \/ c_b2 = c12) := by
         by_cases e01 : c_b0 = c_b1
         · have hne02' : c_b0 ≠ c_b2 := fun h => h012 c_b0 hcb0_0 (e01 ▸ hcb1_1) (h ▸ hcb2_2)
           by_cases hb2_1 : c_b2 ∈ C1
           · obtain ⟨c2, hc2⟩ := h02_ne
             exact ⟨c_b0, c2, c_b2, (mfp hcb0_0).1, (mfp (minp hc2).1).1, (mfp hcb2_2).1,
               fun h => h012 c_b0 hcb0_0 (e01 ▸ hcb1_1) (h ▸ (minp hc2).2),
               hne02', fun h => h012 c2 (minp hc2).1 (h ▸ hb2_1) (minp hc2).2,
               h0S c_b0 hcb0_0, h1_nSb0, h0S c2 (minp hc2).1, h2S c2 (minp hc2).2, h1_nSb2, h2S c_b2 hcb2_2,
               Or.inl rfl, Or.inl e01.symm, Or.inr rfl⟩
           · obtain ⟨c3, hc3⟩ := h12_ne
             exact ⟨c_b0, c_b2, c3, (mfp hcb0_0).1, (mfp hcb2_2).1, (mfp (minp hc3).1).1,
               hne02', fun h => h012 c_b0 hcb0_0 (e01 ▸ hcb1_1) (h ▸ (minp hc3).2),
               fun h => hb2_1 (h ▸ (minp hc3).1),
               h0S c_b0 hcb0_0, h1_nSb0, h0_nSb2, h2S c_b2 hcb2_2, h1S c3 (minp hc3).1, h2S c3 (minp hc3).2,
               Or.inl rfl, Or.inl e01.symm, Or.inl rfl⟩
         · by_cases e02 : c_b0 = c_b2
           · have hne01' : c_b0 ≠ c_b1 := e01
             by_cases hb1_2 : c_b1 ∈ C2
             · obtain ⟨c1, hc1⟩ := h01_ne
               exact ⟨c1, c_b0, c_b1, (mfp (minp hc1).1).1, (mfp hcb0_0).1, (mfp hcb1_1).1,
                 fun h => h012 c1 (minp hc1).1 (minp hc1).2 (h ▸ e02 ▸ hcb2_2),
                 fun h => h012 c1 (minp hc1).1 (minp hc1).2 (h ▸ hb1_2),
                 hne01', h0S c1 (minp hc1).1, h1S c1 (minp hc1).2, h0S c_b0 hcb0_0, h2_nSb0, h1S c_b1 hcb1_1, h2_nSb1,
                 Or.inr rfl, Or.inr rfl, Or.inl e02.symm⟩
             · obtain ⟨c3, hc3⟩ := h12_ne
               exact ⟨c_b1, c_b0, c3, (mfp hcb1_1).1, (mfp hcb0_0).1, (mfp (minp hc3).1).1,
                 hne01'.symm, fun h => hb1_2 (h ▸ (minp hc3).2),
                 fun h => h012 c_b0 hcb0_0 (h ▸ (minp hc3).1) (e02 ▸ hcb2_2),
                 h0_nSb1, h1S c_b1 hcb1_1, h0S c_b0 hcb0_0, h2_nSb0, h1S c3 (minp hc3).1, h2S c3 (minp hc3).2,
                 Or.inr rfl, Or.inl rfl, Or.inl e02.symm⟩
           · by_cases e12 : c_b1 = c_b2
             · by_cases hb0_2 : c_b0 ∈ C2
               · obtain ⟨c1, hc1⟩ := h01_ne
                 exact ⟨c1, c_b0, c_b1, (mfp (minp hc1).1).1, (mfp hcb0_0).1, (mfp hcb1_1).1,
                   fun h => h012 c1 (minp hc1).1 (minp hc1).2 (h ▸ hb0_2),
                   fun h => h012 c1 (minp hc1).1 (minp hc1).2 (h ▸ e12 ▸ hcb2_2),
                   e01, h0S c1 (minp hc1).1, h1S c1 (minp hc1).2, h0S c_b0 hcb0_0, h2_nSb0, h1S c_b1 hcb1_1, h2_nSb1,
                   Or.inr rfl, Or.inr rfl, Or.inr e12.symm⟩
               · obtain ⟨c2, hc2⟩ := h02_ne
                 exact ⟨c_b0, c2, c_b1, (mfp hcb0_0).1, (mfp (minp hc2).1).1, (mfp hcb1_1).1,
                   fun h => hb0_2 (h ▸ (minp hc2).2), e01,
                   fun h => h012 c2 (minp hc2).1 (h ▸ hcb1_1) (minp hc2).2,
                   h0S c_b0 hcb0_0, h1_nSb0, h0S c2 (minp hc2).1, h2S c2 (minp hc2).2, h1S c_b1 hcb1_1, h2_nSb1,
                   Or.inl rfl, Or.inr rfl, Or.inr e12.symm⟩
             · exact ⟨c_b0, c_b2, c_b1, (mfp hcb0_0).1, (mfp hcb2_2).1, (mfp hcb1_1).1, e02, e01, fun h => e12 h.symm,
                 h0S c_b0 hcb0_0, h1_nSb0, h0_nSb2, h2S c_b2 hcb2_2, h1S c_b1 hcb1_1, h2_nSb1,
                 Or.inl rfl, Or.inr rfl, Or.inl rfl⟩
       have htwo_s2 : (C1.card + 2 <= e.d2 v1 - 4 /\ C2.card + 2 <= e.d2 v2 - 4) \/
           (C0.card + 2 <= e.d2 v0 - 4 /\ C2.card + 2 <= e.d2 v2 - 4) \/
           (C0.card + 2 <= e.d2 v0 - 4 /\ C1.card + 2 <= e.d2 v1 - 4) := by
         rcases h0ns with h0SL | h0A
         · have h1A := h1ns.resolve_left fun h => branchB_no_edge_in_ScL e hcLw h01 h0SL h hL01
           have h2A := h2ns.resolve_left fun h => branchB_no_edge_in_ScL e hcLw h02 h0SL h hL02
           exact Or.inl ⟨by rw [if_pos h1A] at hf1_deg; split_ifs at hf1_deg <;> omega,
             by rw [if_pos h2A] at hf2_deg; split_ifs at hf2_deg <;> omega⟩
         · rcases h1ns with h1SL | h1A
           · have h2A := h2ns.resolve_left fun h => branchB_no_edge_in_ScL e hcLw h12 h1SL h hL12
             exact Or.inr (Or.inl ⟨by rw [if_pos h0A] at hf0_deg; split_ifs at hf0_deg <;> omega,
               by rw [if_pos h2A] at hf2_deg; split_ifs at hf2_deg <;> omega⟩)
           · exact Or.inr (Or.inr ⟨by rw [if_pos h0A] at hf0_deg; split_ifs at hf0_deg <;> omega,
               by rw [if_pos h1A] at hf1_deg; split_ifs at hf1_deg <;> omega⟩)
       have hC0_big : ∀ c ∈ (C0.erase c01).erase c02,
           ((C0.erase c01).erase c02).card + (if C0.card + 2 <= e.d2 v0 - 4 then 1 else 0) <= (U v0 c \ {v1, v2}).card := fun c hc => by
         have hneq : c ≠ c_b0 := by rcases hcov0 with rfl | rfl; exact (memp (mme hc)).1; exact (memp hc).1
         have hb := hzero_big v0 v1 v2 h12 c_b0 (mfp hcb0_0).1 hcb0_eq c (mfp (mme (mme hc))).1 hneq
         have hle : ((C0.erase c01).erase c02).card <= C0.card - 1 := by
           rcases hcov0 with rfl | rfl
           · exact (clc (esub _ _)).trans (by rw [ceom hcb0_0])
           · by_cases h1 : c01 ∈ C0; rw [ceom (memr ⟨hne12.symm, hcb0_0⟩), ceom h1]; omega; rw [eenm h1, ceom hcb0_0]
         split_ifs <;> omega
       have hC1_big : ∀ c ∈ (C1.erase c01).erase c12,
           ((C1.erase c01).erase c12).card + (if C1.card + 2 <= e.d2 v1 - 4 then 1 else 0) <= (U v1 c \ {v0, v2}).card := fun c hc => by
         have hneq : c ≠ c_b1 := by rcases hcov1 with rfl | rfl; exact (memp (mme hc)).1; exact (memp hc).1
         have hb := hzero_big v1 v0 v2 h02 c_b1 (mfp hcb1_1).1 hcb1_eq c (mfp (mme (mme hc))).1 hneq
         have hle : ((C1.erase c01).erase c12).card <= C1.card - 1 := by
           rcases hcov1 with rfl | rfl
           · exact (clc (esub _ _)).trans (by rw [ceom hcb1_1])
           · by_cases h1 : c01 ∈ C1; rw [ceom (memr ⟨hne13.symm, hcb1_1⟩), ceom h1]; omega; rw [eenm h1, ceom hcb1_1]
         split_ifs <;> omega
       have hC2_big : ∀ c ∈ (C2.erase c02).erase c12,
           ((C2.erase c02).erase c12).card + (if C2.card + 2 <= e.d2 v2 - 4 then 1 else 0) <= (U v2 c \ {v0, v1}).card := fun c hc => by
         have hneq : c ≠ c_b2 := by rcases hcov2 with rfl | rfl; exact (memp (mme hc)).1; exact (memp hc).1
         have hb := hzero_big v2 v0 v1 h01 c_b2 (mfp hcb2_2).1 hcb2_eq c (mfp (mme (mme hc))).1 hneq
         have hle : ((C2.erase c02).erase c12).card <= C2.card - 1 := by
           rcases hcov2 with rfl | rfl
           · exact (clc (esub _ _)).trans (by rw [ceom hcb2_2])
           · by_cases h1 : c02 ∈ C2; rw [ceom (memr ⟨hne23.symm, hcb2_2⟩), ceom h1]; omega; rw [eenm h1, ceom hcb2_2]
         split_ifs <;> omega
       rcases htwo_s2 with ⟨hs12, hs22⟩ | ⟨hs02, hs22⟩ | ⟨hs02, hs12⟩
       · obtain ⟨f0, f1, f2, i0, m0, i1, m1, i2, m2, d01, d02, d12⟩ :=
           hall_three_seq3 ((C0.erase c01).erase c02) ((C1.erase c01).erase c12) ((C2.erase c02).erase c12)
             (fun c h0 h1 h2 => h012 c (mme (mme h0)) (mme (mme h1)) (mme (mme h2)))
             (fun c => U v0 c \ {v1, v2}) (fun c => U v1 c \ {v0, v2}) (fun c => U v2 c \ {v0, v1})
             (fun c hc => by have := hC0_big c hc; have := cp_r ⟨c, hc⟩; omega)
             (fun ca ha _ _ _ => (by have := hC0_big ca ha; omega : ((C0.erase c01).erase c02).card <= (U v0 ca \ {v1, v2}).card).trans (clc subset_union_left))
             (fun c hc => by have := hC1_big c hc; rw [if_pos hs12] at this; exact this)
             (fun c hc => by have := hC2_big c hc; rw [if_pos hs22] at this; exact this)
         exact mk_E3_3 e hrest A hAsub hAcap h01 h02 h12 hPeq h0_av2 h1_av2 h2_av2 hL01 hL02 hL12
           c01 c02 c12 h1R h2R h3R hne12 hne13 hne23 h0_1 h1_1 h0_2 h2_2 h1_3 h2_3 f0 f1 f2 i0 m0 i1 m1 i2 m2 d01 d02 d12
       · obtain ⟨f1, f0, f2, i1, m1, i0, m0, i2, m2, d10, d12, d02⟩ :=
           hall_three_seq3 ((C1.erase c01).erase c12) ((C0.erase c01).erase c02) ((C2.erase c02).erase c12)
             (fun c h1 h0 h2 => h012 c (mme (mme h0)) (mme (mme h1)) (mme (mme h2)))
             (fun c => U v1 c \ {v0, v2}) (fun c => U v0 c \ {v1, v2}) (fun c => U v2 c \ {v0, v1})
             (fun c hc => by have := hC1_big c hc; have := cp_r ⟨c, hc⟩; omega)
             (fun ca ha _ _ _ => (by have := hC1_big ca ha; omega : ((C1.erase c01).erase c12).card <= (U v1 ca \ {v0, v2}).card).trans (clc subset_union_left))
             (fun c hc => by have := hC0_big c hc; rw [if_pos hs02] at this; exact this)
             (fun c hc => by have := hC2_big c hc; rw [if_pos hs22] at this; exact this)
         exact mk_E3_3 e hrest A hAsub hAcap h01 h02 h12 hPeq h0_av2 h1_av2 h2_av2 hL01 hL02 hL12
           c01 c02 c12 h1R h2R h3R hne12 hne13 hne23 h0_1 h1_1 h0_2 h2_2 h1_3 h2_3 f0 f1 f2 i0 m0 i1 m1 i2 m2 (fun c h0 h1 => (d10 c h1 h0).symm) d02 d12
       · obtain ⟨f2, f0, f1, i2, m2, i0, m0, i1, m1, d20, d21, d01⟩ :=
           hall_three_seq3 ((C2.erase c02).erase c12) ((C0.erase c01).erase c02) ((C1.erase c01).erase c12)
             (fun c h2 h0 h1 => h012 c (mme (mme h0)) (mme (mme h1)) (mme (mme h2)))
             (fun c => U v2 c \ {v0, v1}) (fun c => U v0 c \ {v1, v2}) (fun c => U v1 c \ {v0, v2})
             (fun c hc => by have := hC2_big c hc; have := cp_r ⟨c, hc⟩; omega)
             (fun ca ha _ _ _ => (by have := hC2_big ca ha; omega : ((C2.erase c02).erase c12).card <= (U v2 ca \ {v0, v1}).card).trans (clc subset_union_left))
             (fun c hc => by have := hC0_big c hc; rw [if_pos hs02] at this; exact this)
             (fun c hc => by have := hC1_big c hc; rw [if_pos hs12] at this; exact this)
         exact mk_E3_3 e hrest A hAsub hAcap h01 h02 h12 hPeq h0_av2 h1_av2 h2_av2 hL01 hL02 hL12
           c01 c02 c12 h1R h2R h3R hne12 hne13 hne23 h0_1 h1_1 h0_2 h2_2 h1_3 h2_3 f0 f1 f2 i0 m0 i1 m1 i2 m2 d01 (fun c h0 h2 => (d20 c h2 h0).symm) (fun c h1 h2 => (d21 c h2 h1).symm)
     · obtain ⟨c_b0, hcb0_0, hcb0_eq⟩ := hz0; obtain ⟨c_b1, hcb1_1, hcb1_eq⟩ := hz1
       exact deg2_main_E3_case4_2z e hcLw hrest T hTP hsT hT_spec A hAsub hAcap hAdeg hAphi v0 v1 v2 h01 h02 h12 hPeq hL01 hL02 hL12 h0_av2 h1_av2 h2_av2 h0_ge2 h1_ge2 h2_ge2 h01_ne h02_ne h12_ne
         c_b0 hcb0_0 hcb0_eq c_b1 hcb1_1 hcb1_eq (h1_of_nz h01 h2_av2 hz2)
   · by_cases hz2 : ∃ c2 ∈ C2, U v2 c2 = {v0, v1}
     · obtain ⟨c_b0, hcb0_0, hcb0_eq⟩ := hz0; obtain ⟨c_b2, hcb2_2, hcb2_eq⟩ := hz2
       exact deg2_main_E3_case4_2z e hcLw hrest T hTP hsT hT_spec A hAsub hAcap hAdeg hAphi v0 v2 v1 h02 h01 h12.symm
         (by rw [hPeq]; ext w; simp only [mem_insert, mem_singleton]; exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl | rfl <;> simp⟩)
         hL02 hL01 (by rw [pair_comm]; exact hL12) h0_av2 h2_av2 h1_av2 h0_ge2 h2_ge2 h1_ge2 h02_ne h01_ne (by rw [inter_comm]; exact h12_ne)
         c_b0 hcb0_0 (by rw [pair_comm]; exact hcb0_eq) c_b2 hcb2_2 hcb2_eq (h1_of_nz h02 h1_av2 hz1)
     · obtain ⟨c_b0, hcb0_0, hcb0_eq⟩ := hz0
       exact deg2_main_E3_case4_1z e hcLw hrest T hTP hsT hT_spec A hAsub hAcap hAdeg hAphi v0 v1 v2 h01 h02 h12 hPeq hL01 hL02 hL12 h0_av2 h1_av2 h2_av2 h0_ge2 h1_ge2 h2_ge2 h01_ne h02_ne h12_ne
         c_b0 hcb0_0 hcb0_eq (h1_of_nz h02 h1_av2 hz1) (h1_of_nz h01 h2_av2 hz2)
 · by_cases hz1 : ∃ c1 ∈ C1, U v1 c1 = {v0, v2}
   · by_cases hz2 : ∃ c2 ∈ C2, U v2 c2 = {v0, v1}
     · obtain ⟨c_b1, hcb1_1, hcb1_eq⟩ := hz1; obtain ⟨c_b2, hcb2_2, hcb2_eq⟩ := hz2
       exact deg2_main_E3_case4_2z e hcLw hrest T hTP hsT hT_spec A hAsub hAcap hAdeg hAphi v1 v2 v0 h12 h01.symm h02.symm
         (by rw [hPeq]; ext w; simp only [mem_insert, mem_singleton]; exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl | rfl <;> simp⟩)
         hL12 (by rw [pair_comm]; exact hL01) (by rw [pair_comm]; exact hL02) h1_av2 h2_av2 h0_av2 h1_ge2 h2_ge2 h0_ge2 h12_ne
         (by rw [inter_comm]; exact h01_ne) (by rw [inter_comm]; exact h02_ne)
         c_b1 hcb1_1 (by rw [pair_comm]; exact hcb1_eq) c_b2 hcb2_2 (by rw [pair_comm]; exact hcb2_eq) (h1_of_nz h12 h0_av2 hz0)
     · obtain ⟨c_b1, hcb1_1, hcb1_eq⟩ := hz1
       exact deg2_main_E3_case4_1z e hcLw hrest T hTP hsT hT_spec A hAsub hAcap hAdeg hAphi v1 v0 v2 h01.symm h12 h02
         (by rw [hPeq]; ext w; simp only [mem_insert, mem_singleton]; exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl | rfl <;> simp⟩)
         (by rw [pair_comm]; exact hL01) hL12 hL02 h1_av2 h0_av2 h2_av2 h1_ge2 h0_ge2 h2_ge2 (by rw [inter_comm]; exact h01_ne) h12_ne h02_ne
         c_b1 hcb1_1 hcb1_eq (h1_of_nz h12 h0_av2 hz0) (fun c hc => by rw [pair_comm]; exact h1_of_nz h01 h2_av2 hz2 c hc)
   · by_cases hz2 : ∃ c2 ∈ C2, U v2 c2 = {v0, v1}
     · obtain ⟨c_b2, hcb2_2, hcb2_eq⟩ := hz2
       exact deg2_main_E3_case4_1z e hcLw hrest T hTP hsT hT_spec A hAsub hAcap hAdeg hAphi v2 v0 v1 h02.symm h12.symm h01
         (by rw [hPeq]; ext w; simp only [mem_insert, mem_singleton]; exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl | rfl <;> simp⟩)
         (by rw [pair_comm]; exact hL02) (by rw [pair_comm]; exact hL12) hL01 h2_av2 h0_av2 h1_av2 h2_ge2 h0_ge2 h1_ge2
         (by rw [inter_comm]; exact h02_ne) (by rw [inter_comm]; exact h12_ne) h01_ne
         c_b2 hcb2_2 hcb2_eq (fun c hc => by rw [pair_comm]; exact h1_of_nz h12 h0_av2 hz0 c hc) (fun c hc => by rw [pair_comm]; exact h1_of_nz h02 h1_av2 hz1 c hc)
     ·
       rcases hT_one_s2 with hs02 | hs12 | hs22
       · exact deg2_main_E3_case4_0z e hcLw hrest T hTP hsT hT_spec A hAsub hAcap hAdeg hAphi v1 v2 v0 h12 h01.symm h02.symm
           (by rw [hPeq]; ext w; simp only [mem_insert, mem_singleton]; exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl | rfl <;> simp⟩)
           hL12 (by rw [pair_comm]; exact hL01) (by rw [pair_comm]; exact hL02) h1_av2 h2_av2 h0_av2 h1_ge2 h2_ge2 h0_ge2 h12_ne
           (by rw [inter_comm]; exact h01_ne) (by rw [inter_comm]; exact h02_ne) hs02
           (fun c hc => by rw [pair_comm]; exact h1_of_nz h02 h1_av2 hz1 c hc)
           (fun c hc => by rw [pair_comm]; exact h1_of_nz h01 h2_av2 hz2 c hc)
           (h1_of_nz h12 h0_av2 hz0)
       · exact deg2_main_E3_case4_0z e hcLw hrest T hTP hsT hT_spec A hAsub hAcap hAdeg hAphi v0 v2 v1 h02 h01 h12.symm
           (by rw [hPeq]; ext w; simp only [mem_insert, mem_singleton]; exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl | rfl <;> simp⟩)
           hL02 hL01 (by rw [pair_comm]; exact hL12) h0_av2 h2_av2 h1_av2 h0_ge2 h2_ge2 h1_ge2 h02_ne h01_ne (by rw [inter_comm]; exact h12_ne) hs12
           (fun c hc => by rw [pair_comm]; exact h1_of_nz h12 h0_av2 hz0 c hc)
           (h1_of_nz h01 h2_av2 hz2) (h1_of_nz h02 h1_av2 hz1)
       · exact deg2_main_E3_case4_0z e hcLw hrest T hTP hsT hT_spec A hAsub hAcap hAdeg hAphi v0 v1 v2 h01 h02 h12 hPeq hL01 hL02 hL12 h0_av2 h1_av2 h2_av2 h0_ge2 h1_ge2 h2_ge2 h01_ne h02_ne h12_ne hs22
           (h1_of_nz h12 h0_av2 hz0) (h1_of_nz h02 h1_av2 hz1) (h1_of_nz h01 h2_av2 hz2)
set_option maxHeartbeats 1200000 in
private lemma deg2_main_E3_case3 (e : P3Env)
   {cL : Fin 7} (hcLw : e.w cL <= 4)
   (hrest : ∀ c : Fin 7, c ≠ cL -> e.m c = 2 /\ 6 <= e.w c /\ e.w c <= 8 /\ cap1 e c = 2)
   (T : (Finset (Fin 13))) (hTP : T ⊆ e.P) (hsT : e.s ∈ T)
   (hT_spec :
     (T = {e.s} /\ (∀ v ∈ e.P, v ≠ e.s -> 8 <= e.d2 v) /\ (e.P.card = 3 -> ∀ v ∈ e.P, e.d2 v = 9)) \/
     (∃ y2 ∈ e.P, e.s ≠ y2 /\ T = {e.s, y2} /\
       (e.d2 e.s = 7 \/ e.d2 y2 = 7 \/ (univ.filter fun u : Fin 13 => u ∉ e.P /\ e.d4 u = 0).card <= 1) /\
       True))
   (A : Fin 7 -> (Finset (Fin 13))) (hAsub : ∀ c, A c ⊆ e.P) (hAcap : ∀ c, (A c).card <= cap1 e c)
   (hAdeg : ∀ v ∈ e.P, (univ.filter fun c : Fin 7 => v ∈ A c).card = (if v ∈ T then e.d2 v - 6 else e.d2 v - 5))
   (hAphi : ∀ v ∈ e.P, ∀ j1 j2 : Fin 7, j1 ≠ j2 ->
     v ∈ A j1 -> 1 <= e.avail v j2 -> v ∉ A j2 -> (A j2).card + 1 <= cap1 e j2 ->
     (A j1).card + 100 * e.avail v j2 <= ((A j2).card + 1) + 100 * e.avail v j1)
   {v0 v1 v2 : Fin 13} (h01 : v0 ≠ v1) (h02 : v0 ≠ v2) (h12 : v1 ≠ v2)
   (hPeq : e.P = {v0, v1, v2})
   (h0_ge2 : 2 <= ((univ.erase cL).filter fun c => v0 ∈ A c).card)
   (h1_ge2 : 2 <= ((univ.erase cL).filter fun c => v1 ∈ A c).card)
   (h2_ge2 : 2 <= ((univ.erase cL).filter fun c => v2 ∈ A c).card)
   (h0_av2 : ∀ c ∈ (univ.erase cL).filter fun c => v0 ∈ A c, 2 <= e.avail v0 c)
   (h1_av2 : ∀ c ∈ (univ.erase cL).filter fun c => v1 ∈ A c, 2 <= e.avail v1 c)
   (h2_av2 : ∀ c ∈ (univ.erase cL).filter fun c => v2 ∈ A c, 2 <= e.avail v2 c)
   (hL01 : ({v0, v1} : (Finset (Fin 13))) ∈ e.L) (hL02 : ({v0, v2} : (Finset (Fin 13))) ∈ e.L) (hL12 : ({v1, v2} : (Finset (Fin 13))) ∈ e.L)
   (h01_ne : (((univ.erase cL).filter fun c => v0 ∈ A c) ∩ ((univ.erase cL).filter fun c => v1 ∈ A c)).Nonempty)
   (h02_ne : (((univ.erase cL).filter fun c => v0 ∈ A c) ∩ ((univ.erase cL).filter fun c => v2 ∈ A c)).Nonempty)
   (h12_emp : (((univ.erase cL).filter fun c => v1 ∈ A c) ∩ ((univ.erase cL).filter fun c => v2 ∈ A c)) = ∅)
   (hs12 : ((univ.erase cL).filter fun c => v1 ∈ A c).card + 2 <= e.d2 v1 - 4) :
   ∃ N_base : Fin 7 -> Finset (Finset (Fin 13)),
     (∀ c, N_base c ⊆ e.L.filter fun z => z.card = 2) /\
     (∀ c, ∀ e₁ ∈ N_base c, ∀ e₂ ∈ N_base c, e₁ ≠ e₂ -> Disjoint e₁ e₂) /\
     (∀ c, ∀ z ∈ N_base c, Disjoint z (e.S c)) /\
     (∀ c₁ c₂, c₁ ≠ c₂ -> Disjoint (N_base c₁) (N_base c₂)) /\
     (∀ c, c ∉ (univ.erase cL) -> N_base c = ∅) /\
     (∀ c ∈ (univ.erase cL), ∀ x ∈ A c, ∃ z ∈ N_base c, x ∈ z) := by
 let R := (univ : Finset (Fin 7)).erase cL
 let C0 := R.filter fun c => v0 ∈ A c
 let C1 := R.filter fun c => v1 ∈ A c
 let C2 := R.filter fun c => v2 ∈ A c
 let N2 : Fin 13 -> (Finset (Fin 13)) := fun v => (e.L.filter fun z => z.card = 2 /\ v ∈ z).biUnion fun z => z.erase v
 let U : Fin 13 -> Fin 7 -> (Finset (Fin 13)) := fun v c => N2 v \ e.S c
 change 2 <= C0.card at h0_ge2; change 2 <= C1.card at h1_ge2; change 2 <= C2.card at h2_ge2
 change (C0 ∩ C1).Nonempty at h01_ne; change (C0 ∩ C2).Nonempty at h02_ne; change C1 ∩ C2 = ∅ at h12_emp
 change C1.card + 2 <= e.d2 v1 - 4 at hs12
 have h0P : v0 ∈ e.P := hPeq ▸ mis _ _
 have h1P : v1 ∈ e.P := hPeq ▸ mim (mis _ _)
 have h2P : v2 ∈ e.P := hPeq ▸ mim (mim (mss _))
 have hP3 : e.P.card = 3 := by
   rw [hPeq, cinm (by simp only [mem_insert, mem_singleton, h01, h02, or_self, not_false_eq_true]), cpair h12]
 have hd07 : 7 <= e.d2 v0 := (mfp h0P).2; have hd17 : 7 <= e.d2 v1 := (mfp h1P).2; have hd27 : 7 <= e.d2 v2 := (mfp h2P).2
 have ⟨hf0_deg, hf0_sup⟩ := branchB_vertex_facts e hcLw T A hAsub hAdeg hAphi h0P
 have ⟨hf1_deg, hf1_sup⟩ := branchB_vertex_facts e hcLw T A hAsub hAdeg hAphi h1P
 have ⟨hf2_deg, hf2_sup⟩ := branchB_vertex_facts e hcLw T A hAsub hAdeg hAphi h2P
 change C0.card + (if v0 ∈ A cL then 1 else 0) = (if v0 ∈ T then e.d2 v0 - 6 else e.d2 v0 - 5) at hf0_deg
 change C1.card + (if v1 ∈ A cL then 1 else 0) = (if v1 ∈ T then e.d2 v1 - 6 else e.d2 v1 - 5) at hf1_deg
 change C2.card + (if v2 ∈ A cL then 1 else 0) = (if v2 ∈ T then e.d2 v2 - 6 else e.d2 v2 - 5) at hf2_deg
 have hs01 : C0.card + 1 <= e.d2 v0 - 4 := by split_ifs at hf0_deg <;> omega
 have hs21 : C2.card + 1 <= e.d2 v2 - 4 := by split_ifs at hf2_deg <;> omega
 have hRm2 : ∀ c ∈ R, e.m c = 2 := fun c hc => (hrest c (memp hc).1).1
 have h012 : ∀ c, c ∈ C0 -> c ∈ C1 -> c ∉ C2 := fun c _ h1 h2 => nme c (h12_emp ▸ minr ⟨h1, h2⟩)
 have hU_card2 : ∀ {v : Fin 13} {Cv : Finset (Fin 7)}, (∀ c ∈ Cv, 2 <= e.avail v c) -> ∀ c ∈ Cv, 2 <= (U v c).card :=
   fun {v Cv} hv2 c hc => by
     rw [card_N2_sdiff_eq_avail e.L e.hlin v (e.S c) (not_mem_S_of_avail_pos e.L (e.S c) v (show 1 <= e.avail v c by have := hv2 c hc; omega))]
     exact hv2 c hc
 have hU_pair : ∀ v ca cb, ca ∈ R -> cb ∈ R -> ca ≠ cb -> e.d2 v - 4 <= (U v ca ∪ U v cb).card := fun v ca cb h1 h2 hne => by
   have h := p3_union_pair e v ca cb hne; rw [hRm2 ca h1, hRm2 cb h2] at h; exact h
 have h0S : ∀ c ∈ C0, v0 ∉ e.S c := fun c hc => not_mem_S_of_avail_pos e.L (e.S c) v0 (show 1 <= e.avail v0 c by have := h0_av2 c hc; omega)
 have h1S : ∀ c ∈ C1, v1 ∉ e.S c := fun c hc => not_mem_S_of_avail_pos e.L (e.S c) v1 (show 1 <= e.avail v1 c by have := h1_av2 c hc; omega)
 have h2S : ∀ c ∈ C2, v2 ∉ e.S c := fun c hc => not_mem_S_of_avail_pos e.L (e.S c) v2 (show 1 <= e.avail v2 c by have := h2_av2 c hc; omega)
 have hcard_sub1 : ∀ {v : Fin 13} {Cv : Finset (Fin 7)}, (∀ c ∈ Cv, 2 <= e.avail v c) ->
     ∀ (z : Fin 13), ∀ c ∈ Cv, 1 <= (U v c \ {z}).card := fun {v Cv} hv2 z c hc => by
   have h2 := hU_card2 hv2 c hc
   have := csdi (U v c) {z}
   have := clc (inter_subset_right : U v c ∩ {z} ⊆ {z}); rw [csing] at this; omega
 have hpair_sub1 : ∀ (v z : Fin 13) (ca cb : Fin 7), ca ∈ R -> cb ∈ R -> ca ≠ cb ->
     e.d2 v - 5 <= ((U v ca \ {z}) ∪ (U v cb \ {z})).card := fun v z ca cb h1 h2 hne => by
   have hu := hU_pair v ca cb h1 h2 hne
   have hsub : U v ca ∪ U v cb ⊆ ((U v ca \ {z}) ∪ (U v cb \ {z})) ∪ {z} := fun x hx => by
     by_cases hxz : x = z; exact mur_ _ (hxz ▸ mss _)
     rcases mump hx with h | h
     · exact mul_ _ (mul_ _ (msdr ⟨h, fun hm => hxz (msmp hm)⟩))
     · exact mul_ _ (mur_ _ (msdr ⟨h, fun hm => hxz (msmp hm)⟩))
   have := clc hsub; have := cul ((U v ca \ {z}) ∪ (U v cb \ {z})) ({z} : (Finset (Fin 13))); rw [csing] at this; omega
 have hpair_sub2 : ∀ (v z1 z2 : Fin 13) (ca cb : Fin 7), ca ∈ R -> cb ∈ R -> ca ≠ cb ->
     e.d2 v - 6 <= ((U v ca \ {z1, z2}) ∪ (U v cb \ {z1, z2})).card := fun v z1 z2 ca cb h1 h2 hne => by
   have hu := hU_pair v ca cb h1 h2 hne
   have hsub : U v ca ∪ U v cb ⊆ ((U v ca \ {z1, z2}) ∪ (U v cb \ {z1, z2})) ∪ ({z1, z2} : (Finset (Fin 13))) := fun x hx => by
     by_cases hxz : x ∈ ({z1, z2} : (Finset (Fin 13))); exact mur_ _ hxz
     rcases mump hx with h | h
     · exact mul_ _ (mul_ _ (msdr ⟨h, hxz⟩))
     · exact mul_ _ (mur_ _ (msdr ⟨h, hxz⟩))
   have := clc hsub; have := cul ((U v ca \ {z1, z2}) ∪ (U v cb \ {z1, z2})) ({z1, z2} : (Finset (Fin 13)))
   have := cil z1 ({z2} : (Finset (Fin 13))); rw [csing] at this; omega
 have hzero_big : ∀ (v z1 z2 : Fin 13) (hz : z1 ≠ z2) (c_b : Fin 7) (hcbR : c_b ∈ R), U v c_b = {z1, z2} ->
     ∀ c ∈ R, c ≠ c_b -> e.d2 v - 6 <= (U v c \ {z1, z2}).card := fun v z1 z2 hz c_b hcbR heq c hcR hne => by
   have hu := hU_pair v c_b c hcbR hcR hne.symm
   have hsub : U v c_b ∪ U v c ⊆ (U v c \ {z1, z2}) ∪ ({z1, z2} : (Finset (Fin 13))) := fun x hx => by
     by_cases hx2 : x ∈ ({z1, z2} : (Finset (Fin 13))); exact mur_ _ hx2
     rcases mump hx with h | h; rw [heq] at h; exact absurd h hx2; exact mul_ _ (msdr ⟨h, hx2⟩)
   have := clc hsub; have := cul (U v c \ {z1, z2}) ({z1, z2} : (Finset (Fin 13))); rw [cpair hz] at this; omega
 have h1_of_nz : ∀ {v z1 z2 : Fin 13} {Cv : Finset (Fin 7)}, z1 ≠ z2 -> (∀ c ∈ Cv, 2 <= e.avail v c) ->
     (¬ ∃ c ∈ Cv, U v c = {z1, z2}) -> ∀ c ∈ Cv, 1 <= (U v c \ {z1, z2}).card := fun {v z1 z2 Cv} hz hv2 hno c hc => by
   have h2 := hU_card2 hv2 c hc; by_contra hlt
   exact hno ⟨c, hc, eoscl (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega))) (by rw [cpair hz]; exact h2)⟩
 have hs0_eq1_extra : ¬ (C0.card + 2 <= e.d2 v0 - 4) ->
     (C2.card + 2 <= e.d2 v2 - 4 \/ C1.card + 3 <= e.d2 v1 - 4) := fun hs01_not => by
   have h0nT : v0 ∉ T := fun h => hs01_not (by split_ifs at hf0_deg <;> omega)
   rcases hT_spec with ⟨_, _, hall9⟩ | ⟨y2, hy2P, hsy2, hTeq, _, _⟩
   · have hd19 := hall9 hP3 v1 h1P; have hd29 := hall9 hP3 v2 h2P
     have hR6 : R.card = 6 := by rw [ceom (mem_univ cL), cuniv, cfin]
     have hle6 : (C1 ∪ C2).card <= 6 := (clc (usub (fsub _ _) (fsub _ _))).trans hR6.le
     rw [cuod (disjoint_iff_inter_eq_empty.mpr h12_emp)] at hle6
     by_cases h2s : C2.card + 2 <= e.d2 v2 - 4; exact Or.inl h2s
     right; omega
   · have hsP : e.s ∈ ({v0, v1, v2} : (Finset (Fin 13))) := hPeq ▸ hTP hsT
     have hyP : y2 ∈ ({v0, v1, v2} : (Finset (Fin 13))) := hPeq ▸ hy2P
     have hyT : y2 ∈ T := hTeq ▸ mim (mss _)
     have h2T : v2 ∈ T := by
       rcases mimp hsP with h1 | h1 <;> rcases mimp hyP with h2 | h2
       · exact absurd (h1 ▸ hsT) h0nT
       · exact absurd (h1 ▸ hsT) h0nT
       · exact absurd (h2 ▸ hyT) h0nT
       · rcases mimp h1 with h1' | h1' <;> rcases mimp h2 with h2' | h2'
         · exact absurd (h1'.trans h2'.symm) hsy2
         · exact msmp h2' ▸ hyT
         · exact msmp h1' ▸ hsT
         · exact absurd ((msmp h1').trans (msmp h2').symm) hsy2
     left; simp only [h2T, ↓reduceIte] at hf2_deg; split_ifs at hf2_deg <;> omega
 by_cases hz1 : ∃ c1 ∈ C1, U v1 c1 = {v0, v2}
 · obtain ⟨c_b1, hcb1_1, hcb1_eq⟩ := hz1
   have hcb1_n2 : c_b1 ∉ C2 := fun h => nme c_b1 (h12_emp ▸ minr ⟨hcb1_1, h⟩)
   have h0_nSb1 : v0 ∉ e.S c_b1 := (msdp (hcb1_eq ▸ mis v0 {v2})).2
   have h2_nSb1 : v2 ∉ e.S c_b1 := (msdp (hcb1_eq ▸ mim (mss v2))).2
   have hC1_big : ∀ c ∈ C1.erase c_b1, (C1.erase c_b1).card + 1 <= (U v1 c \ {v0, v2}).card := fun c hc => by
     have hb := hzero_big v1 v0 v2 h02 c_b1 (mfp hcb1_1).1 hcb1_eq c (mfp (mme hc)).1 (memp hc).1
     rw [ceom hcb1_1]; omega
   by_cases hz0 : ∃ c0 ∈ C0, U v0 c0 = {v1, v2}
   ·
     obtain ⟨c_b0, hcb0_0, hcb0_eq⟩ := hz0
     have h1_nSb0 : v1 ∉ e.S c_b0 := (msdp (hcb0_eq ▸ mis v1 {v2})).2
     have h2_nSb0 : v2 ∉ e.S c_b0 := (msdp (hcb0_eq ▸ mim (mss v2))).2
     by_cases heq01 : c_b0 = c_b1
     ·
       obtain ⟨c02, hc02_in⟩ := h02_ne
       have hc02_0 := (minp hc02_in).1; have hc02_2 := (minp hc02_in).2
       have hne : c_b0 ≠ c02 := fun h => hcb1_n2 (heq01 ▸ h ▸ hc02_2)
       obtain ⟨f2, f1, f0, i2, m2, i1, m1, i0, m0, d21, d20, d10⟩ :=
         hall_three_seq3 (C2.erase c02) (C1.erase c_b0) ((C0.erase c_b0).erase c02)
           (fun c h2 h1 h0 => h012 c (mme (mme h0)) (mme h1) (mme h2))
           (fun c => U v2 c \ {v0}) (fun c => U v1 c \ {v0, v2}) (fun c => U v0 c \ {v1, v2})
           (fun c hc => hcard_sub1 h2_av2 v0 c (mme hc))
           (fun ca ha cb hb hne' => by have := hpair_sub1 v2 v0 ca cb (mfp (mme ha)).1 (mfp (mme hb)).1 hne'; rw [ceom hc02_2]; omega)
           (fun c hc => heq01.symm ▸ hC1_big c (heq01 ▸ hc))
           (fun c hc => by
             have hb := hzero_big v0 v1 v2 h12 c_b0 (mfp hcb0_0).1 hcb0_eq c (mfp (mme (mme hc))).1 (memp (mme hc)).1
             rw [ceom (memr ⟨hne.symm, hc02_0⟩), ceom hcb0_0]; omega)
       exact mk_E3_2 e hrest A hAsub hAcap h01 h02 h12 hPeq h0_av2 h1_av2 h2_av2 hL01 hL02
         c_b0 c02 (mfp hcb0_0).1 (mfp hc02_0).1 hne (heq01 ▸ hcb1_n2) (h0S c_b0 hcb0_0) h1_nSb0 (h0S c02 hc02_0) (h2S c02 hc02_2)
         f0 f1 f2 i0 m0 i1 m1 i2 m2 (fun c h0 h1 => (d10 c h1 h0).symm) (fun c h0 h2 => (d20 c h2 h0).symm)
         (fun c h1 h2 => absurd (minr ⟨mme h1, mme h2⟩) (by rw [h12_emp]; exact nme _))
     ·
       by_cases hcb1_0 : c_b1 ∈ C0 \/ C0.card + 2 <= e.d2 v0 - 4
       ·
         have hne : c_b1 ≠ c_b0 := fun h => heq01 h.symm
         obtain ⟨f2, f1, f0, i2, m2, i1, m1, i0, m0, d21, d20, d10⟩ :=
           hall_three_seq3 (C2.erase c_b0) (C1.erase c_b1) ((C0.erase c_b1).erase c_b0)
             (fun c h2 h1 h0 => h012 c (mme (mme h0)) (mme h1) (mme h2))
             (fun c => U v2 c \ {v0}) (fun c => U v1 c \ {v0, v2}) (fun c => U v0 c \ {v1, v2})
             (fun c hc => hcard_sub1 h2_av2 v0 c (mme hc))
             (fun ca ha cb hb hne' => by
               have := hpair_sub1 v2 v0 ca cb (mfp (mme ha)).1 (mfp (mme hb)).1 hne'
               have hle : (C2.erase c_b0).card <= C2.card := clc (esub _ _); omega)
             hC1_big
             (fun c hc => by
               have hb := hzero_big v0 v1 v2 h12 c_b0 (mfp hcb0_0).1 hcb0_eq c (mfp (mme (mme hc))).1 (memp hc).1
               rcases hcb1_0 with h1 | hs02
               · rw [ceom (memr ⟨hne.symm, hcb0_0⟩), ceom h1]; omega
               · have hle : ((C0.erase c_b1).erase c_b0).card <= C0.card - 1 := by
                   by_cases h1 : c_b1 ∈ C0; rw [ceom (memr ⟨hne.symm, hcb0_0⟩), ceom h1]; omega
                   rw [eenm h1, ceom hcb0_0]
                 omega)
         exact mk_E3_2 e hrest A hAsub hAcap h01 h02 h12 hPeq h0_av2 h1_av2 h2_av2 hL01 hL02
           c_b1 c_b0 (mfp hcb1_1).1 (mfp hcb0_0).1 hne hcb1_n2 h0_nSb1 (h1S c_b1 hcb1_1) (h0S c_b0 hcb0_0) h2_nSb0
           f0 f1 f2 i0 m0 i1 m1 i2 m2 (fun c h0 h1 => (d10 c h1 h0).symm) (fun c h0 h2 => (d20 c h2 h0).symm)
           (fun c h1 h2 => absurd (minr ⟨mme h1, mme h2⟩) (by rw [h12_emp]; exact nme _))
       ·
         push Not at hcb1_0
         have hcb1_n0 : c_b1 ∉ C0 := hcb1_0.1; have hs01_not : ¬ (C0.card + 2 <= e.d2 v0 - 4) := fun h => by have := hcb1_0.2; omega
         have h0ns : v0 ∈ e.S cL \/ v0 ∈ A cL := by
           by_contra h; push Not at h
           have h1 := hf0_sup h.1 h.2 c_b0 hcb0_0
           have h2 : (U v0 c_b0).card = e.avail v0 c_b0 := card_N2_sdiff_eq_avail e.L e.hlin v0 (e.S c_b0) (h0S c_b0 hcb0_0)
           rw [hcb0_eq, cpair h12] at h2; omega
         have h0nA : v0 ∉ A cL := fun h => hs01_not (by split_ifs at hf0_deg <;> omega)
         have h0SL : v0 ∈ e.S cL := h0ns.resolve_right h0nA
         have h2nSL : v2 ∉ e.S cL := fun h => branchB_no_edge_in_ScL e hcLw h02 h0SL h hL02
         by_cases hs22 : C2.card + 2 <= e.d2 v2 - 4
         ·
           by_cases hz2 : ∃ c2 ∈ C2, U v2 c2 = {v0, v1}
           · obtain ⟨c_b2, hcb2_2, hcb2_eq⟩ := hz2
             have h0_nSb2 : v0 ∉ e.S c_b2 := (msdp (hcb2_eq ▸ mis v0 {v1})).2
             have hne_12 : c_b1 ≠ c_b2 := fun h => hcb1_n2 (h ▸ hcb2_2)
             by_cases heq02 : c_b0 = c_b2
             · obtain ⟨c01, hc01_in⟩ := h01_ne
               have hc01_0 := (minp hc01_in).1; have hc01_1 := (minp hc01_in).2
               have hne1 : c01 ≠ c_b0 := fun h => h012 c01 hc01_0 hc01_1 (h ▸ heq02 ▸ hcb2_2)
               have hne2 : c01 ≠ c_b1 := fun h => hcb1_n0 (h ▸ hc01_0)
               obtain ⟨f2, f1, f0, i2, m2, i1, m1, i0, m0, d21, d20, d10⟩ :=
                 hall_three_seq3 ((C2.erase c_b0).erase c_b1) ((C1.erase c01).erase c_b1) ((C0.erase c01).erase c_b0)
                   (fun c h2 h1 h0 => h012 c (mme (mme h0)) (mme (mme h1)) (mme (mme h2)))
                   (fun c => U v2 c \ {v0, v1}) (fun c => U v1 c \ {v0, v2}) (fun c => U v0 c \ {v1, v2})
                   (fun c hc => by
                     have hb := hzero_big v2 v0 v1 h01 c_b2 (mfp hcb2_2).1 hcb2_eq c (mfp (mme (mme hc))).1 (heq02 ▸ (memp (mme hc)).1)
                     omega)
                   (fun ca ha _ _ _ => (by
                     have hb := hzero_big v2 v0 v1 h01 c_b2 (mfp hcb2_2).1 hcb2_eq ca (mfp (mme (mme ha))).1 (heq02 ▸ (memp (mme ha)).1)
                     have hcb0_2 : c_b0 ∈ C2 := heq02 ▸ hcb2_2; rw [eenm (fun h => hcb1_n2 (mme h)), ceom hcb0_2]; omega :
                     ((C2.erase c_b0).erase c_b1).card <= (U v2 ca \ {v0, v1}).card).trans (clc subset_union_left))
                   (fun c hc => by
                     have hb := hzero_big v1 v0 v2 h02 c_b1 (mfp hcb1_1).1 hcb1_eq c (mfp (mme (mme hc))).1 (memp hc).1
                     rw [ceom (memr ⟨hne2.symm, hcb1_1⟩), ceom hc01_1]; omega)
                   (fun c hc => by
                     have hb := hzero_big v0 v1 v2 h12 c_b0 (mfp hcb0_0).1 hcb0_eq c (mfp (mme (mme hc))).1 (memp hc).1
                     rw [ceom (memr ⟨hne1.symm, hcb0_0⟩), ceom hc01_0]; omega)
               exact mk_E3_3 e hrest A hAsub hAcap h01 h02 h12 hPeq h0_av2 h1_av2 h2_av2 hL01 hL02 hL12
                 c01 c_b0 c_b1 (mfp hc01_0).1 (mfp hcb0_0).1 (mfp hcb1_1).1 hne1 hne2 (heq02 ▸ hne_12.symm)
                 (h0S c01 hc01_0) (h1S c01 hc01_1) (h0S c_b0 hcb0_0) h2_nSb0 (h1S c_b1 hcb1_1) h2_nSb1
                 f0 f1 f2 i0 m0 i1 m1 i2 m2 (fun c h0 h1 => (d10 c h1 h0).symm) (fun c h0 h2 => (d20 c h2 h0).symm) (fun c h1 h2 => (d21 c h2 h1).symm)
             ·
               obtain ⟨f0, f1, f2, i0, m0, i1, m1, i2, m2, d01, d02, d12⟩ :=
                 hall_three_seq3 ((C0.erase c_b0).erase c_b2) ((C1.erase c_b0).erase c_b1) ((C2.erase c_b2).erase c_b1)
                   (fun c h0 h1 h2 => h012 c (mme (mme h0)) (mme (mme h1)) (mme (mme h2)))
                   (fun c => U v0 c \ {v1, v2}) (fun c => U v1 c \ {v0, v2}) (fun c => U v2 c \ {v0, v1})
                   (fun c hc => by
                     have hb := hzero_big v0 v1 v2 h12 c_b0 (mfp hcb0_0).1 hcb0_eq c (mfp (mme (mme hc))).1 (memp (mme hc)).1
                     have hle : ((C0.erase c_b0).erase c_b2).card <= C0.card - 1 := (clc (esub _ _)).trans (by rw [ceom hcb0_0])
                     have := cp_r ⟨c, hc⟩; omega)
                   (fun ca ha _ _ _ => (by
                     have hb := hzero_big v0 v1 v2 h12 c_b0 (mfp hcb0_0).1 hcb0_eq ca (mfp (mme (mme ha))).1 (memp (mme ha)).1
                     have hle : ((C0.erase c_b0).erase c_b2).card <= C0.card - 1 := (clc (esub _ _)).trans (by rw [ceom hcb0_0]); omega :
                     ((C0.erase c_b0).erase c_b2).card <= (U v0 ca \ {v1, v2}).card).trans (clc subset_union_left))
                   (fun c hc => by
                     have hb := hzero_big v1 v0 v2 h02 c_b1 (mfp hcb1_1).1 hcb1_eq c (mfp (mme (mme hc))).1 (memp hc).1
                     have hle : ((C1.erase c_b0).erase c_b1).card <= C1.card - 1 := by
                       by_cases h1 : c_b0 ∈ C1; rw [ceom (memr ⟨Ne.symm heq01, hcb1_1⟩), ceom h1]; omega; rw [eenm h1, ceom hcb1_1]
                     omega)
                   (fun c hc => by
                     have hb := hzero_big v2 v0 v1 h01 c_b2 (mfp hcb2_2).1 hcb2_eq c (mfp (mme (mme hc))).1 (memp (mme hc)).1
                     rw [eenm (fun h => hcb1_n2 (mme h)), ceom hcb2_2]; omega)
               exact mk_E3_3 e hrest A hAsub hAcap h01 h02 h12 hPeq h0_av2 h1_av2 h2_av2 hL01 hL02 hL12
                 c_b0 c_b2 c_b1 (mfp hcb0_0).1 (mfp hcb2_2).1 (mfp hcb1_1).1 heq02 heq01 hne_12.symm
                 (h0S c_b0 hcb0_0) h1_nSb0 h0_nSb2 (h2S c_b2 hcb2_2) (h1S c_b1 hcb1_1) h2_nSb1
                 f0 f1 f2 i0 m0 i1 m1 i2 m2 d01 d02 d12
           ·
             have hU2_1 := h1_of_nz h01 h2_av2 hz2
             by_cases hcb0_1 : c_b0 ∈ C1
             · obtain ⟨c02, hc02_in⟩ := h02_ne
               have hc02_0 := (minp hc02_in).1; have hc02_2 := (minp hc02_in).2
               have hne1 : c_b0 ≠ c02 := fun h => h012 c_b0 hcb0_0 hcb0_1 (h ▸ hc02_2)
               have hne3 : c02 ≠ c_b1 := fun h => hcb1_n0 (h ▸ hc02_0)
               obtain ⟨f2, f1, f0, i2, m2, i1, m1, i0, m0, d21, d20, d10⟩ :=
                 hall_three_seq3 ((C2.erase c02).erase c_b1) ((C1.erase c_b0).erase c_b1) ((C0.erase c_b0).erase c02)
                   (fun c h2 h1 h0 => h012 c (mme (mme h0)) (mme (mme h1)) (mme (mme h2)))
                   (fun c => U v2 c \ {v0, v1}) (fun c => U v1 c \ {v0, v2}) (fun c => U v0 c \ {v1, v2})
                   (fun c hc => hU2_1 c (mme (mme hc)))
                   (fun ca ha cb hb hne' => by
                     have := hpair_sub2 v2 v0 v1 ca cb (mfp (mme (mme ha))).1 (mfp (mme (mme hb))).1 hne'
                     rw [eenm (fun h => hcb1_n2 (mme h)), ceom hc02_2]; omega)
                   (fun c hc => by
                     have hb := hzero_big v1 v0 v2 h02 c_b1 (mfp hcb1_1).1 hcb1_eq c (mfp (mme (mme hc))).1 (memp hc).1
                     rw [ceom (memr ⟨Ne.symm heq01, hcb1_1⟩), ceom hcb0_1]; omega)
                   (fun c hc => by
                     have hb := hzero_big v0 v1 v2 h12 c_b0 (mfp hcb0_0).1 hcb0_eq c (mfp (mme (mme hc))).1 (memp (mme hc)).1
                     rw [ceom (memr ⟨hne1.symm, hc02_0⟩), ceom hcb0_0]; omega)
               exact mk_E3_3 e hrest A hAsub hAcap h01 h02 h12 hPeq h0_av2 h1_av2 h2_av2 hL01 hL02 hL12
                 c_b0 c02 c_b1 (mfp hcb0_0).1 (mfp hc02_0).1 (mfp hcb1_1).1 hne1 heq01 hne3
                 (h0S c_b0 hcb0_0) h1_nSb0 (h0S c02 hc02_0) (h2S c02 hc02_2) (h1S c_b1 hcb1_1) h2_nSb1
                 f0 f1 f2 i0 m0 i1 m1 i2 m2 (fun c h0 h1 => (d10 c h1 h0).symm) (fun c h0 h2 => (d20 c h2 h0).symm) (fun c h1 h2 => (d21 c h2 h1).symm)
             · obtain ⟨c01, hc01_in⟩ := h01_ne
               have hc01_0 := (minp hc01_in).1; have hc01_1 := (minp hc01_in).2
               have hne1 : c01 ≠ c_b0 := fun h => hcb0_1 (h ▸ hc01_1)
               have hne2 : c01 ≠ c_b1 := fun h => hcb1_n0 (h ▸ hc01_0)
               obtain ⟨f2, f1, f0, i2, m2, i1, m1, i0, m0, d21, d20, d10⟩ :=
                 hall_three_seq3 ((C2.erase c_b0).erase c_b1) ((C1.erase c01).erase c_b1) ((C0.erase c01).erase c_b0)
                   (fun c h2 h1 h0 => h012 c (mme (mme h0)) (mme (mme h1)) (mme (mme h2)))
                   (fun c => U v2 c \ {v0, v1}) (fun c => U v1 c \ {v0, v2}) (fun c => U v0 c \ {v1, v2})
                   (fun c hc => hU2_1 c (mme (mme hc)))
                   (fun ca ha cb hb hne' => by
                     have := hpair_sub2 v2 v0 v1 ca cb (mfp (mme (mme ha))).1 (mfp (mme (mme hb))).1 hne'
                     have hle : ((C2.erase c_b0).erase c_b1).card <= C2.card := (clc (esub _ _)).trans (clc (esub _ _)); omega)
                   (fun c hc => by
                     have hb := hzero_big v1 v0 v2 h02 c_b1 (mfp hcb1_1).1 hcb1_eq c (mfp (mme (mme hc))).1 (memp hc).1
                     rw [ceom (memr ⟨hne2.symm, hcb1_1⟩), ceom hc01_1]; omega)
                   (fun c hc => by
                     have hb := hzero_big v0 v1 v2 h12 c_b0 (mfp hcb0_0).1 hcb0_eq c (mfp (mme (mme hc))).1 (memp hc).1
                     rw [ceom (memr ⟨hne1.symm, hcb0_0⟩), ceom hc01_0]; omega)
               exact mk_E3_3 e hrest A hAsub hAcap h01 h02 h12 hPeq h0_av2 h1_av2 h2_av2 hL01 hL02 hL12
                 c01 c_b0 c_b1 (mfp hc01_0).1 (mfp hcb0_0).1 (mfp hcb1_1).1 hne1 hne2 heq01
                 (h0S c01 hc01_0) (h1S c01 hc01_1) (h0S c_b0 hcb0_0) h2_nSb0 (h1S c_b1 hcb1_1) h2_nSb1
                 f0 f1 f2 i0 m0 i1 m1 i2 m2 (fun c h0 h1 => (d10 c h1 h0).symm) (fun c h0 h2 => (d20 c h2 h0).symm) (fun c h1 h2 => (d21 c h2 h1).symm)
         ·
           have h2nA : v2 ∉ A cL := fun h => hs22 (by split_ifs at hf2_deg <;> omega)
           have h0nT : v0 ∉ T := fun h => hs01_not (by split_ifs at hf0_deg <;> omega)
           have h2nT : v2 ∉ T := fun h => hs22 (by split_ifs at hf2_deg <;> omega)
           have hs13 : C1.card + 3 <= e.d2 v1 - 4 := (hs0_eq1_extra hs01_not).resolve_left hs22
           have ⟨hd09, hd19, hd29⟩ : e.d2 v0 = 9 /\ e.d2 v1 = 9 /\ e.d2 v2 = 9 := by
             rcases hT_spec with ⟨_, _, hall9⟩ | ⟨y2, hy2P, hsy2, hTeq, _, _⟩
             · exact ⟨hall9 hP3 v0 h0P, hall9 hP3 v1 h1P, hall9 hP3 v2 h2P⟩
             · have hsP : e.s ∈ ({v0, v1, v2} : (Finset (Fin 13))) := hPeq ▸ hTP hsT
               have hyP : y2 ∈ ({v0, v1, v2} : (Finset (Fin 13))) := hPeq ▸ hy2P
               have hyT : y2 ∈ T := hTeq ▸ mim (mss _)
               have hs1 : e.s = v1 := by
                 rcases mimp hsP with h | h; exact absurd (h ▸ hsT) h0nT
                 rcases mimp h with h' | h'; exact h'; exact absurd (msmp h' ▸ hsT) h2nT
               have hy1 : y2 = v1 := by
                 rcases mimp hyP with h | h; exact absurd (h ▸ hyT) h0nT
                 rcases mimp h with h' | h'; exact h'; exact absurd (msmp h' ▸ hyT) h2nT
               exact absurd (hs1.trans hy1.symm) hsy2
           have hC1_2 : C1.card = 2 := by omega
           have hC2_4 : C2.card = 4 := by rw [if_neg h2nA, if_neg h2nT, hd29] at hf2_deg; omega
           have hR6 : R.card = 6 := by rw [ceom (mem_univ cL), cuniv, cfin]
           have hC12_eq : C1 ∪ C2 = R := eoscl (usub (fsub _ _) (fsub _ _))
             (by rw [cuod (disjoint_iff_inter_eq_empty.mpr h12_emp), hC1_2, hC2_4, hR6])
           have hcb0_in : c_b0 ∈ C1 \/ c_b0 ∈ C2 := mump (hC12_eq.symm ▸ (mfp hcb0_0).1)
           rcases hcb0_in with hcb0_1 | hcb0_2
           ·
             obtain ⟨c02, hc02_in⟩ := h02_ne
             have hc02_0 := (minp hc02_in).1; have hc02_2 := (minp hc02_in).2
             have hne1 : c_b0 ≠ c02 := fun h => h012 c_b0 hcb0_0 hcb0_1 (h ▸ hc02_2)
             have hne3 : c02 ≠ c_b1 := fun h => hcb1_n0 (h ▸ hc02_0)
             have hC1_emp : (C1.erase c_b0).erase c_b1 = ∅ := card_eq_zero.mp (by rw [ceom (memr ⟨Ne.symm heq01, hcb1_1⟩), ceom hcb0_1, hC1_2])
             have h2_big : ∀ c ∈ (C2.erase c02).erase c_b1, ((C2.erase c02).erase c_b1).card <= (U v2 c \ {v0, v1}).card := fun c hc => by
               have hc2 := mme (mme hc)
               have hsup := hf2_sup h2nSL h2nA c hc2
               have hcard : (U v2 c).card = e.avail v2 c := card_N2_sdiff_eq_avail e.L e.hlin v2 (e.S c) (h2S c hc2)
               have := csdi (U v2 c) ({v0, v1} : (Finset (Fin 13)))
               have := clc (inter_subset_right : U v2 c ∩ ({v0, v1} : (Finset (Fin 13))) ⊆ ({v0, v1} : (Finset (Fin 13)))); rw [cpair h01] at this
               rw [eenm (fun h => hcb1_n2 (mme h)), ceom hc02_2, hC2_4, hd29] at *; omega
             obtain ⟨f2, f1, f0, i2, m2, i1, m1, i0, m0, d21, d20, d10⟩ :=
               hall_three_seq3 ((C2.erase c02).erase c_b1) ((C1.erase c_b0).erase c_b1) ((C0.erase c_b0).erase c02)
                 (fun c h2 h1 h0 => h012 c (mme (mme h0)) (mme (mme h1)) (mme (mme h2)))
                 (fun c => U v2 c \ {v0, v1}) (fun c => U v1 c \ {v0, v2}) (fun c => U v0 c \ {v1, v2})
                 (fun c hc => by have := h2_big c hc; have := cp_r ⟨c, hc⟩; omega)
                 (fun ca ha _ _ _ => (h2_big ca ha).trans (clc subset_union_left))
                 (fun c hc => absurd (hC1_emp ▸ hc) (nme _))
                 (fun c hc => by
                   have hb := hzero_big v0 v1 v2 h12 c_b0 (mfp hcb0_0).1 hcb0_eq c (mfp (mme (mme hc))).1 (memp (mme hc)).1
                   rw [ceom (memr ⟨hne1.symm, hc02_0⟩), ceom hcb0_0]; omega)
             exact mk_E3_3 e hrest A hAsub hAcap h01 h02 h12 hPeq h0_av2 h1_av2 h2_av2 hL01 hL02 hL12
               c_b0 c02 c_b1 (mfp hcb0_0).1 (mfp hc02_0).1 (mfp hcb1_1).1 hne1 heq01 hne3
               (h0S c_b0 hcb0_0) h1_nSb0 (h0S c02 hc02_0) (h2S c02 hc02_2) (h1S c_b1 hcb1_1) h2_nSb1
               f0 f1 f2 i0 m0 i1 m1 i2 m2 (fun c h0 h1 => (d10 c h1 h0).symm) (fun c h0 h2 => (d20 c h2 h0).symm) (fun c h1 h2 => (d21 c h2 h1).symm)
           ·
             obtain ⟨f0, f2, f1, i0, m0, i2, m2, i1, m1, d02, d01, d21⟩ :=
               hall_three_seq3 ((C0.erase c_b1).erase c_b0) (C2.erase c_b0) (C1.erase c_b1)
                 (fun c h0 h2 h1 => h012 c (mme (mme h0)) (mme h1) (mme h2))
                 (fun c => U v0 c \ {v1, v2}) (fun c => U v2 c \ {v0}) (fun c => U v1 c \ {v0, v2})
                 (fun c hc => by
                   have hb := hzero_big v0 v1 v2 h12 c_b0 (mfp hcb0_0).1 hcb0_eq c (mfp (mme (mme hc))).1 (memp hc).1
                   have := cp_r ⟨c, hc⟩; rw [eenm hcb1_n0, ceom hcb0_0] at *; omega)
                 (fun ca ha _ _ _ => (by
                   have hb := hzero_big v0 v1 v2 h12 c_b0 (mfp hcb0_0).1 hcb0_eq ca (mfp (mme (mme ha))).1 (memp ha).1
                   rw [eenm hcb1_n0, ceom hcb0_0]; omega :
                   ((C0.erase c_b1).erase c_b0).card <= (U v0 ca \ {v1, v2}).card).trans (clc subset_union_left))
                 (fun c hc => by
                   have hc2 := mme hc
                   have hsup := hf2_sup h2nSL h2nA c hc2
                   have hcard : (U v2 c).card = e.avail v2 c := card_N2_sdiff_eq_avail e.L e.hlin v2 (e.S c) (h2S c hc2)
                   have := csdi (U v2 c) {v0}
                   have := clc (inter_subset_right : U v2 c ∩ {v0} ⊆ {v0}); rw [csing] at this
                   rw [ceom hcb0_2, hC2_4, hd29] at *; omega)
                 hC1_big
             exact mk_E3_2 e hrest A hAsub hAcap h01 h02 h12 hPeq h0_av2 h1_av2 h2_av2 hL01 hL02
               c_b1 c_b0 (mfp hcb1_1).1 (mfp hcb0_0).1 (Ne.symm heq01) hcb1_n2 h0_nSb1 (h1S c_b1 hcb1_1) (h0S c_b0 hcb0_0) (h2S c_b0 hcb0_2)
               f0 f1 f2 i0 m0 i1 m1 i2 m2 d01 d02
               (fun c h1 h2 => absurd (minr ⟨mme h1, mme h2⟩) (by rw [h12_emp]; exact nme _))
   ·
     have hU0_1 := h1_of_nz h12 h0_av2 hz0
     by_cases hcb1_0 : c_b1 ∈ C0 \/ C0.card + 2 <= e.d2 v0 - 4
     ·
       have hpick02 : ∃ c02 ∈ C0 ∩ C2, ∀ c ∈ ((C0.erase c_b1).erase c02) ∩ (C2.erase c02),
           2 <= (U v0 c \ {v1, v2}).card \/ 2 <= (U v2 c \ {v0}).card := by
         by_cases h82 : 8 <= e.d2 v2
         · by_cases hs : ∃ c ∈ C0 ∩ C2, (U v2 c \ {v0}).card <= 1
           · obtain ⟨c, hc, hlt⟩ := hs; refine ⟨c, hc, fun k hk => Or.inr ?_⟩
             have hne : c ≠ k := (memp (minp hk).2).1.symm
             have hu := hpair_sub1 v2 v0 c k (mfp (minp hc).2).1 (mfp (mme (minp hk).2)).1 hne
             have := cul (U v2 c \ {v0}) (U v2 k \ {v0}); omega
           · push Not at hs; obtain ⟨c, hc⟩ := h02_ne
             exact ⟨c, hc, fun k hk => Or.inr (hs k (minr ⟨mme (mme (minp hk).1), mme (minp hk).2⟩))⟩
         ·
           by_cases h90 : 9 <= e.d2 v0
           · by_cases hs : ∃ c ∈ C0 ∩ C2, (U v0 c \ {v1, v2}).card <= 1
             · obtain ⟨c, hc, hlt⟩ := hs; refine ⟨c, hc, fun k hk => Or.inl ?_⟩
               have hne : c ≠ k := (memp (minp hk).2).1.symm
               have hu := hpair_sub2 v0 v1 v2 c k (mfp (minp hc).1).1 (mfp (mme (mme (minp hk).1))).1 hne
               have := cul (U v0 c \ {v1, v2}) (U v0 k \ {v1, v2}); omega
             · push Not at hs; obtain ⟨c, hc⟩ := h02_ne
               exact ⟨c, hc, fun k hk => Or.inl (hs k (minr ⟨mme (mme (minp hk).1), mme (minp hk).2⟩))⟩
           ·
             obtain ⟨c01, hc01⟩ := h01_ne; obtain ⟨c, hc⟩ := h02_ne
             have hd2_7 : e.d2 v2 = 7 := by omega
             have h2nT : v2 ∉ T := fun h => by simp only [h, hd2_7, ↓reduceIte] at hf2_deg; split_ifs at hf2_deg <;> omega
             have h0T : v0 ∈ T := by
               rcases hT_spec with ⟨_, _, hall9⟩ | ⟨y2, hy2P, hsy2, hTeq, _, _⟩
               · have := hall9 hP3 v2 h2P; omega
               · have hsP : e.s ∈ ({v0, v1, v2} : (Finset (Fin 13))) := hPeq ▸ hTP hsT
                 have hyP : y2 ∈ ({v0, v1, v2} : (Finset (Fin 13))) := hPeq ▸ hy2P
                 have hyT : y2 ∈ T := hTeq ▸ mim (mss _)
                 rcases mimp hsP with h1 | h1 <;> rcases mimp hyP with h2 | h2
                 · exact h1 ▸ hsT
                 · exact h1 ▸ hsT
                 · exact h2 ▸ hyT
                 · rcases mimp h1 with h1' | h1' <;> rcases mimp h2 with h2' | h2'
                   · exact absurd (h1'.trans h2'.symm) hsy2
                   · exact absurd (msmp h2' ▸ hyT) h2nT
                   · exact absurd (msmp h1' ▸ hsT) h2nT
                   · exact absurd ((msmp h1').trans (msmp h2').symm) hsy2
             have hC0_2 : C0.card = 2 := by simp only [h0T, ↓reduceIte] at hf0_deg; split_ifs at hf0_deg <;> omega
             have hne012 : c01 ≠ c := fun h => h012 c01 (minp hc01).1 (minp hc01).2 (h ▸ (minp hc).2)
             have hC0_eq : C0 = {c01, c} := (eoscl (isub (minp hc01).1 (ssir (minp hc).1)) (by rw [cpair hne012]; omega)).symm
             refine ⟨c, hc, fun k hk => False.elim ?_⟩
             have hk0 : k ∈ C0 := mme (mme (minp hk).1)
             have hk2 : k ∈ C2 := mme (minp hk).2
             rw [hC0_eq] at hk0
             rcases mimp hk0 with h1 | h1
             · exact h012 c01 (minp hc01).1 (minp hc01).2 (h1 ▸ hk2)
             · exact (memp (minp hk).2).1 (msmp h1)
       obtain ⟨c02, hc02_in, hno02⟩ := hpick02
       have hc02_0 := (minp hc02_in).1; have hc02_2 := (minp hc02_in).2
       have hne : c_b1 ≠ c02 := fun h => hcb1_n2 (h ▸ hc02_2)
       obtain ⟨f0, f2, i0, m0, i2, m2, d02⟩ :=
         hall_two_general ((C0.erase c_b1).erase c02) (C2.erase c02) (fun c => U v0 c \ {v1, v2}) (fun c => U v2 c \ {v0})
           (fun c hc => hU0_1 c (mme (mme hc)))
           (fun ca ha cb hb hne' => by
             have := hpair_sub2 v0 v1 v2 ca cb (mfp (mme (mme ha))).1 (mfp (mme (mme hb))).1 hne'
             rcases hcb1_0 with h1 | hs02
             · rw [ceom (memr ⟨hne.symm, hc02_0⟩), ceom h1]; omega
             · have hle : ((C0.erase c_b1).erase c02).card <= C0.card - 1 := by
                 by_cases h1 : c_b1 ∈ C0; rw [ceom (memr ⟨hne.symm, hc02_0⟩), ceom h1]; omega
                 rw [eenm h1, ceom hc02_0]
               omega)
           (fun c hc => hcard_sub1 h2_av2 v0 c (mme hc))
           (fun ca ha cb hb hne' => by have := hpair_sub1 v2 v0 ca cb (mfp (mme ha)).1 (mfp (mme hb)).1 hne'; rw [ceom hc02_2]; omega)
           (fun c hc ⟨hEq, h1⟩ => by rcases hno02 c hc with h | h; omega; rw [hEq] at h1; omega)
       obtain ⟨f1, i1, m1, d01, _⟩ :=
         hall_three_seq_last ((C0.erase c_b1).erase c02) (C2.erase c02) (C1.erase c_b1)
           (fun c h0 h2 h1 => h012 c (mme (mme h0)) (mme h1) (mme h2))
           f0 f2 (fun c => U v1 c \ {v0, v2}) hC1_big
       exact mk_E3_2 e hrest A hAsub hAcap h01 h02 h12 hPeq h0_av2 h1_av2 h2_av2 hL01 hL02
         c_b1 c02 (mfp hcb1_1).1 (mfp hc02_0).1 hne hcb1_n2 h0_nSb1 (h1S c_b1 hcb1_1) (h0S c02 hc02_0) (h2S c02 hc02_2)
         f0 f1 f2 i0 m0 i1 m1 i2 m2 d01 d02
         (fun c h1 h2 => absurd (minr ⟨mme h1, mme h2⟩) (by rw [h12_emp]; exact nme _))
     ·
       push Not at hcb1_0
       have hcb1_n0 : c_b1 ∉ C0 := hcb1_0.1; have hs01_not : ¬ (C0.card + 2 <= e.d2 v0 - 4) := fun h => by have := hcb1_0.2; omega
       by_cases hs22 : C2.card + 2 <= e.d2 v2 - 4
       ·
         obtain ⟨c01, hc01_in⟩ := h01_ne
         have hc01_0 := (minp hc01_in).1; have hc01_1 := (minp hc01_in).2
         have hne_01_b1 : c01 ≠ c_b1 := fun h => hcb1_n0 (h ▸ hc01_0)
         by_cases hz2 : ∃ c2 ∈ C2, U v2 c2 = {v0, v1}
         · obtain ⟨c_b2, hcb2_2, hcb2_eq⟩ := hz2
           have h0_nSb2 : v0 ∉ e.S c_b2 := (msdp (hcb2_eq ▸ mis v0 {v1})).2
           have hne1 : c01 ≠ c_b2 := fun h => h012 c01 hc01_0 hc01_1 (h ▸ hcb2_2)
           have hne3 : c_b2 ≠ c_b1 := fun h => hcb1_n2 (h ▸ hcb2_2)
           obtain ⟨f0, f1, f2, i0, m0, i1, m1, i2, m2, d01, d02, d12⟩ :=
             hall_three_seq3 ((C0.erase c01).erase c_b2) ((C1.erase c01).erase c_b1) ((C2.erase c_b2).erase c_b1)
               (fun c h0 h1 h2 => h012 c (mme (mme h0)) (mme (mme h1)) (mme (mme h2)))
               (fun c => U v0 c \ {v1, v2}) (fun c => U v1 c \ {v0, v2}) (fun c => U v2 c \ {v0, v1})
               (fun c hc => hU0_1 c (mme (mme hc)))
               (fun ca ha cb hb hne' => by
                 have := hpair_sub2 v0 v1 v2 ca cb (mfp (mme (mme ha))).1 (mfp (mme (mme hb))).1 hne'
                 have hle : ((C0.erase c01).erase c_b2).card <= C0.card - 1 := (clc (esub _ _)).trans (by rw [ceom hc01_0]); omega)
               (fun c hc => by
                 have hb := hzero_big v1 v0 v2 h02 c_b1 (mfp hcb1_1).1 hcb1_eq c (mfp (mme (mme hc))).1 (memp hc).1
                 rw [ceom (memr ⟨hne_01_b1.symm, hcb1_1⟩), ceom hc01_1]; omega)
               (fun c hc => by
                 have hb := hzero_big v2 v0 v1 h01 c_b2 (mfp hcb2_2).1 hcb2_eq c (mfp (mme (mme hc))).1 (memp (mme hc)).1
                 rw [eenm (fun h => hcb1_n2 (mme h)), ceom hcb2_2]; omega)
           exact mk_E3_3 e hrest A hAsub hAcap h01 h02 h12 hPeq h0_av2 h1_av2 h2_av2 hL01 hL02 hL12
             c01 c_b2 c_b1 (mfp hc01_0).1 (mfp hcb2_2).1 (mfp hcb1_1).1 hne1 hne_01_b1 hne3
             (h0S c01 hc01_0) (h1S c01 hc01_1) h0_nSb2 (h2S c_b2 hcb2_2) (h1S c_b1 hcb1_1) h2_nSb1
             f0 f1 f2 i0 m0 i1 m1 i2 m2 d01 d02 d12
         ·
           have hU2_1 := h1_of_nz h01 h2_av2 hz2
           obtain ⟨c02, hc02_in, hno02⟩ : ∃ c02 ∈ C0 ∩ C2, ∀ c ∈ ((C0.erase c01).erase c02) ∩ ((C2.erase c02).erase c_b1),
               2 <= (U v0 c \ {v1, v2}).card \/ 2 <= (U v2 c \ {v0, v1}).card := by
             by_cases h90 : 9 <= e.d2 v0
             · by_cases hs : ∃ c ∈ C0 ∩ C2, (U v0 c \ {v1, v2}).card <= 1
               · obtain ⟨c, hc, hlt⟩ := hs; refine ⟨c, hc, fun k hk => Or.inl ?_⟩
                 have hne : c ≠ k := (memp (minp hk).1).1.symm
                 have hu := hpair_sub2 v0 v1 v2 c k (mfp (minp hc).1).1 (mfp (mme (mme (minp hk).1))).1 hne
                 have := cul (U v0 c \ {v1, v2}) (U v0 k \ {v1, v2}); omega
               · push Not at hs; obtain ⟨c, hc⟩ := h02_ne
                 exact ⟨c, hc, fun k hk => Or.inl (hs k (minr ⟨mme (mme (minp hk).1), mme (mme (minp hk).2)⟩))⟩
             · by_cases h92 : 9 <= e.d2 v2
               · by_cases hs : ∃ c ∈ C0 ∩ C2, (U v2 c \ {v0, v1}).card <= 1
                 · obtain ⟨c, hc, hlt⟩ := hs; refine ⟨c, hc, fun k hk => Or.inr ?_⟩
                   have hne : c ≠ k := (memp (minp hk).1).1.symm
                   have hu := hpair_sub2 v2 v0 v1 c k (mfp (minp hc).2).1 (mfp (mme (mme (minp hk).2))).1 hne
                   have := cul (U v2 c \ {v0, v1}) (U v2 k \ {v0, v1}); omega
                 · push Not at hs; obtain ⟨c, hc⟩ := h02_ne
                   exact ⟨c, hc, fun k hk => Or.inr (hs k (minr ⟨mme (mme (minp hk).1), mme (mme (minp hk).2)⟩))⟩
               ·
                 obtain ⟨c, hc⟩ := h02_ne; refine ⟨c, hc, fun k hk => ?_⟩
                 have hne01_c : c01 ≠ c := fun h => h012 c01 hc01_0 hc01_1 (h ▸ (minp hc).2)
                 have h0pos : 1 <= ((C0.erase c01).erase c).card := cp_r ⟨k, (minp hk).1⟩
                 rw [ceom (memr ⟨hne01_c.symm, (minp hc).1⟩), ceom hc01_0] at h0pos
                 have h0nA : v0 ∉ A cL := fun h => hs01_not (by split_ifs at hf0_deg <;> omega)
                 have h80 : e.d2 v0 = 8 := by split_ifs at hf0_deg <;> omega
                 have h82 : e.d2 v2 = 8 := by omega
                 have h2nA : v2 ∉ A cL := by
                   by_contra h2A
                   have hC2_le1 : C2.card <= 2 := by split_ifs at hf2_deg <;> omega
                   have h0nT : v0 ∉ T := fun h => hs01_not (by split_ifs at hf0_deg <;> omega)
                   have h2T : v2 ∈ T := by
                     rcases hT_spec with ⟨_, _, hall9⟩ | ⟨y2, hy2P, hsy2, hTeq, _, _⟩; have := hall9 hP3 v0 h0P; omega
                     have hsP : e.s ∈ ({v0, v1, v2} : (Finset (Fin 13))) := hPeq ▸ hTP hsT
                     have hyP : y2 ∈ ({v0, v1, v2} : (Finset (Fin 13))) := hPeq ▸ hy2P
                     have hyT : y2 ∈ T := hTeq ▸ mim (mss _)
                     rcases mimp hsP with h1 | h1 <;> rcases mimp hyP with h2 | h2
                     · exact absurd (h1 ▸ hsT) h0nT
                     · exact absurd (h1 ▸ hsT) h0nT
                     · exact absurd (h2 ▸ hyT) h0nT
                     · rcases mimp h1 with h1' | h1' <;> rcases mimp h2 with h2' | h2'
                       · exact absurd (h1'.trans h2'.symm) hsy2
                       · exact msmp h2' ▸ hyT
                       · exact msmp h1' ▸ hsT
                       · exact absurd ((msmp h1').trans (msmp h2').symm) hsy2
                   rw [if_pos h2A, if_pos h2T, h82] at hf2_deg; omega
                 by_cases h0SL : v0 ∈ e.S cL
                 · right
                   have h2nSL : v2 ∉ e.S cL := fun h => branchB_no_edge_in_ScL e hcLw h02 h0SL h hL02
                   have hk2 := mme (mme (minp hk).2)
                   have hsup := hf2_sup h2nSL h2nA k hk2
                   have hcard : (U v2 k).card = e.avail v2 k := card_N2_sdiff_eq_avail e.L e.hlin v2 (e.S k) (h2S k hk2)
                   have := csdi (U v2 k) ({v0, v1} : (Finset (Fin 13)))
                   have := clc (inter_subset_right : U v2 k ∩ ({v0, v1} : (Finset (Fin 13))) ⊆ ({v0, v1} : (Finset (Fin 13)))); rw [cpair h01] at this; omega
                 · left
                   have hk0 := mme (mme (minp hk).1)
                   have hsup := hf0_sup h0SL h0nA k hk0
                   have hcard : (U v0 k).card = e.avail v0 k := card_N2_sdiff_eq_avail e.L e.hlin v0 (e.S k) (h0S k hk0)
                   have := csdi (U v0 k) ({v1, v2} : (Finset (Fin 13)))
                   have := clc (inter_subset_right : U v0 k ∩ ({v1, v2} : (Finset (Fin 13))) ⊆ ({v1, v2} : (Finset (Fin 13)))); rw [cpair h12] at this; omega
           have hc02_0 := (minp hc02_in).1; have hc02_2 := (minp hc02_in).2
           have hne1 : c01 ≠ c02 := fun h => h012 c01 hc01_0 hc01_1 (h ▸ hc02_2)
           have hne3 : c02 ≠ c_b1 := fun h => hcb1_n0 (h ▸ hc02_0)
           obtain ⟨f0, f2, i0, m0, i2, m2, d02⟩ :=
             hall_two_general ((C0.erase c01).erase c02) ((C2.erase c02).erase c_b1)
               (fun c => U v0 c \ {v1, v2}) (fun c => U v2 c \ {v0, v1})
               (fun c hc => hU0_1 c (mme (mme hc)))
               (fun ca ha cb hb hne' => by
                 have := hpair_sub2 v0 v1 v2 ca cb (mfp (mme (mme ha))).1 (mfp (mme (mme hb))).1 hne'
                 rw [ceom (memr ⟨hne1.symm, hc02_0⟩), ceom hc01_0]; omega)
               (fun c hc => hU2_1 c (mme (mme hc)))
               (fun ca ha cb hb hne' => by
                 have := hpair_sub2 v2 v0 v1 ca cb (mfp (mme (mme ha))).1 (mfp (mme (mme hb))).1 hne'
                 rw [eenm (fun h => hcb1_n2 (mme h)), ceom hc02_2]; omega)
               (fun c hc ⟨hEq, h1⟩ => by rcases hno02 c hc with h | h; omega; rw [hEq] at h1; omega)
           obtain ⟨f1, i1, m1, d01, d21⟩ :=
             hall_three_seq_last ((C0.erase c01).erase c02) ((C2.erase c02).erase c_b1) ((C1.erase c01).erase c_b1)
               (fun c h0 h2 h1 => h012 c (mme (mme h0)) (mme (mme h1)) (mme (mme h2)))
               f0 f2 (fun c => U v1 c \ {v0, v2})
               (fun c hc => by
                 have hb := hzero_big v1 v0 v2 h02 c_b1 (mfp hcb1_1).1 hcb1_eq c (mfp (mme (mme hc))).1 (memp hc).1
                 rw [ceom (memr ⟨hne_01_b1.symm, hcb1_1⟩), ceom hc01_1]; omega)
           exact mk_E3_3 e hrest A hAsub hAcap h01 h02 h12 hPeq h0_av2 h1_av2 h2_av2 hL01 hL02 hL12
             c01 c02 c_b1 (mfp hc01_0).1 (mfp hc02_0).1 (mfp hcb1_1).1 hne1 hne_01_b1 hne3
             (h0S c01 hc01_0) (h1S c01 hc01_1) (h0S c02 hc02_0) (h2S c02 hc02_2) (h1S c_b1 hcb1_1) h2_nSb1
             f0 f1 f2 i0 m0 i1 m1 i2 m2 d01 d02 (fun c h1 h2 => (d21 c h2 h1).symm)
       ·
         have hs13 : C1.card + 3 <= e.d2 v1 - 4 := (hs0_eq1_extra hs01_not).resolve_left hs22
         have h0nT : v0 ∉ T := fun h => hs01_not (by split_ifs at hf0_deg <;> omega)
         have h2nT : v2 ∉ T := fun h => hs22 (by split_ifs at hf2_deg <;> omega)
         have h0nA : v0 ∉ A cL := fun h => hs01_not (by split_ifs at hf0_deg <;> omega)
         have h2nA : v2 ∉ A cL := fun h => hs22 (by split_ifs at hf2_deg <;> omega)
         have ⟨hd09, hd19, hd29⟩ : e.d2 v0 = 9 /\ e.d2 v1 = 9 /\ e.d2 v2 = 9 := by
           rcases hT_spec with ⟨_, _, hall9⟩ | ⟨y2, hy2P, hsy2, hTeq, _, _⟩
           · exact ⟨hall9 hP3 v0 h0P, hall9 hP3 v1 h1P, hall9 hP3 v2 h2P⟩
           · have hsP : e.s ∈ ({v0, v1, v2} : (Finset (Fin 13))) := hPeq ▸ hTP hsT
             have hyP : y2 ∈ ({v0, v1, v2} : (Finset (Fin 13))) := hPeq ▸ hy2P
             have hyT : y2 ∈ T := hTeq ▸ mim (mss _)
             have hs1 : e.s = v1 := by
               rcases mimp hsP with h | h; exact absurd (h ▸ hsT) h0nT
               rcases mimp h with h' | h'; exact h'; exact absurd (msmp h' ▸ hsT) h2nT
             have hy1 : y2 = v1 := by
               rcases mimp hyP with h | h; exact absurd (h ▸ hyT) h0nT
               rcases mimp h with h' | h'; exact h'; exact absurd (msmp h' ▸ hyT) h2nT
             exact absurd (hs1.trans hy1.symm) hsy2
         have hC0_4 : C0.card = 4 := by rw [if_neg h0nA, if_neg h0nT, hd09] at hf0_deg; omega
         have hC2_4 : C2.card = 4 := by rw [if_neg h2nA, if_neg h2nT, hd29] at hf2_deg; omega
         obtain ⟨c02, hc02_in, hU2_sh2⟩ : ∃ c02 ∈ C0 ∩ C2,
             ∀ k ∈ ((C0.erase c_b1).erase c02) ∩ (C2.erase c02), 2 <= (U v2 k \ {v0}).card := by
           by_cases hs : ∃ c ∈ C0 ∩ C2, (U v2 c \ {v0}).card <= 1
           · obtain ⟨c, hc, hlt⟩ := hs; refine ⟨c, hc, fun k hk => ?_⟩
             have hu := hpair_sub1 v2 v0 c k (mfp (minp hc).2).1 (mfp (mme (minp hk).2)).1 (memp (minp hk).2).1.symm
             have := cul (U v2 c \ {v0}) (U v2 k \ {v0}); omega
           · push Not at hs; obtain ⟨c, hc⟩ := h02_ne
             exact ⟨c, hc, fun k hk => hs k (minr ⟨mme (mme (minp hk).1), mme (minp hk).2⟩)⟩
         have hc02_0 := (minp hc02_in).1; have hc02_2 := (minp hc02_in).2
         have hne : c_b1 ≠ c02 := fun h => hcb1_n2 (h ▸ hc02_2)
         have hnot_sub : ∃ c_out ∈ C2.erase c02, c_out ∉ (C0.erase c_b1).erase c02 := by
           by_contra hall; push Not at hall
           have hsub : C2.erase c02 ⊆ (C0.erase c_b1).erase c02 := hall
           have hEq : C2.erase c02 = (C0.erase c_b1).erase c02 :=
             eoscl hsub (by rw [eenm hcb1_n0, ceom hc02_0, ceom hc02_2, hC0_4, hC2_4])
           obtain ⟨c01, hc01_in⟩ := h01_ne
           have hc01_in' : c01 ∈ (C0.erase c_b1).erase c02 :=
             memr ⟨fun h => h012 c01 (minp hc01_in).1 (minp hc01_in).2 (h ▸ hc02_2),
               memr ⟨fun h => hcb1_n0 (h ▸ (minp hc01_in).1), (minp hc01_in).1⟩⟩
           rw [← hEq] at hc01_in'
           exact h012 c01 (minp hc01_in).1 (minp hc01_in).2 (mme hc01_in')
         obtain ⟨f0, f2, i0, m0, i2, m2, d02⟩ :=
           hall_two_slack01_not_sub ((C0.erase c_b1).erase c02) (C2.erase c02) (by rw [ceom hc02_2, hC2_4]; omega) hnot_sub
             (fun c => U v0 c \ {v1, v2}) (fun c => U v2 c \ {v0})
             (fun c hc => hU0_1 c (mme (mme hc)))
             (fun ca ha cb hb hne' => by
               have := hpair_sub2 v0 v1 v2 ca cb (mfp (mme (mme ha))).1 (mfp (mme (mme hb))).1 hne'
               rw [eenm hcb1_n0, ceom hc02_0, hC0_4, hd09] at *; omega)
             (fun c hc => hcard_sub1 h2_av2 v0 c (mme hc))
             hU2_sh2
             (fun ca ha cb hb hne' => by
               have := hpair_sub1 v2 v0 ca cb (mfp (mme ha)).1 (mfp (mme hb)).1 hne'
               rw [ceom hc02_2, hC2_4, hd29] at *; omega)
         obtain ⟨f1, i1, m1, d01, _⟩ :=
           hall_three_seq_last ((C0.erase c_b1).erase c02) (C2.erase c02) (C1.erase c_b1)
             (fun c h0 h2 h1 => h012 c (mme (mme h0)) (mme h1) (mme h2))
             f0 f2 (fun c => U v1 c \ {v0, v2}) hC1_big
         exact mk_E3_2 e hrest A hAsub hAcap h01 h02 h12 hPeq h0_av2 h1_av2 h2_av2 hL01 hL02
           c_b1 c02 (mfp hcb1_1).1 (mfp hc02_0).1 hne hcb1_n2 h0_nSb1 (h1S c_b1 hcb1_1) (h0S c02 hc02_0) (h2S c02 hc02_2)
           f0 f1 f2 i0 m0 i1 m1 i2 m2 d01 d02
           (fun c h1 h2 => absurd (minr ⟨mme h1, mme h2⟩) (by rw [h12_emp]; exact nme _))
 ·
   have hU1_1 := h1_of_nz h02 h1_av2 hz1
   by_cases hz0 : ∃ c0 ∈ C0, U v0 c0 = {v1, v2}
   ·
     obtain ⟨c_b0, hcb0_0, hcb0_eq⟩ := hz0
     have h1_nSb0 : v1 ∉ e.S c_b0 := (msdp (hcb0_eq ▸ mis v1 {v2})).2
     have h2_nSb0 : v2 ∉ e.S c_b0 := (msdp (hcb0_eq ▸ mim (mss v2))).2
     have hdo_b0 : ∀ (c01 c02 : Fin 7), c01 ∈ C0 -> c02 ∈ C0 -> c01 ≠ c02 -> c01 ∉ C2 ->
         v1 ∉ e.S c01 -> v2 ∉ e.S c02 -> (c_b0 = c01 \/ c_b0 = c02) ->
         ∃ N_base : Fin 7 -> Finset (Finset (Fin 13)),
           (∀ c, N_base c ⊆ e.L.filter fun z => z.card = 2) /\
           (∀ c, ∀ e₁ ∈ N_base c, ∀ e₂ ∈ N_base c, e₁ ≠ e₂ -> Disjoint e₁ e₂) /\
           (∀ c, ∀ z ∈ N_base c, Disjoint z (e.S c)) /\
           (∀ c₁ c₂, c₁ ≠ c₂ -> Disjoint (N_base c₁) (N_base c₂)) /\
           (∀ c, c ∉ R -> N_base c = ∅) /\
           (∀ c ∈ R, ∀ x ∈ A c, ∃ z ∈ N_base c, x ∈ z) :=
       fun c01 c02 hc01_0 hc02_0 hne hc01_n2 h1n h2n hcb_is => by
         obtain ⟨f1, i1, m1⟩ := hall_single (C1.erase c01) (fun c => U v1 c \ {v0, v2})
           (fun c hc => hU1_1 c (mme hc))
           (fun ca ha cb hb hne' => by
             have := hpair_sub2 v1 v0 v2 ca cb (mfp (mme ha)).1 (mfp (mme hb)).1 hne'
             have hle : (C1.erase c01).card <= C1.card := clc (esub _ _); omega)
         obtain ⟨f2, i2, m2⟩ := hall_single (C2.erase c02) (fun c => U v2 c \ {v0})
           (fun c hc => hcard_sub1 h2_av2 v0 c (mme hc))
           (fun ca ha cb hb hne' => by
             have := hpair_sub1 v2 v0 ca cb (mfp (mme ha)).1 (mfp (mme hb)).1 hne'
             have hle : (C2.erase c02).card <= C2.card := clc (esub _ _); omega)
         obtain ⟨f0, i0, m0, d10, d20⟩ :=
           hall_three_seq_last (C1.erase c01) (C2.erase c02) ((C0.erase c01).erase c02)
             (fun c h1 h2 h0 => h012 c (mme (mme h0)) (mme h1) (mme h2))
             f1 f2 (fun c => U v0 c \ {v1, v2})
             (fun c hc => by
               have hneq : c ≠ c_b0 := by rcases hcb_is with rfl | rfl; exact (memp (mme hc)).1; exact (memp hc).1
               have hb := hzero_big v0 v1 v2 h12 c_b0 (mfp hcb0_0).1 hcb0_eq c (mfp (mme (mme hc))).1 hneq
               rw [ceom (memr ⟨hne.symm, hc02_0⟩), ceom hc01_0]; omega)
         exact mk_E3_2 e hrest A hAsub hAcap h01 h02 h12 hPeq h0_av2 h1_av2 h2_av2 hL01 hL02
           c01 c02 (mfp hc01_0).1 (mfp hc02_0).1 hne hc01_n2 (h0S c01 hc01_0) h1n (h0S c02 hc02_0) h2n
           f0 f1 f2 i0 m0 i1 m1 i2 m2 (fun c h0 h1 => (d10 c h1 h0).symm) (fun c h0 h2 => (d20 c h2 h0).symm)
           (fun c h1 h2 => absurd (minr ⟨mme h1, mme h2⟩) (by rw [h12_emp]; exact nme _))
     by_cases hcb0_1 : c_b0 ∈ C1
     · obtain ⟨c02, hc02_in⟩ := h02_ne
       have hc02_0 := (minp hc02_in).1; have hc02_2 := (minp hc02_in).2
       exact hdo_b0 c_b0 c02 hcb0_0 hc02_0 (fun h => h012 c_b0 hcb0_0 hcb0_1 (h ▸ hc02_2))
         (h012 c_b0 hcb0_0 hcb0_1) h1_nSb0 (h2S c02 hc02_2) (Or.inl rfl)
     · obtain ⟨c01, hc01_in⟩ := h01_ne
       have hc01_0 := (minp hc01_in).1; have hc01_1 := (minp hc01_in).2
       exact hdo_b0 c01 c_b0 hc01_0 hcb0_0 (fun h => hcb0_1 (h ▸ hc01_1))
         (h012 c01 hc01_0 hc01_1) (h1S c01 hc01_1) h2_nSb0 (Or.inr rfl)
   ·
     have hU0_1 := h1_of_nz h12 h0_av2 hz0
     by_cases hs02 : C0.card + 2 <= e.d2 v0 - 4
     ·
       obtain ⟨c01, hc01_in, c02, hc02_in, hU0_ge2⟩ :
           ∃ c01 ∈ C0 ∩ C1, ∃ c02 ∈ C0 ∩ C2,
             ∀ c ∈ (C0.erase c01).erase c02, c ∈ C1 \/ c ∈ C2 -> 2 <= (U v0 c \ {v1, v2}).card := by
         by_cases h90 : 9 <= e.d2 v0
         · by_cases hs : ∃ c ∈ C0 ∩ C1, (U v0 c \ {v1, v2}).card <= 1
           · obtain ⟨c, hc, hlt⟩ := hs; obtain ⟨c2, hc2⟩ := h02_ne
             refine ⟨c, hc, c2, hc2, fun k hk _ => ?_⟩
             have hu := hpair_sub2 v0 v1 v2 c k (mfp (minp hc).1).1 (mfp (mme (mme hk))).1 (memp (mme hk)).1.symm
             have := cul (U v0 c \ {v1, v2}) (U v0 k \ {v1, v2}); omega
           · push Not at hs
             by_cases hs2 : ∃ c2 ∈ C0 ∩ C2, (U v0 c2 \ {v1, v2}).card <= 1
             · obtain ⟨c2, hc2, hlt⟩ := hs2; obtain ⟨c, hc⟩ := h01_ne
               refine ⟨c, hc, c2, hc2, fun k hk _ => ?_⟩
               have hu := hpair_sub2 v0 v1 v2 c2 k (mfp (minp hc2).1).1 (mfp (mme (mme hk))).1 (memp hk).1.symm
               have := cul (U v0 c2 \ {v1, v2}) (U v0 k \ {v1, v2}); omega
             · push Not at hs2; obtain ⟨c, hc⟩ := h01_ne; obtain ⟨c2, hc2⟩ := h02_ne
               refine ⟨c, hc, c2, hc2, fun k hk hm => ?_⟩
               have hk0 := mme (mme hk)
               rcases hm with h1 | h2; exact hs k (minr ⟨hk0, h1⟩); exact hs2 k (minr ⟨hk0, h2⟩)
         · obtain ⟨c, hc⟩ := h01_ne; obtain ⟨c2, hc2⟩ := h02_ne
           have hne : c ≠ c2 := fun h => h012 c (minp hc).1 (minp hc).2 (h ▸ (minp hc2).2)
           refine ⟨c, hc, c2, hc2, fun k hk _ => False.elim ?_⟩
           have hpos : 1 <= ((C0.erase c).erase c2).card := cp_r ⟨k, hk⟩
           rw [ceom (memr ⟨hne.symm, (minp hc2).1⟩), ceom (minp hc).1] at hpos; omega
       have hc01_0 := (minp hc01_in).1; have hc01_1 := (minp hc01_in).2
       have hc02_0 := (minp hc02_in).1; have hc02_2 := (minp hc02_in).2
       have hne : c01 ≠ c02 := fun h => h012 c01 hc01_0 hc01_1 (h ▸ hc02_2)
       obtain ⟨f1, f2, f0, i1, m1, i2, m2, i0, m0, _, d10, d20⟩ :=
         hall_three_general (C1.erase c01) (C2.erase c02) ((C0.erase c01).erase c02)
           (fun c h1 h2 h0 => h012 c (mme (mme h0)) (mme h1) (mme h2))
           (fun c => U v1 c \ {v0, v2}) (fun c => U v2 c \ {v0}) (fun c => U v0 c \ {v1, v2})
           (fun c hc => hU1_1 c (mme hc))
           (fun ca ha cb hb hne' => by have := hpair_sub2 v1 v0 v2 ca cb (mfp (mme ha)).1 (mfp (mme hb)).1 hne'; rw [ceom hc01_1]; omega)
           (fun c hc => hcard_sub1 h2_av2 v0 c (mme hc))
           (fun ca ha cb hb hne' => by have := hpair_sub1 v2 v0 ca cb (mfp (mme ha)).1 (mfp (mme hb)).1 hne'; rw [ceom hc02_2]; omega)
           (fun c hc => hU0_1 c (mme (mme hc)))
           (fun ca ha cb hb hne' => by have := hpair_sub2 v0 v1 v2 ca cb (mfp (mme (mme ha))).1 (mfp (mme (mme hb))).1 hne'; rw [ceom (memr ⟨hne.symm, hc02_0⟩), ceom hc01_0]; omega)
           (fun c hc _ => absurd (minr ⟨mme (minp hc).1, mme (minp hc).2⟩) (by rw [h12_emp]; exact nme _))
           (fun c hc ⟨hEq, h1⟩ => by have := hU0_ge2 c (minp hc).2 (Or.inl (mme (minp hc).1)); rw [hEq] at h1; omega)
           (fun c hc ⟨hEq, h1⟩ => by have := hU0_ge2 c (minp hc).2 (Or.inr (mme (minp hc).1)); rw [hEq] at h1; omega)
           (fun _ _ _ => ⟨fun _ => Or.inr fun k hk => absurd (minr ⟨mme (minp hk).1, mme (minp hk).2⟩) (by rw [h12_emp]; exact nme _),
             fun _ => Or.inr fun k hk => absurd (minr ⟨mme (minp hk).1, mme (minp hk).2⟩) (by rw [h12_emp]; exact nme _)⟩)
       exact mk_E3_2 e hrest A hAsub hAcap h01 h02 h12 hPeq h0_av2 h1_av2 h2_av2 hL01 hL02
         c01 c02 (mfp hc01_0).1 (mfp hc02_0).1 hne (h012 c01 hc01_0 hc01_1) (h0S c01 hc01_0) (h1S c01 hc01_1) (h0S c02 hc02_0) (h2S c02 hc02_2)
         f0 f1 f2 i0 m0 i1 m1 i2 m2 (fun c h0 h1 => (d10 c h1 h0).symm) (fun c h0 h2 => (d20 c h2 h0).symm)
         (fun c h1 h2 => absurd (minr ⟨mme h1, mme h2⟩) (by rw [h12_emp]; exact nme _))
     ·
       have h0nT : v0 ∉ T := fun h => hs02 (by split_ifs at hf0_deg <;> omega)
       have h0nA : v0 ∉ A cL := fun h => hs02 (by split_ifs at hf0_deg <;> omega)
       by_cases hd7 : e.d2 v0 = 7
       ·
         obtain ⟨c01, hc01_in⟩ := h01_ne; obtain ⟨c02, hc02_in⟩ := h02_ne
         have hc01_0 := (minp hc01_in).1; have hc01_1 := (minp hc01_in).2
         have hc02_0 := (minp hc02_in).1; have hc02_2 := (minp hc02_in).2
         have hne : c01 ≠ c02 := fun h => h012 c01 hc01_0 hc01_1 (h ▸ hc02_2)
         have hemp : (C0.erase c01).erase c02 = ∅ := card_eq_zero.mp (by rw [ceom (memr ⟨hne.symm, hc02_0⟩), ceom hc01_0]; rw [if_neg h0nA, if_neg h0nT, hd7] at hf0_deg; omega)
         have hc_emp : ∀ c : ↑((C0.erase c01).erase c02), False := fun ⟨x, hx⟩ => nme x (by rw [hemp] at hx; exact hx)
         obtain ⟨f1, i1, m1⟩ := hall_single (C1.erase c01) (fun c => U v1 c \ {v0, v2})
           (fun c hc => hU1_1 c (mme hc))
           (fun ca ha cb hb hne' => by have := hpair_sub2 v1 v0 v2 ca cb (mfp (mme ha)).1 (mfp (mme hb)).1 hne'; rw [ceom hc01_1]; omega)
         obtain ⟨f2, i2, m2⟩ := hall_single (C2.erase c02) (fun c => U v2 c \ {v0})
           (fun c hc => hcard_sub1 h2_av2 v0 c (mme hc))
           (fun ca ha cb hb hne' => by have := hpair_sub1 v2 v0 ca cb (mfp (mme ha)).1 (mfp (mme hb)).1 hne'; rw [ceom hc02_2]; omega)
         exact mk_E3_2 e hrest A hAsub hAcap h01 h02 h12 hPeq h0_av2 h1_av2 h2_av2 hL01 hL02
           c01 c02 (mfp hc01_0).1 (mfp hc02_0).1 hne (h012 c01 hc01_0 hc01_1) (h0S c01 hc01_0) (h1S c01 hc01_1) (h0S c02 hc02_0) (h2S c02 hc02_2)
           (fun c => (hc_emp c).elim) f1 f2 (fun c => (hc_emp c).elim) (fun c => (hc_emp c).elim) i1 m1 i2 m2
           (fun c h0 _ => (hc_emp ⟨c, h0⟩).elim) (fun c h0 _ => (hc_emp ⟨c, h0⟩).elim)
           (fun c h1 h2 => absurd (minr ⟨mme h1, mme h2⟩) (by rw [h12_emp]; exact nme _))
       · by_cases hd8 : e.d2 v0 = 8
         ·
           have hC0_3 : C0.card = 3 := by rw [if_neg h0nA, if_neg h0nT, hd8] at hf0_deg; omega
           have h12T : v1 ∈ T /\ v2 ∈ T := by
             rcases hT_spec with ⟨_, _, hall9⟩ | ⟨y2, hy2P, hsy2, hTeq, _, _⟩; have := hall9 hP3 v0 h0P; omega
             have hsP : e.s ∈ ({v0, v1, v2} : (Finset (Fin 13))) := hPeq ▸ hTP hsT
             have hyP : y2 ∈ ({v0, v1, v2} : (Finset (Fin 13))) := hPeq ▸ hy2P
             have hyT : y2 ∈ T := hTeq ▸ mim (mss _)
             rcases mimp hsP with h1 | h1 <;> rcases mimp hyP with h2 | h2
             · exact absurd (h1 ▸ hsT) h0nT
             · exact absurd (h1 ▸ hsT) h0nT
             · exact absurd (h2 ▸ hyT) h0nT
             · rcases mimp h1 with h1' | h1' <;> rcases mimp h2 with h2' | h2'
               · exact absurd (h1'.trans h2'.symm) hsy2
               · exact ⟨h1' ▸ hsT, msmp h2' ▸ hyT⟩
               · exact ⟨h2' ▸ hyT, msmp h1' ▸ hsT⟩
               · exact absurd ((msmp h1').trans (msmp h2').symm) hsy2
           have hs22 : C2.card + 2 <= e.d2 v2 - 4 := by simp only [h12T.2, ↓reduceIte] at hf2_deg; split_ifs at hf2_deg <;> omega
           have h82 : 8 <= e.d2 v2 := by omega
           have hpick02 : ∃ c02 ∈ C0 ∩ C2, ∀ c ∈ (C0.erase c02) ∩ (C2.erase c02), 2 <= (U v2 c \ {v0}).card := by
             by_cases hs : ∃ c ∈ C0 ∩ C2, (U v2 c \ {v0}).card <= 1
             · obtain ⟨c, hc, hlt⟩ := hs; refine ⟨c, hc, fun k hk => ?_⟩
               have hu := hpair_sub1 v2 v0 c k (mfp (minp hc).2).1 (mfp (mme (minp hk).2)).1 (memp (minp hk).2).1.symm
               have := cul (U v2 c \ {v0}) (U v2 k \ {v0}); omega
             · push Not at hs; obtain ⟨c, hc⟩ := h02_ne
               exact ⟨c, hc, fun k hk => hs k (minr ⟨mme (minp hk).1, mme (minp hk).2⟩)⟩
           obtain ⟨c02, hc02_in, hU2_ge2⟩ := hpick02
           have hpick01 : ∃ c01 ∈ C0 ∩ C1, ∀ c ∈ ((C0.erase c01).erase c02) ∩ (C1.erase c01),
               2 <= (U v0 c \ {v1, v2}).card \/ 2 <= (U v1 c \ {v0, v2}).card := by
             by_cases h91 : 9 <= e.d2 v1
             · by_cases hs : ∃ c ∈ C0 ∩ C1, (U v1 c \ {v0, v2}).card <= 1
               · obtain ⟨c, hc, hlt⟩ := hs; refine ⟨c, hc, fun k hk => Or.inr ?_⟩
                 have hu := hpair_sub2 v1 v0 v2 c k (mfp (minp hc).2).1 (mfp (mme (minp hk).2)).1 (memp (minp hk).2).1.symm
                 have := cul (U v1 c \ {v0, v2}) (U v1 k \ {v0, v2}); omega
               · push Not at hs; obtain ⟨c, hc⟩ := h01_ne
                 exact ⟨c, hc, fun k hk => Or.inr (hs k (minr ⟨mme (mme (minp hk).1), mme (minp hk).2⟩))⟩
             ·
               obtain ⟨c, hc⟩ := h01_ne; refine ⟨c, hc, fun k hk => ?_⟩
               have h81 : e.d2 v1 = 8 := by omega
               have h1nA : v1 ∉ A cL := fun h => by rw [if_pos h, if_pos h12T.1, h81] at hf1_deg; omega
               by_cases h0SL : v0 ∈ e.S cL
               · right
                 have h1nSL : v1 ∉ e.S cL := fun h => branchB_no_edge_in_ScL e hcLw h01 h0SL h hL01
                 have hk1 := mme (minp hk).2
                 have hsup := hf1_sup h1nSL h1nA k hk1
                 have hcard : (U v1 k).card = e.avail v1 k := card_N2_sdiff_eq_avail e.L e.hlin v1 (e.S k) (h1S k hk1)
                 have := csdi (U v1 k) ({v0, v2} : (Finset (Fin 13)))
                 have := clc (inter_subset_right : U v1 k ∩ ({v0, v2} : (Finset (Fin 13))) ⊆ ({v0, v2} : (Finset (Fin 13)))); rw [cpair h02] at this; omega
               · left
                 have hk0 := mme (mme (minp hk).1)
                 have hsup := hf0_sup h0SL h0nA k hk0
                 have hcard : (U v0 k).card = e.avail v0 k := card_N2_sdiff_eq_avail e.L e.hlin v0 (e.S k) (h0S k hk0)
                 have := csdi (U v0 k) ({v1, v2} : (Finset (Fin 13)))
                 have := clc (inter_subset_right : U v0 k ∩ ({v1, v2} : (Finset (Fin 13))) ⊆ ({v1, v2} : (Finset (Fin 13)))); rw [cpair h12] at this; omega
           obtain ⟨c01, hc01_in, hno01⟩ := hpick01
           have hc01_0 := (minp hc01_in).1; have hc01_1 := (minp hc01_in).2
           have hc02_0 := (minp hc02_in).1; have hc02_2 := (minp hc02_in).2
           have hne : c01 ≠ c02 := fun h => h012 c01 hc01_0 hc01_1 (h ▸ hc02_2)
           obtain ⟨f0, f1, f2, i0, m0, i1, m1, i2, m2, d01, d02, _⟩ :=
             hall_three_general ((C0.erase c01).erase c02) (C1.erase c01) (C2.erase c02)
               (fun c h0 h1 h2 => h012 c (mme (mme h0)) (mme h1) (mme h2))
               (fun c => U v0 c \ {v1, v2}) (fun c => U v1 c \ {v0, v2}) (fun c => U v2 c \ {v0})
               (fun c hc => hU0_1 c (mme (mme hc)))
               (fun ca ha cb hb hne' => by have := hpair_sub2 v0 v1 v2 ca cb (mfp (mme (mme ha))).1 (mfp (mme (mme hb))).1 hne'; rw [ceom (memr ⟨hne.symm, hc02_0⟩), ceom hc01_0]; omega)
               (fun c hc => hU1_1 c (mme hc))
               (fun ca ha cb hb hne' => by have := hpair_sub2 v1 v0 v2 ca cb (mfp (mme ha)).1 (mfp (mme hb)).1 hne'; rw [ceom hc01_1]; omega)
               (fun c hc => hcard_sub1 h2_av2 v0 c (mme hc))
               (fun ca ha cb hb hne' => by have := hpair_sub1 v2 v0 ca cb (mfp (mme ha)).1 (mfp (mme hb)).1 hne'; rw [ceom hc02_2]; omega)
               (fun c hc ⟨hEq, h1⟩ => by rcases hno01 c hc with h | h; omega; rw [hEq] at h1; omega)
               (fun c hc ⟨hEq, h1⟩ => by
                 have := hU2_ge2 c (minr ⟨memr ⟨(memp (minp hc).2).1, mme (mme (minp hc).1)⟩, (minp hc).2⟩)
                 rw [hEq] at h1; omega)
               (fun c hc _ => absurd (minr ⟨mme (minp hc).1, mme (minp hc).2⟩) (by rw [h12_emp]; exact nme _))
               (fun c hc h1 => ⟨fun h1' => absurd (minr ⟨mme h1', mme hc⟩) (by rw [h12_emp]; exact nme _),
                 fun h0' => by
                   have := hU2_ge2 c (minr ⟨memr ⟨(memp hc).1, mme (mme h0')⟩, hc⟩); omega⟩)
           exact mk_E3_2 e hrest A hAsub hAcap h01 h02 h12 hPeq h0_av2 h1_av2 h2_av2 hL01 hL02
             c01 c02 (mfp hc01_0).1 (mfp hc02_0).1 hne (h012 c01 hc01_0 hc01_1) (h0S c01 hc01_0) (h1S c01 hc01_1) (h0S c02 hc02_0) (h2S c02 hc02_2)
             f0 f1 f2 i0 m0 i1 m1 i2 m2 d01 d02
             (fun c h1 h2 => absurd (minr ⟨mme h1, mme h2⟩) (by rw [h12_emp]; exact nme _))
         ·
           have h90 : 9 <= e.d2 v0 := by omega
           rcases hs0_eq1_extra hs02 with hs22 | hs13
           · have h82 : 8 <= e.d2 v2 := by omega
             obtain ⟨c02, hc02_in, hU2_ge2⟩ : ∃ c02 ∈ C0 ∩ C2, ∀ c ∈ (C0.erase c02) ∩ (C2.erase c02), 2 <= (U v2 c \ {v0}).card := by
               by_cases hs : ∃ c ∈ C0 ∩ C2, (U v2 c \ {v0}).card <= 1
               · obtain ⟨c, hc, hlt⟩ := hs; refine ⟨c, hc, fun k hk => ?_⟩
                 have hu := hpair_sub1 v2 v0 c k (mfp (minp hc).2).1 (mfp (mme (minp hk).2)).1 (memp (minp hk).2).1.symm
                 have := cul (U v2 c \ {v0}) (U v2 k \ {v0}); omega
               · push Not at hs; obtain ⟨c, hc⟩ := h02_ne
                 exact ⟨c, hc, fun k hk => hs k (minr ⟨mme (minp hk).1, mme (minp hk).2⟩)⟩
             obtain ⟨c01, hc01_in, hU0_ge2⟩ : ∃ c01 ∈ C0 ∩ C1, ∀ c ∈ (C0.erase c01) ∩ (C1.erase c01), 2 <= (U v0 c \ {v1, v2}).card := by
               by_cases hs : ∃ c ∈ C0 ∩ C1, (U v0 c \ {v1, v2}).card <= 1
               · obtain ⟨c, hc, hlt⟩ := hs; refine ⟨c, hc, fun k hk => ?_⟩
                 have hu := hpair_sub2 v0 v1 v2 c k (mfp (minp hc).1).1 (mfp (mme (minp hk).1)).1 (memp (minp hk).1).1.symm
                 have := cul (U v0 c \ {v1, v2}) (U v0 k \ {v1, v2}); omega
               · push Not at hs; obtain ⟨c, hc⟩ := h01_ne
                 exact ⟨c, hc, fun k hk => hs k (minr ⟨mme (minp hk).1, mme (minp hk).2⟩)⟩
             have hc01_0 := (minp hc01_in).1; have hc01_1 := (minp hc01_in).2
             have hc02_0 := (minp hc02_in).1; have hc02_2 := (minp hc02_in).2
             have hne : c01 ≠ c02 := fun h => h012 c01 hc01_0 hc01_1 (h ▸ hc02_2)
             obtain ⟨f0, f1, f2, i0, m0, i1, m1, i2, m2, d01, d02, _⟩ :=
               hall_three_general ((C0.erase c01).erase c02) (C1.erase c01) (C2.erase c02)
                 (fun c h0 h1 h2 => h012 c (mme (mme h0)) (mme h1) (mme h2))
                 (fun c => U v0 c \ {v1, v2}) (fun c => U v1 c \ {v0, v2}) (fun c => U v2 c \ {v0})
                 (fun c hc => hU0_1 c (mme (mme hc)))
                 (fun ca ha cb hb hne' => by have := hpair_sub2 v0 v1 v2 ca cb (mfp (mme (mme ha))).1 (mfp (mme (mme hb))).1 hne'; rw [ceom (memr ⟨hne.symm, hc02_0⟩), ceom hc01_0]; omega)
                 (fun c hc => hU1_1 c (mme hc))
                 (fun ca ha cb hb hne' => by have := hpair_sub2 v1 v0 v2 ca cb (mfp (mme ha)).1 (mfp (mme hb)).1 hne'; rw [ceom hc01_1]; omega)
                 (fun c hc => hcard_sub1 h2_av2 v0 c (mme hc))
                 (fun ca ha cb hb hne' => by have := hpair_sub1 v2 v0 ca cb (mfp (mme ha)).1 (mfp (mme hb)).1 hne'; rw [ceom hc02_2]; omega)
                 (fun c hc ⟨_, h1⟩ => by have := hU0_ge2 c (minr ⟨mme (minp hc).1, (minp hc).2⟩); omega)
                 (fun c hc ⟨hEq, h1⟩ => by
                   have := hU2_ge2 c (minr ⟨memr ⟨(memp (minp hc).2).1, mme (mme (minp hc).1)⟩, (minp hc).2⟩)
                   rw [hEq] at h1; omega)
                 (fun c hc _ => absurd (minr ⟨mme (minp hc).1, mme (minp hc).2⟩) (by rw [h12_emp]; exact nme _))
                 (fun c hc h1 => ⟨fun h1' => absurd (minr ⟨mme h1', mme hc⟩) (by rw [h12_emp]; exact nme _),
                   fun h0' => by
                     have := hU2_ge2 c (minr ⟨memr ⟨(memp hc).1, mme (mme h0')⟩, hc⟩); omega⟩)
             exact mk_E3_2 e hrest A hAsub hAcap h01 h02 h12 hPeq h0_av2 h1_av2 h2_av2 hL01 hL02
               c01 c02 (mfp hc01_0).1 (mfp hc02_0).1 hne (h012 c01 hc01_0 hc01_1) (h0S c01 hc01_0) (h1S c01 hc01_1) (h0S c02 hc02_0) (h2S c02 hc02_2)
               f0 f1 f2 i0 m0 i1 m1 i2 m2 d01 d02
               (fun c h1 h2 => absurd (minr ⟨mme h1, mme h2⟩) (by rw [h12_emp]; exact nme _))
           · have h91 : 9 <= e.d2 v1 := by omega
             obtain ⟨c01, hc01_in, hU1_ge2⟩ : ∃ c01 ∈ C0 ∩ C1, ∀ c ∈ (C0.erase c01) ∩ (C1.erase c01), 2 <= (U v1 c \ {v0, v2}).card := by
               by_cases hs : ∃ c ∈ C0 ∩ C1, (U v1 c \ {v0, v2}).card <= 1
               · obtain ⟨c, hc, hlt⟩ := hs; refine ⟨c, hc, fun k hk => ?_⟩
                 have hu := hpair_sub2 v1 v0 v2 c k (mfp (minp hc).2).1 (mfp (mme (minp hk).2)).1 (memp (minp hk).2).1.symm
                 have := cul (U v1 c \ {v0, v2}) (U v1 k \ {v0, v2}); omega
               · push Not at hs; obtain ⟨c, hc⟩ := h01_ne
                 exact ⟨c, hc, fun k hk => hs k (minr ⟨mme (minp hk).1, mme (minp hk).2⟩)⟩
             obtain ⟨c02, hc02_in, hU0_ge2⟩ : ∃ c02 ∈ C0 ∩ C2, ∀ c ∈ (C0.erase c02) ∩ (C2.erase c02), 2 <= (U v0 c \ {v1, v2}).card := by
               by_cases hs : ∃ c ∈ C0 ∩ C2, (U v0 c \ {v1, v2}).card <= 1
               · obtain ⟨c, hc, hlt⟩ := hs; refine ⟨c, hc, fun k hk => ?_⟩
                 have hu := hpair_sub2 v0 v1 v2 c k (mfp (minp hc).1).1 (mfp (mme (minp hk).1)).1 (memp (minp hk).1).1.symm
                 have := cul (U v0 c \ {v1, v2}) (U v0 k \ {v1, v2}); omega
               · push Not at hs; obtain ⟨c, hc⟩ := h02_ne
                 exact ⟨c, hc, fun k hk => hs k (minr ⟨mme (minp hk).1, mme (minp hk).2⟩)⟩
             have hc01_0 := (minp hc01_in).1; have hc01_1 := (minp hc01_in).2
             have hc02_0 := (minp hc02_in).1; have hc02_2 := (minp hc02_in).2
             have hne : c01 ≠ c02 := fun h => h012 c01 hc01_0 hc01_1 (h ▸ hc02_2)
             obtain ⟨f0, f2, f1, i0, m0, i2, m2, i1, m1, d02, d01, _⟩ :=
               hall_three_general ((C0.erase c01).erase c02) (C2.erase c02) (C1.erase c01)
                 (fun c h0 h2 h1 => h012 c (mme (mme h0)) (mme h1) (mme h2))
                 (fun c => U v0 c \ {v1, v2}) (fun c => U v2 c \ {v0}) (fun c => U v1 c \ {v0, v2})
                 (fun c hc => hU0_1 c (mme (mme hc)))
                 (fun ca ha cb hb hne' => by have := hpair_sub2 v0 v1 v2 ca cb (mfp (mme (mme ha))).1 (mfp (mme (mme hb))).1 hne'; rw [ceom (memr ⟨hne.symm, hc02_0⟩), ceom hc01_0]; omega)
                 (fun c hc => hcard_sub1 h2_av2 v0 c (mme hc))
                 (fun ca ha cb hb hne' => by have := hpair_sub1 v2 v0 ca cb (mfp (mme ha)).1 (mfp (mme hb)).1 hne'; rw [ceom hc02_2]; omega)
                 (fun c hc => hU1_1 c (mme hc))
                 (fun ca ha cb hb hne' => by have := hpair_sub2 v1 v0 v2 ca cb (mfp (mme ha)).1 (mfp (mme hb)).1 hne'; rw [ceom hc01_1]; omega)
                 (fun c hc ⟨_, h1⟩ => by
                   have := hU0_ge2 c (minr ⟨memr ⟨(memp (minp hc).2).1, mme (mme (minp hc).1)⟩, (minp hc).2⟩); omega)
                 (fun c hc ⟨hEq, h1⟩ => by
                   have := hU1_ge2 c (minr ⟨mme (minp hc).1, (minp hc).2⟩); rw [hEq] at h1; omega)
                 (fun c hc _ => absurd (minr ⟨mme (minp hc).2, mme (minp hc).1⟩) (by rw [h12_emp]; exact nme _))
                 (fun c hc h1 => ⟨fun h2' => absurd (minr ⟨mme hc, mme h2'⟩) (by rw [h12_emp]; exact nme _),
                   fun h0' => by have := hU1_ge2 c (minr ⟨mme h0', hc⟩); omega⟩)
             exact mk_E3_2 e hrest A hAsub hAcap h01 h02 h12 hPeq h0_av2 h1_av2 h2_av2 hL01 hL02
               c01 c02 (mfp hc01_0).1 (mfp hc02_0).1 hne (h012 c01 hc01_0 hc01_1) (h0S c01 hc01_0) (h1S c01 hc01_1) (h0S c02 hc02_0) (h2S c02 hc02_2)
               f0 f1 f2 i0 m0 i1 m1 i2 m2 d01 d02
               (fun c h1 h2 => absurd (minr ⟨mme h1, mme h2⟩) (by rw [h12_emp]; exact nme _))
private lemma mk_E3_1 (e : P3Env)
   {cL : Fin 7} (hrest : ∀ c : Fin 7, c ≠ cL -> e.m c = 2 /\ 6 <= e.w c /\ e.w c <= 8 /\ cap1 e c = 2)
   (A : Fin 7 -> (Finset (Fin 13))) (hAsub : ∀ c, A c ⊆ e.P) (hAcap : ∀ c, (A c).card <= cap1 e c)
   {v0 v1 v2 : Fin 13} (h01 : v0 ≠ v1) (h02 : v0 ≠ v2) (h12 : v1 ≠ v2) (hPeq : e.P = {v0, v1, v2})
   (h0_av2 : ∀ c ∈ (univ.erase cL).filter fun c => v0 ∈ A c, 2 <= e.avail v0 c)
   (h1_av2 : ∀ c ∈ (univ.erase cL).filter fun c => v1 ∈ A c, 2 <= e.avail v1 c)
   (h2_av2 : ∀ c ∈ (univ.erase cL).filter fun c => v2 ∈ A c, 2 <= e.avail v2 c)
   (hL12 : ({v1, v2} : (Finset (Fin 13))) ∈ e.L)
   (h01_emp : ((univ.erase cL).filter fun c => v0 ∈ A c) ∩ ((univ.erase cL).filter fun c => v1 ∈ A c) = ∅)
   (h02_emp : ((univ.erase cL).filter fun c => v0 ∈ A c) ∩ ((univ.erase cL).filter fun c => v2 ∈ A c) = ∅)
   (c12 : Fin 7) (hc12R : c12 ∈ univ.erase cL) (hc12_n0 : c12 ∉ (univ.erase cL).filter fun c => v0 ∈ A c)
   (h1_n12 : v1 ∉ e.S c12) (h2_n12 : v2 ∉ e.S c12)
   (f0 : ↑((univ.erase cL).filter fun c => v0 ∈ A c) -> Fin 13)
   (f1 : ↑(((univ.erase cL).filter fun c => v1 ∈ A c).erase c12) -> Fin 13)
   (f2 : ↑(((univ.erase cL).filter fun c => v2 ∈ A c).erase c12) -> Fin 13)
   (i0 : Function.Injective f0) (m0 : ∀ c, f0 c ∈ ((e.L.filter fun z => z.card = 2 /\ v0 ∈ z).biUnion fun z => z.erase v0) \ e.S c.1)
   (f0n2 : ∀ c, f0 c ≠ v2)
   (i1 : Function.Injective f1) (m1 : ∀ c, f1 c ∈ ((e.L.filter fun z => z.card = 2 /\ v1 ∈ z).biUnion fun z => z.erase v1) \ e.S c.1)
   (f1n2 : ∀ c, f1 c ≠ v2)
   (i2 : Function.Injective f2) (m2 : ∀ c, f2 c ∈ ((e.L.filter fun z => z.card = 2 /\ v2 ∈ z).biUnion fun z => z.erase v2) \ e.S c.1)
   (f2n1 : ∀ c, f2 c ≠ v1)
   (nc01 : ∀ (c0 : ↑((univ.erase cL).filter fun c => v0 ∈ A c)) (c1 : ↑(((univ.erase cL).filter fun c => v1 ∈ A c).erase c12)),
     ¬ (f0 c0 = v1 /\ f1 c1 = v0))
   (d12 : ∀ (c : Fin 7) (h1 : c ∈ ((univ.erase cL).filter fun c => v1 ∈ A c).erase c12)
     (h2 : c ∈ ((univ.erase cL).filter fun c => v2 ∈ A c).erase c12), f1 ⟨c, h1⟩ ≠ f2 ⟨c, h2⟩) :
   ∃ N_base : Fin 7 -> Finset (Finset (Fin 13)),
     (∀ c, N_base c ⊆ e.L.filter fun z => z.card = 2) /\
     (∀ c, ∀ e₁ ∈ N_base c, ∀ e₂ ∈ N_base c, e₁ ≠ e₂ -> Disjoint e₁ e₂) /\
     (∀ c, ∀ z ∈ N_base c, Disjoint z (e.S c)) /\
     (∀ c₁ c₂, c₁ ≠ c₂ -> Disjoint (N_base c₁) (N_base c₂)) /\
     (∀ c, c ∉ (univ.erase cL) -> N_base c = ∅) /\
     (∀ c ∈ (univ.erase cL), ∀ x ∈ A c, ∃ z ∈ N_base c, x ∈ z) := by
 let R := (univ : Finset (Fin 7)).erase cL
 let C0 := R.filter fun c => v0 ∈ A c
 let C1 := R.filter fun c => v1 ∈ A c
 let C2 := R.filter fun c => v2 ∈ A c
 have h0S : ∀ c ∈ C0, v0 ∉ e.S c := fun c hc => not_mem_S_of_avail_pos e.L (e.S c) v0 (show 1 <= e.avail v0 c by have := h0_av2 c hc; omega)
 have h1S : ∀ c ∈ C1, v1 ∉ e.S c := fun c hc => not_mem_S_of_avail_pos e.L (e.S c) v1 (show 1 <= e.avail v1 c by have := h1_av2 c hc; omega)
 have h2S : ∀ c ∈ C2, v2 ∉ e.S c := fun c hc => not_mem_S_of_avail_pos e.L (e.S c) v2 (show 1 <= e.avail v2 c by have := h2_av2 c hc; omega)
 obtain ⟨Nb0, a1, a2, a3, a4, a5, hc0, hc1, hc2, hemp0, hmem0⟩ :=
   mk_nb_three e R h01 h02 h12 C0 (C1.erase c12) (C2.erase c12)
     (fsub _ _) ((esub _ _).trans (fsub _ _)) ((esub _ _).trans (fsub _ _))
     (fun c h0 h1 _ => absurd (minr ⟨h0, mme h1⟩) (by rw [h01_emp]; exact nme _))
     h0S (fun c hc => h1S c (mme hc)) (fun c hc => h2S c (mme hc))
     f0 i0 m0 f1 i1 m1 f2 i2 m2
     (fun c h0 h1 => absurd (minr ⟨h0, mme h1⟩) (by rw [h01_emp]; exact nme _))
     (fun c h0 h2 => absurd (minr ⟨h0, mme h2⟩) (by rw [h02_emp]; exact nme _))
     (fun c h1 h2 => ⟨d12 c h1 h2, f1n2 ⟨c, h1⟩, f2n1 ⟨c, h2⟩⟩)
     nc01 (fun c0 _ h => f0n2 c0 h.1) (fun c1 _ h => f1n2 c1 h.1)
 have hNb0_12 : Nb0 c12 = ∅ := hemp0 c12 hc12_n0 (nmer _ _) (nmer _ _)
 have hnu12 : ∀ c, ({v1, v2} : (Finset (Fin 13))) ∉ Nb0 c := fun c hm => by
   rcases hmem0 c {v1, v2} hm with ⟨h0, hEq⟩ | ⟨h1, hEq⟩ | ⟨h2, hEq⟩
   · have h : v0 ∈ ({v1, v2} : (Finset (Fin 13))) := hEq ▸ mis _ _
     rcases mimp h with h' | h'; exact h01 h'; exact h02 (msmp h')
   · have h : v2 ∈ ({v1, f1 ⟨c, h1⟩} : (Finset (Fin 13))) := hEq.symm ▸ mim (mss _)
     rcases mimp h with h' | h'; exact h12 h'.symm; exact f1n2 ⟨c, h1⟩ (msmp h').symm
   · have h : v1 ∈ ({v2, f2 ⟨c, h2⟩} : (Finset (Fin 13))) := hEq.symm ▸ mis _ _
     rcases mimp h with h' | h'; exact h12 h'; exact f2n1 ⟨c, h2⟩ (msmp h').symm
 have hdj_S12 : Disjoint ({v1, v2} : (Finset (Fin 13))) (e.S c12) := dlp fun x hx hxS => by
   rcases mimp hx with rfl | hx'; exact h1_n12 hxS; rw [msmp hx'] at hxS; exact h2_n12 hxS
 obtain ⟨Nb1, b1, b2, b3, b4, b5, hsub1, hm12, _⟩ :=
   add_edge_to_color e R Nb0 a1 a2 a3 a4 a5 hc12R h12 hL12 hdj_S12
     (fun z hz => by rw [hNb0_12] at hz; exact absurd hz (nme _)) hnu12
 refine ⟨Nb1, b1, b2, b3, b4, b5, fun c hcR x hxA => ?_⟩
 have hxP : x ∈ ({v0, v1, v2} : (Finset (Fin 13))) := hPeq ▸ hAsub c hxA
 rcases mimp hxP with hx0 | hx'
 · rw [hx0] at hxA ⊢; obtain ⟨z, hz, hxz⟩ := hc0 c (mfr ⟨hcR, hxA⟩); exact ⟨z, hsub1 c hz, hxz⟩
 · rcases mimp hx' with hx1 | hx''
   · rw [hx1] at hxA ⊢
     by_cases hc : c = c12; exact ⟨({v1, v2} : (Finset (Fin 13))), hc ▸ hm12, mis _ _⟩
     obtain ⟨z, hz, hxz⟩ := hc1 c (memr ⟨hc, mfr ⟨hcR, hxA⟩⟩); exact ⟨z, hsub1 c hz, hxz⟩
   · rw [msmp hx''] at hxA ⊢
     by_cases hc : c = c12; exact ⟨({v1, v2} : (Finset (Fin 13))), hc ▸ hm12, mim (mss _)⟩
     obtain ⟨z, hz, hxz⟩ := hc2 c (memr ⟨hc, mfr ⟨hcR, hxA⟩⟩); exact ⟨z, hsub1 c hz, hxz⟩
set_option maxHeartbeats 1200000 in
private lemma deg2_main_E3_case2 (e : P3Env)
   {cL : Fin 7} (hcLw : e.w cL <= 4)
   (hrest : ∀ c : Fin 7, c ≠ cL -> e.m c = 2 /\ 6 <= e.w c /\ e.w c <= 8 /\ cap1 e c = 2)
   (T : (Finset (Fin 13))) (hTP : T ⊆ e.P) (hsT : e.s ∈ T)
   (hT_spec :
     (T = {e.s} /\ (∀ v ∈ e.P, v ≠ e.s -> 8 <= e.d2 v) /\ (e.P.card = 3 -> ∀ v ∈ e.P, e.d2 v = 9)) \/
     (∃ y2 ∈ e.P, e.s ≠ y2 /\ T = {e.s, y2} /\
       (e.d2 e.s = 7 \/ e.d2 y2 = 7 \/ (univ.filter fun u : Fin 13 => u ∉ e.P /\ e.d4 u = 0).card <= 1) /\
       True))
   (A : Fin 7 -> (Finset (Fin 13))) (hAsub : ∀ c, A c ⊆ e.P) (hAcap : ∀ c, (A c).card <= cap1 e c)
   (hAdeg : ∀ v ∈ e.P, (univ.filter fun c : Fin 7 => v ∈ A c).card = (if v ∈ T then e.d2 v - 6 else e.d2 v - 5))
   (hAphi : ∀ v ∈ e.P, ∀ j1 j2 : Fin 7, j1 ≠ j2 ->
     v ∈ A j1 -> 1 <= e.avail v j2 -> v ∉ A j2 -> (A j2).card + 1 <= cap1 e j2 ->
     (A j1).card + 100 * e.avail v j2 <= ((A j2).card + 1) + 100 * e.avail v j1)
   {v0 v1 v2 : Fin 13} (h01 : v0 ≠ v1) (h02 : v0 ≠ v2) (h12 : v1 ≠ v2)
   (hPeq : e.P = {v0, v1, v2})
   (h0_ge2 : 2 <= ((univ.erase cL).filter fun c => v0 ∈ A c).card)
   (h1_ge2 : 2 <= ((univ.erase cL).filter fun c => v1 ∈ A c).card)
   (h2_ge2 : 2 <= ((univ.erase cL).filter fun c => v2 ∈ A c).card)
   (h0_av2 : ∀ c ∈ (univ.erase cL).filter fun c => v0 ∈ A c, 2 <= e.avail v0 c)
   (h1_av2 : ∀ c ∈ (univ.erase cL).filter fun c => v1 ∈ A c, 2 <= e.avail v1 c)
   (h2_av2 : ∀ c ∈ (univ.erase cL).filter fun c => v2 ∈ A c, 2 <= e.avail v2 c)
   (hL01 : ({v0, v1} : (Finset (Fin 13))) ∈ e.L) (hL02 : ({v0, v2} : (Finset (Fin 13))) ∈ e.L) (hL12 : ({v1, v2} : (Finset (Fin 13))) ∈ e.L)
   (h01_emp : ((univ.erase cL).filter fun c => v0 ∈ A c) ∩ ((univ.erase cL).filter fun c => v1 ∈ A c) = ∅)
   (h02_emp : ((univ.erase cL).filter fun c => v0 ∈ A c) ∩ ((univ.erase cL).filter fun c => v2 ∈ A c) = ∅)
   (h12_ne : (((univ.erase cL).filter fun c => v1 ∈ A c) ∩ ((univ.erase cL).filter fun c => v2 ∈ A c)).Nonempty) :
   ∃ N_base : Fin 7 -> Finset (Finset (Fin 13)),
     (∀ c, N_base c ⊆ e.L.filter fun z => z.card = 2) /\
     (∀ c, ∀ e₁ ∈ N_base c, ∀ e₂ ∈ N_base c, e₁ ≠ e₂ -> Disjoint e₁ e₂) /\
     (∀ c, ∀ z ∈ N_base c, Disjoint z (e.S c)) /\
     (∀ c₁ c₂, c₁ ≠ c₂ -> Disjoint (N_base c₁) (N_base c₂)) /\
     (∀ c, c ∉ (univ.erase cL) -> N_base c = ∅) /\
     (∀ c ∈ (univ.erase cL), ∀ x ∈ A c, ∃ z ∈ N_base c, x ∈ z) := by
 let R := (univ : Finset (Fin 7)).erase cL
 let C0 := R.filter fun c => v0 ∈ A c
 let C1 := R.filter fun c => v1 ∈ A c
 let C2 := R.filter fun c => v2 ∈ A c
 let N2 : Fin 13 -> (Finset (Fin 13)) := fun v => (e.L.filter fun z => z.card = 2 /\ v ∈ z).biUnion fun z => z.erase v
 let U : Fin 13 -> Fin 7 -> (Finset (Fin 13)) := fun v c => N2 v \ e.S c
 change 2 <= C0.card at h0_ge2; change 2 <= C1.card at h1_ge2; change 2 <= C2.card at h2_ge2
 change C0 ∩ C1 = ∅ at h01_emp; change C0 ∩ C2 = ∅ at h02_emp; change (C1 ∩ C2).Nonempty at h12_ne
 have h0P : v0 ∈ e.P := hPeq ▸ mis _ _
 have h1P : v1 ∈ e.P := hPeq ▸ mim (mis _ _)
 have h2P : v2 ∈ e.P := hPeq ▸ mim (mim (mss _))
 have hP3 : e.P.card = 3 := by
   rw [hPeq, cinm (by simp only [mem_insert, mem_singleton, h01, h02, or_self, not_false_eq_true]), cpair h12]
 have hd07 : 7 <= e.d2 v0 := (mfp h0P).2; have hd17 : 7 <= e.d2 v1 := (mfp h1P).2; have hd27 : 7 <= e.d2 v2 := (mfp h2P).2
 have ⟨hf0_deg, _⟩ := branchB_vertex_facts e hcLw T A hAsub hAdeg hAphi h0P
 have ⟨hf1_deg, hf1_sup⟩ := branchB_vertex_facts e hcLw T A hAsub hAdeg hAphi h1P
 have ⟨hf2_deg, hf2_sup⟩ := branchB_vertex_facts e hcLw T A hAsub hAdeg hAphi h2P
 change C0.card + (if v0 ∈ A cL then 1 else 0) = (if v0 ∈ T then e.d2 v0 - 6 else e.d2 v0 - 5) at hf0_deg
 change C1.card + (if v1 ∈ A cL then 1 else 0) = (if v1 ∈ T then e.d2 v1 - 6 else e.d2 v1 - 5) at hf1_deg
 change C2.card + (if v2 ∈ A cL then 1 else 0) = (if v2 ∈ T then e.d2 v2 - 6 else e.d2 v2 - 5) at hf2_deg
 have hs01 : C0.card + 1 <= e.d2 v0 - 4 := by split_ifs at hf0_deg <;> omega
 have hs11 : C1.card + 1 <= e.d2 v1 - 4 := by split_ifs at hf1_deg <;> omega
 have hs21 : C2.card + 1 <= e.d2 v2 - 4 := by split_ifs at hf2_deg <;> omega
 have hRm2 : ∀ c ∈ R, e.m c = 2 := fun c hc => (hrest c (memp hc).1).1
 have hU_card2 : ∀ {v : Fin 13} {Cv : Finset (Fin 7)}, (∀ c ∈ Cv, 2 <= e.avail v c) -> ∀ c ∈ Cv, 2 <= (U v c).card :=
   fun {v Cv} hv2 c hc => by
     rw [card_N2_sdiff_eq_avail e.L e.hlin v (e.S c) (not_mem_S_of_avail_pos e.L (e.S c) v (show 1 <= e.avail v c by have := hv2 c hc; omega))]
     exact hv2 c hc
 have hU_pair : ∀ v ca cb, ca ∈ R -> cb ∈ R -> ca ≠ cb -> e.d2 v - 4 <= (U v ca ∪ U v cb).card := fun v ca cb h1 h2 hne => by
   have h := p3_union_pair e v ca cb hne; rw [hRm2 ca h1, hRm2 cb h2] at h; exact h
 have h0S : ∀ c ∈ C0, v0 ∉ e.S c := fun c hc => not_mem_S_of_avail_pos e.L (e.S c) v0 (show 1 <= e.avail v0 c by have := h0_av2 c hc; omega)
 have h1S : ∀ c ∈ C1, v1 ∉ e.S c := fun c hc => not_mem_S_of_avail_pos e.L (e.S c) v1 (show 1 <= e.avail v1 c by have := h1_av2 c hc; omega)
 have h2S : ∀ c ∈ C2, v2 ∉ e.S c := fun c hc => not_mem_S_of_avail_pos e.L (e.S c) v2 (show 1 <= e.avail v2 c by have := h2_av2 c hc; omega)
 have hcard_sub1 : ∀ {v : Fin 13} {Cv : Finset (Fin 7)}, (∀ c ∈ Cv, 2 <= e.avail v c) ->
     ∀ (z : Fin 13), ∀ c ∈ Cv, 1 <= (U v c \ {z}).card := fun {v Cv} hv2 z c hc => by
   have h2 := hU_card2 hv2 c hc
   have := csdi (U v c) {z}
   have := clc (inter_subset_right : U v c ∩ {z} ⊆ {z}); rw [csing] at this; omega
 have hpair_sub1 : ∀ (v z : Fin 13) (ca cb : Fin 7), ca ∈ R -> cb ∈ R -> ca ≠ cb ->
     e.d2 v - 5 <= ((U v ca \ {z}) ∪ (U v cb \ {z})).card := fun v z ca cb h1 h2 hne => by
   have hu := hU_pair v ca cb h1 h2 hne
   have hsub : U v ca ∪ U v cb ⊆ ((U v ca \ {z}) ∪ (U v cb \ {z})) ∪ {z} := fun x hx => by
     by_cases hxz : x = z; exact mur_ _ (hxz ▸ mss _)
     rcases mump hx with h | h
     · exact mul_ _ (mul_ _ (msdr ⟨h, fun hm => hxz (msmp hm)⟩))
     · exact mul_ _ (mur_ _ (msdr ⟨h, fun hm => hxz (msmp hm)⟩))
   have := clc hsub; have := cul ((U v ca \ {z}) ∪ (U v cb \ {z})) ({z} : (Finset (Fin 13))); rw [csing] at this; omega
 have hpair_sub2 : ∀ (v z1 z2 : Fin 13) (ca cb : Fin 7), ca ∈ R -> cb ∈ R -> ca ≠ cb ->
     e.d2 v - 6 <= ((U v ca \ {z1, z2}) ∪ (U v cb \ {z1, z2})).card := fun v z1 z2 ca cb h1 h2 hne => by
   have hu := hU_pair v ca cb h1 h2 hne
   have hsub : U v ca ∪ U v cb ⊆ ((U v ca \ {z1, z2}) ∪ (U v cb \ {z1, z2})) ∪ ({z1, z2} : (Finset (Fin 13))) := fun x hx => by
     by_cases hxz : x ∈ ({z1, z2} : (Finset (Fin 13))); exact mur_ _ hxz
     rcases mump hx with h | h
     · exact mul_ _ (mul_ _ (msdr ⟨h, hxz⟩))
     · exact mul_ _ (mur_ _ (msdr ⟨h, hxz⟩))
   have := clc hsub; have := cul ((U v ca \ {z1, z2}) ∪ (U v cb \ {z1, z2})) ({z1, z2} : (Finset (Fin 13)))
   have := cil z1 ({z2} : (Finset (Fin 13))); rw [csing] at this; omega
 have hzero_big : ∀ (v z1 z2 : Fin 13) (hz : z1 ≠ z2) (c_b : Fin 7) (hcbR : c_b ∈ R), U v c_b = {z1, z2} ->
     ∀ c ∈ R, c ≠ c_b -> e.d2 v - 6 <= (U v c \ {z1, z2}).card := fun v z1 z2 hz c_b hcbR heq c hcR hne => by
   have hu := hU_pair v c_b c hcbR hcR hne.symm
   have hsub : U v c_b ∪ U v c ⊆ (U v c \ {z1, z2}) ∪ ({z1, z2} : (Finset (Fin 13))) := fun x hx => by
     by_cases hx2 : x ∈ ({z1, z2} : (Finset (Fin 13))); exact mur_ _ hx2
     rcases mump hx with h | h; rw [heq] at h; exact absurd h hx2; exact mul_ _ (msdr ⟨h, hx2⟩)
   have := clc hsub; have := cul (U v c \ {z1, z2}) ({z1, z2} : (Finset (Fin 13))); rw [cpair hz] at this; omega
 have h8_12 : 8 <= e.d2 v1 \/ 8 <= e.d2 v2 := by
   rcases hT_spec with ⟨_, _, hall9⟩ | ⟨y2, hy2P, hsy2, hTeq, _, _⟩
   · exact Or.inl (by have := hall9 hP3 v1 h1P; omega)
   · have hsP : e.s ∈ ({v0, v1, v2} : (Finset (Fin 13))) := hPeq ▸ hTP hsT
     have hyP : y2 ∈ ({v0, v1, v2} : (Finset (Fin 13))) := hPeq ▸ hy2P
     have hyT : y2 ∈ T := hTeq ▸ mim (mss _)
     have h12T : v1 ∈ T \/ v2 ∈ T := by
       rcases mimp hsP with h1 | h1 <;> rcases mimp hyP with h2 | h2
       · exact absurd (h1.trans h2.symm) hsy2
       · rcases mimp h2 with h2' | h2'; exact Or.inl (h2' ▸ hyT); exact Or.inr (msmp h2' ▸ hyT)
       · rcases mimp h1 with h1' | h1'; exact Or.inl (h1' ▸ hsT); exact Or.inr (msmp h1' ▸ hsT)
       · rcases mimp h1 with h1' | h1'; exact Or.inl (h1' ▸ hsT); exact Or.inr (msmp h1' ▸ hsT)
     rcases h12T with h1T | h2T
     · left; simp only [h1T, ↓reduceIte] at hf1_deg; split_ifs at hf1_deg <;> omega
     · right; simp only [h2T, ↓reduceIte] at hf2_deg; split_ifs at hf2_deg <;> omega
 by_cases hs02 : C0.card + 2 <= e.d2 v0 - 4
 · by_cases hz0 : ∃ c_b0 ∈ C0, U v0 c_b0 = {v1, v2}
   ·
     obtain ⟨c_b0, hcb0_0, hcb0_eq⟩ := hz0
     have hcb0_n1 : c_b0 ∉ C1 := fun h => nme c_b0 (h01_emp ▸ minr ⟨hcb0_0, h⟩)
     have hcb0_n2 : c_b0 ∉ C2 := fun h => nme c_b0 (h02_emp ▸ minr ⟨hcb0_0, h⟩)
     have h1_nSb0 : v1 ∉ e.S c_b0 := (msdp (hcb0_eq ▸ mis v1 {v2})).2
     have h2_nSb0 : v2 ∉ e.S c_b0 := (msdp (hcb0_eq ▸ mim (mss v2))).2
     obtain ⟨f0, i0, m0⟩ := hall_single (C0.erase c_b0) (fun c => U v0 c \ {v1, v2})
       (fun c hc => by have := hzero_big v0 v1 v2 h12 c_b0 (mfp hcb0_0).1 hcb0_eq c (mfp (mme hc)).1 (memp hc).1; omega)
       (fun ca ha _ _ _ => (by
         have := hzero_big v0 v1 v2 h12 c_b0 (mfp hcb0_0).1 hcb0_eq ca (mfp (mme ha)).1 (memp ha).1
         rw [ceom hcb0_0]; omega : (C0.erase c_b0).card <= (U v0 ca \ {v1, v2}).card).trans (clc subset_union_left))
     have hdo_x2 : ∀ (x y : Fin 13) (h0x : v0 ≠ x) (h0y : v0 ≠ y) (hxy : x ≠ y)
         (hPxy : e.P = {x, v0, y}) (hLx0 : ({x, v0} : (Finset (Fin 13))) ∈ e.L) (hLxy : ({x, y} : (Finset (Fin 13))) ∈ e.L)
         (hx_av : ∀ c ∈ R.filter fun c => x ∈ A c, 2 <= e.avail x c)
         (hy_av : ∀ c ∈ R.filter fun c => y ∈ A c, 2 <= e.avail y c)
         (h0x_emp : C0 ∩ (R.filter fun c => x ∈ A c) = ∅) (h0y_emp : C0 ∩ (R.filter fun c => y ∈ A c) = ∅)
         (hxy_ne : ((R.filter fun c => x ∈ A c) ∩ (R.filter fun c => y ∈ A c)).Nonempty)
         (hcb0_nx : c_b0 ∉ R.filter fun c => x ∈ A c) (hcb0_ny : c_b0 ∉ R.filter fun c => y ∈ A c)
         (hx_nSb0 : x ∉ e.S c_b0) (hsx2 : (R.filter fun c => x ∈ A c).card + 2 <= e.d2 x - 4)
         (hxy_eq : (x = v1 /\ y = v2) \/ (x = v2 /\ y = v1)),
         ∃ N_base : Fin 7 -> Finset (Finset (Fin 13)),
           (∀ c, N_base c ⊆ e.L.filter fun z => z.card = 2) /\
           (∀ c, ∀ e₁ ∈ N_base c, ∀ e₂ ∈ N_base c, e₁ ≠ e₂ -> Disjoint e₁ e₂) /\
           (∀ c, ∀ z ∈ N_base c, Disjoint z (e.S c)) /\
           (∀ c₁ c₂, c₁ ≠ c₂ -> Disjoint (N_base c₁) (N_base c₂)) /\
           (∀ c, c ∉ R -> N_base c = ∅) /\
           (∀ c ∈ R, ∀ u ∈ A c, ∃ z ∈ N_base c, u ∈ z) :=
       fun x y h0x h0y hxy hPxy hLx0 hLxy hx_av hy_av h0x_emp h0y_emp hxy_ne hcb0_nx hcb0_ny hx_nSb0 hsx2 hxy_eq => by
         let Cx := R.filter fun c => x ∈ A c
         let Cy := R.filter fun c => y ∈ A c
         have hxP : x ∈ e.P := hPxy ▸ mis _ _
         have hyP : y ∈ e.P := hPxy ▸ mim (mim (mss _))
         have ⟨hfx_d, hfx_s⟩ := branchB_vertex_facts e hcLw T A hAsub hAdeg hAphi hxP
         have ⟨hfy_d, hfy_s⟩ := branchB_vertex_facts e hcLw T A hAsub hAdeg hAphi hyP
         change Cx.card + (if x ∈ A cL then 1 else 0) = (if x ∈ T then e.d2 x - 6 else e.d2 x - 5) at hfx_d
         change Cy.card + (if y ∈ A cL then 1 else 0) = (if y ∈ T then e.d2 y - 6 else e.d2 y - 5) at hfy_d
         change Cx.card + 2 <= e.d2 x - 4 at hsx2
         have hdx7 : 7 <= e.d2 x := (mfp hxP).2; have hdy7 : 7 <= e.d2 y := (mfp hyP).2
         have hx2 : 2 <= Cx.card := by rcases hxy_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact h1_ge2; exact h2_ge2
         have hy2 : 2 <= Cy.card := by rcases hxy_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact h2_ge2; exact h1_ge2
         have hsy1 : Cy.card + 1 <= e.d2 y - 4 := by split_ifs at hfy_d <;> omega
         have hxS : ∀ c ∈ Cx, x ∉ e.S c := fun c hc => not_mem_S_of_avail_pos e.L (e.S c) x (show 1 <= e.avail x c by have := hx_av c hc; omega)
         have hyS : ∀ c ∈ Cy, y ∉ e.S c := fun c hc => not_mem_S_of_avail_pos e.L (e.S c) y (show 1 <= e.avail y c by have := hy_av c hc; omega)
         have m0' : ∀ c : ↑(C0.erase c_b0), f0 c ∈ U v0 c.1 \ {x, y} := fun c => by
           rcases hxy_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact m0 c; rw [pair_comm]; exact m0 c
         by_cases hzx : ∃ c_bx ∈ Cx, U x c_bx = {v0, y}
         · obtain ⟨c_bx, hcbx_x, hcbx_eq⟩ := hzx
           have hy_nSbx : y ∉ e.S c_bx := (msdp (hcbx_eq ▸ mim (mss y))).2
           have hne : c_b0 ≠ c_bx := fun h => hcb0_nx (h ▸ hcbx_x)
           obtain ⟨fy, iy, my⟩ := hall_single (Cy.erase c_bx) (fun c => U y c \ {x})
             (fun c hc => hcard_sub1 hy_av x c (mme hc))
             (fun ca ha cb hb hne' => by
               have := hpair_sub1 y x ca cb (mfp (mme ha)).1 (mfp (mme hb)).1 hne'
               have hle : (Cy.erase c_bx).card <= Cy.card := clc (esub _ _); omega)
           obtain ⟨fx, ix, mx, _, dyx⟩ :=
             hall_three_seq_last (C0.erase c_b0) (Cy.erase c_bx) ((Cx.erase c_b0).erase c_bx)
               (fun c h0 _ hx' => absurd (minr ⟨mme h0, mme (mme hx')⟩) (by rw [h0x_emp]; exact nme _))
               f0 fy (fun c => U x c \ {v0, y})
               (fun c hc => by
                 have hb := hzero_big x v0 y h0y c_bx (mfp hcbx_x).1 hcbx_eq c (mfp (mme (mme hc))).1 (memp hc).1
                 rw [eenm hcb0_nx, ceom hcbx_x]; omega)
           exact mk_E3_2 e hrest A hAsub hAcap h0x.symm hxy h0y hPxy hx_av h0_av2 hy_av hLx0 hLxy
             c_b0 c_bx (mfp hcb0_0).1 (mfp hcbx_x).1 hne hcb0_ny hx_nSb0 (h0S c_b0 hcb0_0) (hxS c_bx hcbx_x) hy_nSbx
             fx f0 fy ix mx i0 m0' iy my
             (fun c h1 h0 => absurd (minr ⟨mme h0, mme (mme h1)⟩) (by rw [h0x_emp]; exact nme _))
             (fun c h1 h2 => (dyx c h2 h1).symm)
             (fun c h0 h2 => absurd (minr ⟨mme h0, mme h2⟩) (by rw [h0y_emp]; exact nme _))
         ·
           have hUx1 : ∀ c ∈ Cx, 1 <= (U x c \ {v0, y}).card := fun c hc => by
             have h2 := hU_card2 hx_av c hc; by_contra hlt
             exact hzx ⟨c, hc, eoscl (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega))) (by rw [cpair h0y]; exact h2)⟩
           obtain ⟨cxy, hcxy_in, hno_xy1⟩ : ∃ cxy ∈ Cx ∩ Cy, ∀ c ∈ ((Cx.erase c_b0).erase cxy) ∩ (Cy.erase cxy),
               2 <= (U x c \ {v0, y}).card \/ 2 <= (U y c \ {x}).card := by
             by_cases h8y : 8 <= e.d2 y
             · by_cases hs : ∃ c ∈ Cx ∩ Cy, (U y c \ {x}).card <= 1
               · obtain ⟨c, hc, hlt⟩ := hs; refine ⟨c, hc, fun k hk => Or.inr ?_⟩
                 have hu := hpair_sub1 y x c k (mfp (minp hc).2).1 (mfp (mme (minp hk).2)).1 (memp (minp hk).2).1.symm
                 have := cul (U y c \ {x}) (U y k \ {x}); omega
               · push Not at hs; obtain ⟨c, hc⟩ := hxy_ne
                 exact ⟨c, hc, fun k hk => Or.inr (hs k (minr ⟨mme (mme (minp hk).1), mme (minp hk).2⟩))⟩
             · by_cases h9x : 9 <= e.d2 x
               · by_cases hs : ∃ c ∈ Cx ∩ Cy, (U x c \ {v0, y}).card <= 1
                 · obtain ⟨c, hc, hlt⟩ := hs; refine ⟨c, hc, fun k hk => Or.inl ?_⟩
                   have hu := hpair_sub2 x v0 y c k (mfp (minp hc).1).1 (mfp (mme (mme (minp hk).1))).1 (memp (minp hk).2).1.symm
                   have := cul (U x c \ {v0, y}) (U x k \ {v0, y}); omega
                 · push Not at hs; obtain ⟨c, hc⟩ := hxy_ne
                   exact ⟨c, hc, fun k hk => Or.inl (hs k (minr ⟨mme (mme (minp hk).1), mme (minp hk).2⟩))⟩
               ·
                 obtain ⟨c, hc⟩ := hxy_ne; refine ⟨c, hc, fun k hk => ?_⟩
                 have h7y : e.d2 y = 7 := by omega
                 have h8x : e.d2 x = 8 := by omega
                 have hynA : y ∉ A cL := fun h => by rw [if_pos h, h7y] at hfy_d; split_ifs at hfy_d <;> omega
                 have hxnA : x ∉ A cL := by
                   by_contra hxA
                   have hynT : y ∉ T := fun h => by simp only [h, h7y, ↓reduceIte] at hfy_d; split_ifs at hfy_d <;> omega
                   have hxT : x ∈ T := by
                     rcases hT_spec with ⟨_, _, hall9⟩ | ⟨y2, hy2P, hsy2, hTeq, _, _⟩; have := hall9 hP3 y hyP; omega
                     have hsP : e.s ∈ ({x, v0, y} : (Finset (Fin 13))) := hPxy ▸ hTP hsT
                     have hyP' : y2 ∈ ({x, v0, y} : (Finset (Fin 13))) := hPxy ▸ hy2P
                     have hyT : y2 ∈ T := hTeq ▸ mim (mss _)
                     rcases mimp hsP with h1 | h1 <;> rcases mimp hyP' with h2 | h2
                     · exact h1 ▸ hsT
                     · exact h1 ▸ hsT
                     · exact h2 ▸ hyT
                     · rcases mimp h1 with h1' | h1' <;> rcases mimp h2 with h2' | h2'
                       · exact absurd (h1'.trans h2'.symm) hsy2
                       · exact absurd (msmp h2' ▸ hyT) hynT
                       · exact absurd (msmp h1' ▸ hsT) hynT
                       · exact absurd ((msmp h1').trans (msmp h2').symm) hsy2
                   rw [if_pos hxA, if_pos hxT, h8x] at hfx_d; omega
                 by_cases hxSL : x ∈ e.S cL
                 · right
                   have hy_nSL : y ∉ e.S cL := fun h => branchB_no_edge_in_ScL e hcLw hxy hxSL h hLxy
                   have hky := mme (minp hk).2
                   have hsup := hfy_s hy_nSL hynA k hky
                   have hcard : (U y k).card = e.avail y k := card_N2_sdiff_eq_avail e.L e.hlin y (e.S k) (hyS k hky)
                   have := csdi (U y k) {x}
                   have := clc (inter_subset_right : U y k ∩ {x} ⊆ {x}); rw [csing] at this; omega
                 · left
                   have hkx := mme (mme (minp hk).1)
                   have hsup := hfx_s hxSL hxnA k hkx
                   have hcard : (U x k).card = e.avail x k := card_N2_sdiff_eq_avail e.L e.hlin x (e.S k) (hxS k hkx)
                   have := csdi (U x k) ({v0, y} : (Finset (Fin 13)))
                   have := clc (inter_subset_right : U x k ∩ ({v0, y} : (Finset (Fin 13))) ⊆ ({v0, y} : (Finset (Fin 13)))); rw [cpair h0y] at this; omega
           have hcxy_x := (minp hcxy_in).1; have hcxy_y := (minp hcxy_in).2
           have hne : c_b0 ≠ cxy := fun h => hcb0_nx (h ▸ hcxy_x)
           obtain ⟨fx, fy, ix, mx, iy, my, dxy⟩ :=
             hall_two_general ((Cx.erase c_b0).erase cxy) (Cy.erase cxy) (fun c => U x c \ {v0, y}) (fun c => U y c \ {x})
               (fun c hc => hUx1 c (mme (mme hc)))
               (fun ca ha cb hb hne' => by
                 have := hpair_sub2 x v0 y ca cb (mfp (mme (mme ha))).1 (mfp (mme (mme hb))).1 hne'
                 rw [eenm hcb0_nx, ceom hcxy_x]; omega)
               (fun c hc => hcard_sub1 hy_av x c (mme hc))
               (fun ca ha cb hb hne' => by have := hpair_sub1 y x ca cb (mfp (mme ha)).1 (mfp (mme hb)).1 hne'; rw [ceom hcxy_y]; omega)
               (fun c hc ⟨hEq, h1⟩ => by rcases hno_xy1 c hc with h | h; omega; rw [hEq] at h1; omega)
           exact mk_E3_2 e hrest A hAsub hAcap h0x.symm hxy h0y hPxy hx_av h0_av2 hy_av hLx0 hLxy
             c_b0 cxy (mfp hcb0_0).1 (mfp hcxy_x).1 hne hcb0_ny hx_nSb0 (h0S c_b0 hcb0_0) (hxS cxy hcxy_x) (hyS cxy hcxy_y)
             fx f0 fy ix mx i0 m0' iy my
             (fun c h1 h0 => absurd (minr ⟨mme h0, mme (mme h1)⟩) (by rw [h0x_emp]; exact nme _))
             dxy (fun c h0 h2 => absurd (minr ⟨mme h0, mme h2⟩) (by rw [h0y_emp]; exact nme _))
     by_cases hs12 : C1.card + 2 <= e.d2 v1 - 4
     · exact hdo_x2 v1 v2 h01 h02 h12
         (by rw [hPeq]; ext w; simp only [mem_insert, mem_singleton]; exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl | rfl <;> simp⟩)
         (by rw [pair_comm]; exact hL01) hL12 h1_av2 h2_av2 h01_emp h02_emp h12_ne hcb0_n1 hcb0_n2 h1_nSb0 hs12 (Or.inl ⟨rfl, rfl⟩)
     · by_cases hs22 : C2.card + 2 <= e.d2 v2 - 4
       · exact hdo_x2 v2 v1 h02 h01 h12.symm
           (by rw [hPeq]; ext w; simp only [mem_insert, mem_singleton]; exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl | rfl <;> simp⟩)
           (by rw [pair_comm]; exact hL02) (by rw [pair_comm]; exact hL12) h2_av2 h1_av2 h02_emp h01_emp (by rw [inter_comm]; exact h12_ne) hcb0_n2 hcb0_n1 h2_nSb0 hs22 (Or.inr ⟨rfl, rfl⟩)
       ·
         have h1nT : v1 ∉ T := fun h => hs12 (by split_ifs at hf1_deg <;> omega)
         have h2nT : v2 ∉ T := fun h => hs22 (by split_ifs at hf2_deg <;> omega)
         have h1nA : v1 ∉ A cL := fun h => hs12 (by split_ifs at hf1_deg <;> omega)
         have h2nA : v2 ∉ A cL := fun h => hs22 (by split_ifs at hf2_deg <;> omega)
         have ⟨hd19, hd29⟩ : e.d2 v1 = 9 /\ e.d2 v2 = 9 := by
           rcases hT_spec with ⟨_, _, hall9⟩ | ⟨y2, hy2P, hsy2, hTeq, _, _⟩
           · exact ⟨hall9 hP3 v1 h1P, hall9 hP3 v2 h2P⟩
           · have hsP : e.s ∈ ({v0, v1, v2} : (Finset (Fin 13))) := hPeq ▸ hTP hsT
             have hyP : y2 ∈ ({v0, v1, v2} : (Finset (Fin 13))) := hPeq ▸ hy2P
             have hyT : y2 ∈ T := hTeq ▸ mim (mss _)
             have hs0 : e.s = v0 := by
               rcases mimp hsP with h | h; exact h
               rcases mimp h with h' | h'; exact absurd (h' ▸ hsT) h1nT; exact absurd (msmp h' ▸ hsT) h2nT
             have hy0 : y2 = v0 := by
               rcases mimp hyP with h | h; exact h
               rcases mimp h with h' | h'; exact absurd (h' ▸ hyT) h1nT; exact absurd (msmp h' ▸ hyT) h2nT
             exact absurd (hs0.trans hy0.symm) hsy2
         have hC1_4 : C1.card = 4 := by rw [if_neg h1nA, if_neg h1nT, hd19] at hf1_deg; omega
         have hC2_4 : C2.card = 4 := by rw [if_neg h2nA, if_neg h2nT, hd29] at hf2_deg; omega
         have hEq12 : C1 = C2 := by
           have hR6 : R.card = 6 := by rw [ceom (mem_univ cL), cuniv, cfin]
           have hdj : Disjoint C0 (C1 ∪ C2) := dlp fun c h0 h1 => by
             rcases mump h1 with h | h
             · exact nme c (h01_emp ▸ minr ⟨h0, h⟩)
             · exact nme c (h02_emp ▸ minr ⟨h0, h⟩)
           have hle6 : (C0 ∪ (C1 ∪ C2)).card <= 6 := (clc (usub (fsub _ _) (usub (fsub _ _) (fsub _ _)))).trans hR6.le
           rw [cuod hdj] at hle6
           exact (eoscl subset_union_left (by omega)).trans (eoscl subset_union_right (by omega)).symm
         have hsup_y : ∀ (x y : Fin 13) (h0x : v0 ≠ x) (h0y : v0 ≠ y) (hxy : x ≠ y)
             (hPxy : e.P = {x, v0, y}) (hLx0 : ({x, v0} : (Finset (Fin 13))) ∈ e.L) (hLxy : ({x, y} : (Finset (Fin 13))) ∈ e.L)
             (hx_av : ∀ c ∈ R.filter fun c => x ∈ A c, 2 <= e.avail x c)
             (hy_av : ∀ c ∈ R.filter fun c => y ∈ A c, 2 <= e.avail y c)
             (h0x_emp : C0 ∩ (R.filter fun c => x ∈ A c) = ∅) (h0y_emp : C0 ∩ (R.filter fun c => y ∈ A c) = ∅)
             (hcb0_nx : c_b0 ∉ R.filter fun c => x ∈ A c) (hcb0_ny : c_b0 ∉ R.filter fun c => y ∈ A c)
             (hx_nSb0 : x ∉ e.S c_b0) (hy_sup : ∀ c ∈ R.filter fun c => y ∈ A c, 5 <= e.avail y c)
             (hxy_eq : (x = v1 /\ y = v2) \/ (x = v2 /\ y = v1)),
             ∃ N_base : Fin 7 -> Finset (Finset (Fin 13)),
               (∀ c, N_base c ⊆ e.L.filter fun z => z.card = 2) /\
               (∀ c, ∀ e₁ ∈ N_base c, ∀ e₂ ∈ N_base c, e₁ ≠ e₂ -> Disjoint e₁ e₂) /\
               (∀ c, ∀ z ∈ N_base c, Disjoint z (e.S c)) /\
               (∀ c₁ c₂, c₁ ≠ c₂ -> Disjoint (N_base c₁) (N_base c₂)) /\
               (∀ c, c ∉ R -> N_base c = ∅) /\
               (∀ c ∈ R, ∀ u ∈ A c, ∃ z ∈ N_base c, u ∈ z) :=
           fun x y h0x h0y hxy hPxy hLx0 hLxy hx_av hy_av h0x_emp h0y_emp hcb0_nx hcb0_ny hx_nSb0 hy_sup hxy_eq => by
             let Cx := R.filter fun c => x ∈ A c
             let Cy := R.filter fun c => y ∈ A c
             have hCx4 : Cx.card = 4 := by rcases hxy_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hC1_4; exact hC2_4
             have hCy4 : Cy.card = 4 := by rcases hxy_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hC2_4; exact hC1_4
             have hEqxy : Cx = Cy := by rcases hxy_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hEq12; exact hEq12.symm
             have hdx9 : e.d2 x = 9 := by rcases hxy_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hd19; exact hd29
             have hxS : ∀ c ∈ Cx, x ∉ e.S c := fun c hc => not_mem_S_of_avail_pos e.L (e.S c) x (show 1 <= e.avail x c by have := hx_av c hc; omega)
             have hyS : ∀ c ∈ Cy, y ∉ e.S c := fun c hc => not_mem_S_of_avail_pos e.L (e.S c) y (show 1 <= e.avail y c by have := hy_av c hc; omega)
             have m0' : ∀ c : ↑(C0.erase c_b0), f0 c ∈ U v0 c.1 \ {x, y} := fun c => by
               rcases hxy_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact m0 c; rw [pair_comm]; exact m0 c
             obtain ⟨cxy, hcxy_x, hUx1⟩ : ∃ cxy ∈ Cx, ∀ c ∈ Cx.erase cxy, 1 <= (U x c \ {v0, y}).card := by
               by_cases hzx : ∃ c ∈ Cx, U x c = {v0, y}
               · obtain ⟨c, hc, heq⟩ := hzx; refine ⟨c, hc, fun k hk => ?_⟩
                 have := hzero_big x v0 y h0y c (mfp hc).1 heq k (mfp (mme hk)).1 (memp hk).1; omega
               · obtain ⟨c, hc⟩ := cp_p (by omega : 0 < Cx.card)
                 refine ⟨c, hc, fun k hk => ?_⟩
                 have h2 := hU_card2 hx_av k (mme hk); by_contra hlt
                 exact hzx ⟨k, mme hk, eoscl (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega))) (by rw [cpair h0y]; exact h2)⟩
             have hcxy_y : cxy ∈ Cy := hEqxy ▸ hcxy_x
             have hne : c_b0 ≠ cxy := fun h => hcb0_nx (h ▸ hcxy_x)
             obtain ⟨fx, ix, mx⟩ := hall_single ((Cx.erase c_b0).erase cxy) (fun c => U x c \ {v0, y})
               (fun c hc => hUx1 c (memr ⟨(memp hc).1, mme (mme hc)⟩))
               (fun ca ha cb hb hne' => by
                 have := hpair_sub2 x v0 y ca cb (mfp (mme (mme ha))).1 (mfp (mme (mme hb))).1 hne'
                 rw [eenm hcb0_nx, ceom hcxy_x, hCx4, hdx9] at *; omega)
             obtain ⟨fy, iy, my, dxy, _⟩ :=
               hall_three_seq_last ((Cx.erase c_b0).erase cxy) (C0.erase c_b0) (Cy.erase cxy)
                 (fun c hx' h0 _ => absurd (minr ⟨mme h0, mme (mme hx')⟩) (by rw [h0x_emp]; exact nme _))
                 fx f0 (fun c => U y c \ {x})
                 (fun c hc => by
                   have hsup := hy_sup c (mme hc)
                   have hcard : (U y c).card = e.avail y c := card_N2_sdiff_eq_avail e.L e.hlin y (e.S c) (hyS c (mme hc))
                   have := csdi (U y c) {x}
                   have := clc (inter_subset_right : U y c ∩ {x} ⊆ {x}); rw [csing] at this
                   rw [ceom hcxy_y, hCy4]; omega)
             exact mk_E3_2 e hrest A hAsub hAcap h0x.symm hxy h0y hPxy hx_av h0_av2 hy_av hLx0 hLxy
               c_b0 cxy (mfp hcb0_0).1 (mfp hcxy_x).1 hne hcb0_ny hx_nSb0 (h0S c_b0 hcb0_0) (hxS cxy hcxy_x) (hyS cxy hcxy_y)
               fx f0 fy ix mx i0 m0' iy my
               (fun c h1 h0 => absurd (minr ⟨mme h0, mme (mme h1)⟩) (by rw [h0x_emp]; exact nme _))
               dxy (fun c h0 h2 => absurd (minr ⟨mme h0, mme h2⟩) (by rw [h0y_emp]; exact nme _))
         by_cases h1SL : v1 ∈ e.S cL
         · have h2nSL : v2 ∉ e.S cL := fun h => branchB_no_edge_in_ScL e hcLw h12 h1SL h hL12
           exact hsup_y v1 v2 h01 h02 h12
             (by rw [hPeq]; ext w; simp only [mem_insert, mem_singleton]; exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl | rfl <;> simp⟩)
             (by rw [pair_comm]; exact hL01) hL12 h1_av2 h2_av2 h01_emp h02_emp hcb0_n1 hcb0_n2 h1_nSb0
             (fun c hc => by have := hf2_sup h2nSL h2nA c hc; omega) (Or.inl ⟨rfl, rfl⟩)
         · exact hsup_y v2 v1 h02 h01 h12.symm
             (by rw [hPeq]; ext w; simp only [mem_insert, mem_singleton]; exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl | rfl <;> simp⟩)
             (by rw [pair_comm]; exact hL02) (by rw [pair_comm]; exact hL12) h2_av2 h1_av2 h02_emp h01_emp hcb0_n2 hcb0_n1 h2_nSb0
             (fun c hc => by have := hf1_sup h1SL h1nA c hc; omega) (Or.inr ⟨rfl, rfl⟩)
   ·
     have hU0_1 : ∀ c ∈ C0, 1 <= (U v0 c \ {v1, v2}).card := fun c hc => by
       have h2 := hU_card2 h0_av2 c hc; by_contra hlt
       exact hz0 ⟨c, hc, eoscl (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega))) (by rw [cpair h12]; exact h2)⟩
     obtain ⟨f0, i0, m0⟩ := hall_single C0 (fun c => U v0 c \ {v1, v2}) hU0_1
       (fun ca ha cb hb hne => by have := hpair_sub2 v0 v1 v2 ca cb (mfp ha).1 (mfp hb).1 hne; omega)
     obtain ⟨c12, hc12_in, hno12⟩ : ∃ c12 ∈ C1 ∩ C2, ∀ c ∈ (C1.erase c12) ∩ (C2.erase c12),
         2 <= (U v1 c \ {v2}).card \/ 2 <= (U v2 c \ {v1}).card := by
       rcases h8_12 with h81 | h82
       · by_cases hs : ∃ c ∈ C1 ∩ C2, (U v1 c \ {v2}).card <= 1
         · obtain ⟨c, hc, hlt⟩ := hs; refine ⟨c, hc, fun k hk => Or.inl ?_⟩
           have hu := hpair_sub1 v1 v2 c k (mfp (minp hc).1).1 (mfp (mme (minp hk).1)).1 (memp (minp hk).1).1.symm
           have := cul (U v1 c \ {v2}) (U v1 k \ {v2}); omega
         · push Not at hs; obtain ⟨c, hc⟩ := h12_ne
           exact ⟨c, hc, fun k hk => Or.inl (hs k (minr ⟨mme (minp hk).1, mme (minp hk).2⟩))⟩
       · by_cases hs : ∃ c ∈ C1 ∩ C2, (U v2 c \ {v1}).card <= 1
         · obtain ⟨c, hc, hlt⟩ := hs; refine ⟨c, hc, fun k hk => Or.inr ?_⟩
           have hu := hpair_sub1 v2 v1 c k (mfp (minp hc).2).1 (mfp (mme (minp hk).2)).1 (memp (minp hk).2).1.symm
           have := cul (U v2 c \ {v1}) (U v2 k \ {v1}); omega
         · push Not at hs; obtain ⟨c, hc⟩ := h12_ne
           exact ⟨c, hc, fun k hk => Or.inr (hs k (minr ⟨mme (minp hk).1, mme (minp hk).2⟩))⟩
     have hc12_1 := (minp hc12_in).1; have hc12_2 := (minp hc12_in).2
     have hc12_n0 : c12 ∉ C0 := fun h => nme c12 (h01_emp ▸ minr ⟨h, hc12_1⟩)
     obtain ⟨f1, f2, i1, m1, i2, m2, d12⟩ :=
       hall_two_general (C1.erase c12) (C2.erase c12) (fun c => U v1 c \ {v2}) (fun c => U v2 c \ {v1})
         (fun c hc => hcard_sub1 h1_av2 v2 c (mme hc))
         (fun ca ha cb hb hne => by have := hpair_sub1 v1 v2 ca cb (mfp (mme ha)).1 (mfp (mme hb)).1 hne; rw [ceom hc12_1]; omega)
         (fun c hc => hcard_sub1 h2_av2 v1 c (mme hc))
         (fun ca ha cb hb hne => by have := hpair_sub1 v2 v1 ca cb (mfp (mme ha)).1 (mfp (mme hb)).1 hne; rw [ceom hc12_2]; omega)
         (fun c hc ⟨hEq, h1⟩ => by rcases hno12 c hc with h | h; omega; rw [hEq] at h1; omega)
     exact mk_E3_1 e hrest A hAsub hAcap h01 h02 h12 hPeq h0_av2 h1_av2 h2_av2 hL12 h01_emp h02_emp
       c12 (mfp hc12_1).1 hc12_n0 (h1S c12 hc12_1) (h2S c12 hc12_2)
       f0 f1 f2 i0 (fun c => (msdp (m0 c)).1) (fun c h => (msdp (m0 c)).2 (h ▸ mim (mss _)))
       i1 (fun c => (msdp (m1 c)).1) (fun c h => (msdp (m1 c)).2 (h ▸ mss _))
       i2 (fun c => (msdp (m2 c)).1) (fun c h => (msdp (m2 c)).2 (h ▸ mss _))
       (fun c0 _ h => (msdp (m0 c0)).2 (h.1 ▸ mis _ _)) d12
 ·
   have h0nT : v0 ∉ T := fun h => hs02 (by split_ifs at hf0_deg <;> omega)
   have h0nA : v0 ∉ A cL := fun h => hs02 (by split_ifs at hf0_deg <;> omega)
   have ⟨hs12, hs22⟩ : C1.card + 2 <= e.d2 v1 - 4 /\ C2.card + 2 <= e.d2 v2 - 4 := by
     rcases hT_spec with ⟨_, _, hall9⟩ | ⟨y2, hy2P, hsy2, hTeq, _, _⟩
     · have hd09 := hall9 hP3 v0 h0P; have hd19 := hall9 hP3 v1 h1P; have hd29 := hall9 hP3 v2 h2P
       have hC0_4 : C0.card = 4 := by rw [if_neg h0nA, if_neg h0nT, hd09] at hf0_deg; omega
       have hR6 : R.card = 6 := by rw [ceom (mem_univ cL), cuniv, cfin]
       have hdj : Disjoint C0 (C1 ∪ C2) := dlp fun c h0 h1 => by
         rcases mump h1 with h | h; exact nme c (h01_emp ▸ minr ⟨h0, h⟩); exact nme c (h02_emp ▸ minr ⟨h0, h⟩)
       have hle6 : (C0 ∪ (C1 ∪ C2)).card <= 6 := (clc (usub (fsub _ _) (usub (fsub _ _) (fsub _ _)))).trans hR6.le
       rw [cuod hdj] at hle6
       have h1 := clc (subset_union_left : C1 ⊆ C1 ∪ C2); have h2 := clc (subset_union_right : C2 ⊆ C1 ∪ C2); omega
     · have hsP : e.s ∈ ({v0, v1, v2} : (Finset (Fin 13))) := hPeq ▸ hTP hsT
       have hyP : y2 ∈ ({v0, v1, v2} : (Finset (Fin 13))) := hPeq ▸ hy2P
       have hyT : y2 ∈ T := hTeq ▸ mim (mss _)
       have h12T : v1 ∈ T /\ v2 ∈ T := by
         rcases mimp hsP with h1 | h1 <;> rcases mimp hyP with h2 | h2
         · exact absurd (h1 ▸ hsT) h0nT
         · exact absurd (h1 ▸ hsT) h0nT
         · exact absurd (h2 ▸ hyT) h0nT
         · rcases mimp h1 with h1' | h1' <;> rcases mimp h2 with h2' | h2'
           · exact absurd (h1'.trans h2'.symm) hsy2
           · exact ⟨h1' ▸ hsT, msmp h2' ▸ hyT⟩
           · exact ⟨h2' ▸ hyT, msmp h1' ▸ hsT⟩
           · exact absurd ((msmp h1').trans (msmp h2').symm) hsy2
       exact ⟨by simp only [h12T.1, ↓reduceIte] at hf1_deg; split_ifs at hf1_deg <;> omega,
         by simp only [h12T.2, ↓reduceIte] at hf2_deg; split_ifs at hf2_deg <;> omega⟩
   obtain ⟨f0, i0, m0⟩ := hall_single C0 (fun c => U v0 c \ {v2})
     (fun c hc => hcard_sub1 h0_av2 v2 c hc)
     (fun ca ha cb hb hne => by have := hpair_sub1 v0 v2 ca cb (mfp ha).1 (mfp hb).1 hne; omega)
   by_cases hz1 : ∃ c_b1 ∈ C1, U v1 c_b1 = {v0, v2}
   · obtain ⟨c_b1, hcb1_1, hcb1_eq⟩ := hz1
     have hcb1_n0 : c_b1 ∉ C0 := fun h => nme c_b1 (h01_emp ▸ minr ⟨h, hcb1_1⟩)
     have h2_nSb1 : v2 ∉ e.S c_b1 := (msdp (hcb1_eq ▸ mim (mss v2))).2
     obtain ⟨f2, i2, m2⟩ := hall_single (C2.erase c_b1) (fun c => U v2 c \ {v1})
       (fun c hc => hcard_sub1 h2_av2 v1 c (mme hc))
       (fun ca ha cb hb hne => by
         have := hpair_sub1 v2 v1 ca cb (mfp (mme ha)).1 (mfp (mme hb)).1 hne
         have hle : (C2.erase c_b1).card <= C2.card := clc (esub _ _); omega)
     obtain ⟨f1, i1, m1, _, d21⟩ :=
       hall_three_seq_last C0 (C2.erase c_b1) (C1.erase c_b1)
         (fun c h0 _ h1 => absurd (minr ⟨h0, mme h1⟩) (by rw [h01_emp]; exact nme _))
         f0 f2 (fun c => U v1 c \ {v0, v2})
         (fun c hc => by
           have hb := hzero_big v1 v0 v2 h02 c_b1 (mfp hcb1_1).1 hcb1_eq c (mfp (mme hc)).1 (memp hc).1
           rw [ceom hcb1_1]; omega)
     exact mk_E3_1 e hrest A hAsub hAcap h01 h02 h12 hPeq h0_av2 h1_av2 h2_av2 hL12 h01_emp h02_emp
       c_b1 (mfp hcb1_1).1 hcb1_n0 (h1S c_b1 hcb1_1) h2_nSb1
       f0 f1 f2 i0 (fun c => (msdp (m0 c)).1) (fun c h => (msdp (m0 c)).2 (h ▸ mss _))
       i1 (fun c => (msdp (m1 c)).1) (fun c h => (msdp (m1 c)).2 (h ▸ mim (mss _)))
       i2 (fun c => (msdp (m2 c)).1) (fun c h => (msdp (m2 c)).2 (h ▸ mss _))
       (fun _ c1 h => (msdp (m1 c1)).2 (h.2 ▸ mis _ _)) (fun c h1 h2 => (d21 c h2 h1).symm)
   ·
     have hU1_1 : ∀ c ∈ C1, 1 <= (U v1 c \ {v0, v2}).card := fun c hc => by
       have h2 := hU_card2 h1_av2 c hc; by_contra hlt
       exact hz1 ⟨c, hc, eoscl (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega))) (by rw [cpair h02]; exact h2)⟩
     have h82 : 8 <= e.d2 v2 := by omega
     obtain ⟨c12, hc12_in, hU2_ge2⟩ : ∃ c12 ∈ C1 ∩ C2, ∀ c ∈ (C1.erase c12) ∩ (C2.erase c12), 2 <= (U v2 c \ {v1}).card := by
       by_cases hs : ∃ c ∈ C1 ∩ C2, (U v2 c \ {v1}).card <= 1
       · obtain ⟨c, hc, hlt⟩ := hs; refine ⟨c, hc, fun k hk => ?_⟩
         have hu := hpair_sub1 v2 v1 c k (mfp (minp hc).2).1 (mfp (mme (minp hk).2)).1 (memp (minp hk).2).1.symm
         have := cul (U v2 c \ {v1}) (U v2 k \ {v1}); omega
       · push Not at hs; obtain ⟨c, hc⟩ := h12_ne
         exact ⟨c, hc, fun k hk => hs k (minr ⟨mme (minp hk).1, mme (minp hk).2⟩)⟩
     have hc12_1 := (minp hc12_in).1; have hc12_2 := (minp hc12_in).2
     have hc12_n0 : c12 ∉ C0 := fun h => nme c12 (h01_emp ▸ minr ⟨h, hc12_1⟩)
     obtain ⟨f1, f2, i1, m1, i2, m2, d12⟩ :=
       hall_two_general (C1.erase c12) (C2.erase c12) (fun c => U v1 c \ {v0, v2}) (fun c => U v2 c \ {v1})
         (fun c hc => hU1_1 c (mme hc))
         (fun ca ha cb hb hne => by have := hpair_sub2 v1 v0 v2 ca cb (mfp (mme ha)).1 (mfp (mme hb)).1 hne; rw [ceom hc12_1]; omega)
         (fun c hc => hcard_sub1 h2_av2 v1 c (mme hc))
         (fun ca ha cb hb hne => by have := hpair_sub1 v2 v1 ca cb (mfp (mme ha)).1 (mfp (mme hb)).1 hne; rw [ceom hc12_2]; omega)
         (fun c hc ⟨hEq, h1⟩ => by have := hU2_ge2 c hc; rw [hEq] at h1; omega)
     exact mk_E3_1 e hrest A hAsub hAcap h01 h02 h12 hPeq h0_av2 h1_av2 h2_av2 hL12 h01_emp h02_emp
       c12 (mfp hc12_1).1 hc12_n0 (h1S c12 hc12_1) (h2S c12 hc12_2)
       f0 f1 f2 i0 (fun c => (msdp (m0 c)).1) (fun c h => (msdp (m0 c)).2 (h ▸ mss _))
       i1 (fun c => (msdp (m1 c)).1) (fun c h => (msdp (m1 c)).2 (h ▸ mim (mss _)))
       i2 (fun c => (msdp (m2 c)).1) (fun c h => (msdp (m2 c)).2 (h ▸ mss _))
       (fun _ c1 h => (msdp (m1 c1)).2 (h.2 ▸ mis _ _)) d12
lemma deg2_main_E3 (e : P3Env)
   {cL : Fin 7} (hcLw : e.w cL <= 4)
   (hrest : ∀ c : Fin 7, c ≠ cL -> e.m c = 2 /\ 6 <= e.w c /\ e.w c <= 8 /\ cap1 e c = 2)
   (T : (Finset (Fin 13))) (hTP : T ⊆ e.P) (hsT : e.s ∈ T)
   (hT_spec :
     (T = {e.s} /\ (∀ v ∈ e.P, v ≠ e.s -> 8 <= e.d2 v) /\ (e.P.card = 3 -> ∀ v ∈ e.P, e.d2 v = 9)) \/
     (∃ y2 ∈ e.P, e.s ≠ y2 /\ T = {e.s, y2} /\
       (e.d2 e.s = 7 \/ e.d2 y2 = 7 \/ (univ.filter fun u : Fin 13 => u ∉ e.P /\ e.d4 u = 0).card <= 1) /\
       True))
   (A : Fin 7 -> (Finset (Fin 13))) (hAsub : ∀ c, A c ⊆ e.P) (hAcap : ∀ c, (A c).card <= cap1 e c)
   (hAdeg : ∀ v ∈ e.P, (univ.filter fun c : Fin 7 => v ∈ A c).card = (if v ∈ T then e.d2 v - 6 else e.d2 v - 5))
   (hAphi : ∀ v ∈ e.P, ∀ j1 j2 : Fin 7, j1 ≠ j2 ->
     v ∈ A j1 -> 1 <= e.avail v j2 -> v ∉ A j2 -> (A j2).card + 1 <= cap1 e j2 ->
     (A j1).card + 100 * e.avail v j2 <= ((A j2).card + 1) + 100 * e.avail v j1)
   {v0 v1 v2 : Fin 13} (h01 : v0 ≠ v1) (h02 : v0 ≠ v2) (h12 : v1 ≠ v2)
   (hPeq : e.P = {v0, v1, v2})
   (h0_ge2 : 2 <= ((univ.erase cL).filter fun c => v0 ∈ A c).card)
   (h1_ge2 : 2 <= ((univ.erase cL).filter fun c => v1 ∈ A c).card)
   (h2_ge2 : 2 <= ((univ.erase cL).filter fun c => v2 ∈ A c).card)
   (h0_av2 : ∀ c ∈ (univ.erase cL).filter fun c => v0 ∈ A c, 2 <= e.avail v0 c)
   (h1_av2 : ∀ c ∈ (univ.erase cL).filter fun c => v1 ∈ A c, 2 <= e.avail v1 c)
   (h2_av2 : ∀ c ∈ (univ.erase cL).filter fun c => v2 ∈ A c, 2 <= e.avail v2 c)
   (hL01 : ({v0, v1} : (Finset (Fin 13))) ∈ e.L) (hL02 : ({v0, v2} : (Finset (Fin 13))) ∈ e.L) (hL12 : ({v1, v2} : (Finset (Fin 13))) ∈ e.L) :
   ∃ N_base : Fin 7 -> Finset (Finset (Fin 13)),
     (∀ c, N_base c ⊆ e.L.filter fun z => z.card = 2) /\
     (∀ c, ∀ e₁ ∈ N_base c, ∀ e₂ ∈ N_base c, e₁ ≠ e₂ -> Disjoint e₁ e₂) /\
     (∀ c, ∀ z ∈ N_base c, Disjoint z (e.S c)) /\
     (∀ c₁ c₂, c₁ ≠ c₂ -> Disjoint (N_base c₁) (N_base c₂)) /\
     (∀ c, c ∉ (univ.erase cL) -> N_base c = ∅) /\
     (∀ c ∈ (univ.erase cL), ∀ x ∈ A c, ∃ z ∈ N_base c, x ∈ z) := by
 let R := (univ : Finset (Fin 7)).erase cL
 let C0 := R.filter fun c => v0 ∈ A c
 let C1 := R.filter fun c => v1 ∈ A c
 let C2 := R.filter fun c => v2 ∈ A c
 let N2 : Fin 13 -> (Finset (Fin 13)) := fun v => (e.L.filter fun z => z.card = 2 /\ v ∈ z).biUnion fun z => z.erase v
 let U : Fin 13 -> Fin 7 -> (Finset (Fin 13)) := fun v c => N2 v \ e.S c
 have hP3 : e.P.card = 3 := by
   rw [hPeq, cinm (by simp only [mem_insert, mem_singleton, h01, h02, or_self, not_false_eq_true]), cpair h12]
 have h1e_s2 : ∀ (a b d : Fin 13), e.P = {a, b, d} -> a ≠ b -> a ≠ d -> b ≠ d ->
     (R.filter fun c => b ∈ A c) ∩ (R.filter fun c => d ∈ A c) = ∅ ->
     (R.filter fun c => b ∈ A c).card + 2 <= e.d2 b - 4 \/ (R.filter fun c => d ∈ A c).card + 2 <= e.d2 d - 4 :=
   fun a b d hP' hab had hbd hbd_emp => by
     have hbP : b ∈ e.P := hP' ▸ mim (mis _ _)
     have hdP : d ∈ e.P := hP' ▸ mim (mim (mss _))
     have ⟨hfb_d, _⟩ := branchB_vertex_facts e hcLw T A hAsub hAdeg hAphi hbP
     have ⟨hfd_d, _⟩ := branchB_vertex_facts e hcLw T A hAsub hAdeg hAphi hdP
     change (R.filter fun c => b ∈ A c).card + (if b ∈ A cL then 1 else 0) = (if b ∈ T then e.d2 b - 6 else e.d2 b - 5) at hfb_d
     change (R.filter fun c => d ∈ A c).card + (if d ∈ A cL then 1 else 0) = (if d ∈ T then e.d2 d - 6 else e.d2 d - 5) at hfd_d
     have hdb7 : 7 <= e.d2 b := (mfp hbP).2; have hdd7 : 7 <= e.d2 d := (mfp hdP).2
     rcases hT_spec with ⟨_, _, hall9⟩ | ⟨y2, hy2P, hsy2, hTeq, _, _⟩
     · have hdb9 := hall9 hP3 b hbP; have hdd9 := hall9 hP3 d hdP
       have hR6 : R.card = 6 := by rw [ceom (mem_univ cL), cuniv, cfin]
       have hle6 : ((R.filter fun c => b ∈ A c) ∪ (R.filter fun c => d ∈ A c)).card <= 6 :=
         (clc (usub (fsub _ _) (fsub _ _))).trans hR6.le
       rw [cuod (disjoint_iff_inter_eq_empty.mpr hbd_emp)] at hle6
       by_cases h1 : (R.filter fun c => b ∈ A c).card + 2 <= e.d2 b - 4; exact Or.inl h1
       right; omega
     · have hsP : e.s ∈ ({a, b, d} : (Finset (Fin 13))) := hP' ▸ hTP hsT
       have hyP : y2 ∈ ({a, b, d} : (Finset (Fin 13))) := hP' ▸ hy2P
       have hyT : y2 ∈ T := hTeq ▸ mim (mss _)
       have hbdT : b ∈ T \/ d ∈ T := by
         rcases mimp hsP with h1 | h1 <;> rcases mimp hyP with h2 | h2
         · exact absurd (h1.trans h2.symm) hsy2
         · rcases mimp h2 with h2' | h2'; exact Or.inl (h2' ▸ hyT); exact Or.inr (msmp h2' ▸ hyT)
         · rcases mimp h1 with h1' | h1'; exact Or.inl (h1' ▸ hsT); exact Or.inr (msmp h1' ▸ hsT)
         · rcases mimp h1 with h1' | h1'; exact Or.inl (h1' ▸ hsT); exact Or.inr (msmp h1' ▸ hsT)
       rcases hbdT with hbT | hdT
       · left; simp only [hbT, ↓reduceIte] at hfb_d; split_ifs at hfb_d <;> omega
       · right; simp only [hdT, ↓reduceIte] at hfd_d; split_ifs at hfd_d <;> omega
 by_cases h01_ne : (C0 ∩ C1).Nonempty
 · by_cases h02_ne : (C0 ∩ C2).Nonempty
   · by_cases h12_ne : (C1 ∩ C2).Nonempty
     · exact deg2_main_E3_case4 e hcLw hrest T hTP hsT hT_spec A hAsub hAcap hAdeg hAphi h01 h02 h12 hPeq
         h0_ge2 h1_ge2 h2_ge2 h0_av2 h1_av2 h2_av2 hL01 hL02 hL12 h01_ne h02_ne h12_ne
     · have h12_emp : C1 ∩ C2 = ∅ := not_nonempty_iff_eq_empty.mp h12_ne
       rcases h1e_s2 v0 v1 v2 hPeq h01 h02 h12 h12_emp with hs12 | hs22
       · exact deg2_main_E3_case3 e hcLw hrest T hTP hsT hT_spec A hAsub hAcap hAdeg hAphi h01 h02 h12 hPeq
           h0_ge2 h1_ge2 h2_ge2 h0_av2 h1_av2 h2_av2 hL01 hL02 hL12 h01_ne h02_ne h12_emp hs12
       · exact deg2_main_E3_case3 e hcLw hrest T hTP hsT hT_spec A hAsub hAcap hAdeg hAphi h02 h01 h12.symm
           (by rw [hPeq]; ext w; simp only [mem_insert, mem_singleton]; exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl | rfl <;> simp⟩)
           h0_ge2 h2_ge2 h1_ge2 h0_av2 h2_av2 h1_av2 hL02 hL01 (by rw [pair_comm]; exact hL12) h02_ne h01_ne (by rw [inter_comm]; exact h12_emp) hs22
   · have h02_emp : C0 ∩ C2 = ∅ := not_nonempty_iff_eq_empty.mp h02_ne
     by_cases h12_ne : (C1 ∩ C2).Nonempty
     · have hP102 : e.P = {v1, v0, v2} := by rw [hPeq]; ext w; simp only [mem_insert, mem_singleton]; exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl | rfl <;> simp⟩
       rcases h1e_s2 v1 v0 v2 hP102 h01.symm h12 h02 h02_emp with hs02 | hs22
       · exact deg2_main_E3_case3 e hcLw hrest T hTP hsT hT_spec A hAsub hAcap hAdeg hAphi h01.symm h12 h02 hP102
           h1_ge2 h0_ge2 h2_ge2 h1_av2 h0_av2 h2_av2 (by rw [pair_comm]; exact hL01) hL12 hL02 (by rw [inter_comm]; exact h01_ne) h12_ne h02_emp hs02
       · exact deg2_main_E3_case3 e hcLw hrest T hTP hsT hT_spec A hAsub hAcap hAdeg hAphi h12 h01.symm h02.symm
           (by rw [hPeq]; ext w; simp only [mem_insert, mem_singleton]; exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl | rfl <;> simp⟩)
           h1_ge2 h2_ge2 h0_ge2 h1_av2 h2_av2 h0_av2 hL12 (by rw [pair_comm]; exact hL01) (by rw [pair_comm]; exact hL02) h12_ne (by rw [inter_comm]; exact h01_ne) (by rw [inter_comm]; exact h02_emp) hs22
     · exact deg2_main_E3_case2 e hcLw hrest T hTP hsT hT_spec A hAsub hAcap hAdeg hAphi h02.symm h12.symm h01
         (by rw [hPeq]; ext w; simp only [mem_insert, mem_singleton]; exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl | rfl <;> simp⟩)
         h2_ge2 h0_ge2 h1_ge2 h2_av2 h0_av2 h1_av2 (by rw [pair_comm]; exact hL02) (by rw [pair_comm]; exact hL12) hL01
         (by rw [inter_comm]; exact h02_emp) (by rw [inter_comm]; exact not_nonempty_iff_eq_empty.mp h12_ne) h01_ne
 · have h01_emp : C0 ∩ C1 = ∅ := not_nonempty_iff_eq_empty.mp h01_ne
   by_cases h02_ne : (C0 ∩ C2).Nonempty
   · by_cases h12_ne : (C1 ∩ C2).Nonempty
     · have hP201 : e.P = {v2, v0, v1} := by rw [hPeq]; ext w; simp only [mem_insert, mem_singleton]; exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl | rfl <;> simp⟩
       rcases h1e_s2 v2 v0 v1 hP201 h02.symm h12.symm h01 h01_emp with hs02 | hs12
       · exact deg2_main_E3_case3 e hcLw hrest T hTP hsT hT_spec A hAsub hAcap hAdeg hAphi h02.symm h12.symm h01 hP201
           h2_ge2 h0_ge2 h1_ge2 h2_av2 h0_av2 h1_av2 (by rw [pair_comm]; exact hL02) (by rw [pair_comm]; exact hL12) hL01
           (by rw [inter_comm]; exact h02_ne) (by rw [inter_comm]; exact h12_ne) h01_emp hs02
       · exact deg2_main_E3_case3 e hcLw hrest T hTP hsT hT_spec A hAsub hAcap hAdeg hAphi h12.symm h02.symm h01.symm
           (by rw [hPeq]; ext w; simp only [mem_insert, mem_singleton]; exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl | rfl <;> simp⟩)
           h2_ge2 h1_ge2 h0_ge2 h2_av2 h1_av2 h0_av2 (by rw [pair_comm]; exact hL12) (by rw [pair_comm]; exact hL02) (by rw [pair_comm]; exact hL01)
           (by rw [inter_comm]; exact h12_ne) (by rw [inter_comm]; exact h02_ne) (by rw [inter_comm]; exact h01_emp) hs12
     · exact deg2_main_E3_case2 e hcLw hrest T hTP hsT hT_spec A hAsub hAcap hAdeg hAphi h01.symm h12 h02
         (by rw [hPeq]; ext w; simp only [mem_insert, mem_singleton]; exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl | rfl <;> simp⟩)
         h1_ge2 h0_ge2 h2_ge2 h1_av2 h0_av2 h2_av2 (by rw [pair_comm]; exact hL01) hL12 hL02
         (by rw [inter_comm]; exact h01_emp) (not_nonempty_iff_eq_empty.mp h12_ne) h02_ne
   · have h02_emp : C0 ∩ C2 = ∅ := not_nonempty_iff_eq_empty.mp h02_ne
     by_cases h12_ne : (C1 ∩ C2).Nonempty
     · exact deg2_main_E3_case2 e hcLw hrest T hTP hsT hT_spec A hAsub hAcap hAdeg hAphi h01 h02 h12 hPeq
         h0_ge2 h1_ge2 h2_ge2 h0_av2 h1_av2 h2_av2 hL01 hL02 hL12 h01_emp h02_emp h12_ne
     ·
       have h12_emp : C1 ∩ C2 = ∅ := not_nonempty_iff_eq_empty.mp h12_ne
       have hRm2 : ∀ c ∈ R, e.m c = 2 := fun c hc => (hrest c (memp hc).1).1
       have h0P : v0 ∈ e.P := hPeq ▸ mis _ _
       have h1P : v1 ∈ e.P := hPeq ▸ mim (mis _ _)
       have h2P : v2 ∈ e.P := hPeq ▸ mim (mim (mss _))
       have ⟨hf0_d, _⟩ := branchB_vertex_facts e hcLw T A hAsub hAdeg hAphi h0P
       have ⟨hf1_d, _⟩ := branchB_vertex_facts e hcLw T A hAsub hAdeg hAphi h1P
       have ⟨hf2_d, _⟩ := branchB_vertex_facts e hcLw T A hAsub hAdeg hAphi h2P
       change C0.card + (if v0 ∈ A cL then 1 else 0) = (if v0 ∈ T then e.d2 v0 - 6 else e.d2 v0 - 5) at hf0_d
       change C1.card + (if v1 ∈ A cL then 1 else 0) = (if v1 ∈ T then e.d2 v1 - 6 else e.d2 v1 - 5) at hf1_d
       change C2.card + (if v2 ∈ A cL then 1 else 0) = (if v2 ∈ T then e.d2 v2 - 6 else e.d2 v2 - 5) at hf2_d
       have hd07 : 7 <= e.d2 v0 := (mfp h0P).2; have hd17 : 7 <= e.d2 v1 := (mfp h1P).2; have hd27 : 7 <= e.d2 v2 := (mfp h2P).2
       have hs01 : C0.card + 1 <= e.d2 v0 - 4 := by split_ifs at hf0_d <;> omega
       have hs11 : C1.card + 1 <= e.d2 v1 - 4 := by split_ifs at hf1_d <;> omega
       have hs21 : C2.card + 1 <= e.d2 v2 - 4 := by split_ifs at hf2_d <;> omega
       have hcard1 : ∀ {v : Fin 13} {Cv : Finset (Fin 7)}, (∀ c ∈ Cv, 2 <= e.avail v c) -> ∀ z, ∀ c ∈ Cv, 1 <= (U v c \ {z}).card :=
         fun {v Cv} hv2 z c hc => by
           have h2 : 2 <= (U v c).card := by
             rw [card_N2_sdiff_eq_avail e.L e.hlin v (e.S c) (not_mem_S_of_avail_pos e.L (e.S c) v (show 1 <= e.avail v c by have := hv2 c hc; omega))]
             exact hv2 c hc
           have := csdi (U v c) {z}
           have := clc (inter_subset_right : U v c ∩ {z} ⊆ {z}); rw [csing] at this; omega
       have hpair1 : ∀ (v z : Fin 13) (ca cb : Fin 7), ca ∈ R -> cb ∈ R -> ca ≠ cb -> e.d2 v - 5 <= ((U v ca \ {z}) ∪ (U v cb \ {z})).card :=
         fun v z ca cb h1 h2 hne => by
           have hu := p3_union_pair e v ca cb hne; rw [hRm2 ca h1, hRm2 cb h2] at hu
           change e.d2 v - 4 <= (U v ca ∪ U v cb).card at hu
           have hsub : U v ca ∪ U v cb ⊆ ((U v ca \ {z}) ∪ (U v cb \ {z})) ∪ {z} := fun x hx => by
             by_cases hxz : x = z; exact mur_ _ (hxz ▸ mss _)
             rcases mump hx with h | h
             · exact mul_ _ (mul_ _ (msdr ⟨h, fun hm => hxz (msmp hm)⟩))
             · exact mul_ _ (mur_ _ (msdr ⟨h, fun hm => hxz (msmp hm)⟩))
           have := clc hsub; have := cul ((U v ca \ {z}) ∪ (U v cb \ {z})) ({z} : (Finset (Fin 13))); rw [csing] at this; omega
       obtain ⟨f0, i0, m0⟩ := hall_single C0 (fun c => U v0 c \ {v1}) (hcard1 h0_av2 v1)
         (fun ca ha cb hb hne => by have := hpair1 v0 v1 ca cb (mfp ha).1 (mfp hb).1 hne; omega)
       obtain ⟨f1, i1, m1⟩ := hall_single C1 (fun c => U v1 c \ {v2}) (hcard1 h1_av2 v2)
         (fun ca ha cb hb hne => by have := hpair1 v1 v2 ca cb (mfp ha).1 (mfp hb).1 hne; omega)
       obtain ⟨f2, i2, m2⟩ := hall_single C2 (fun c => U v2 c \ {v0}) (hcard1 h2_av2 v0)
         (fun ca ha cb hb hne => by have := hpair1 v2 v0 ca cb (mfp ha).1 (mfp hb).1 hne; omega)
       obtain ⟨Nb0, a1, a2, a3, a4, a5, hc0, hc1, hc2, _, _⟩ :=
         mk_nb_three e R h01 h02 h12 C0 C1 C2 (fsub _ _) (fsub _ _) (fsub _ _)
           (fun c h0 h1 _ => absurd (minr ⟨h0, h1⟩) (by rw [h01_emp]; exact nme _))
           (fun c hc => not_mem_S_of_avail_pos e.L (e.S c) v0 (show 1 <= e.avail v0 c by have := h0_av2 c hc; omega))
           (fun c hc => not_mem_S_of_avail_pos e.L (e.S c) v1 (show 1 <= e.avail v1 c by have := h1_av2 c hc; omega))
           (fun c hc => not_mem_S_of_avail_pos e.L (e.S c) v2 (show 1 <= e.avail v2 c by have := h2_av2 c hc; omega))
           f0 i0 (fun c => (msdp (m0 c)).1) f1 i1 (fun c => (msdp (m1 c)).1) f2 i2 (fun c => (msdp (m2 c)).1)
           (fun c h0 h1 => absurd (minr ⟨h0, h1⟩) (by rw [h01_emp]; exact nme _))
           (fun c h0 h2 => absurd (minr ⟨h0, h2⟩) (by rw [h02_emp]; exact nme _))
           (fun c h1 h2 => absurd (minr ⟨h1, h2⟩) (by rw [h12_emp]; exact nme _))
           (fun c0 _ ⟨h, _⟩ => (msdp (m0 c0)).2 (h ▸ mss _))
           (fun _ c2 ⟨_, h⟩ => (msdp (m2 c2)).2 (h ▸ mss _))
           (fun c1 _ ⟨h, _⟩ => (msdp (m1 c1)).2 (h ▸ mss _))
       refine ⟨Nb0, a1, a2, a3, a4, a5, fun c hcR x hxA => ?_⟩
       have hxP : x ∈ ({v0, v1, v2} : (Finset (Fin 13))) := hPeq ▸ hAsub c hxA
       rcases mimp hxP with hx0 | hx'
       · rw [hx0] at hxA ⊢; exact hc0 c (mfr ⟨hcR, hxA⟩)
       · rcases mimp hx' with hx1 | hx''
         · rw [hx1] at hxA ⊢; exact hc1 c (mfr ⟨hcR, hxA⟩)
         · rw [msmp hx''] at hxA ⊢; exact hc2 c (mfr ⟨hcR, hxA⟩)
end E19H2H1P3BranchBMain

open E19H2H1P3 E19H2H1P3Main E19H2H1P3Final E19H2H1P3BranchB E19H2H1P3BranchBMain

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro L S cL s T A v0 v1 v2 E2 d2 P R av cap N2 hlin hcLw hrestS hpair hTP hsT hT_pure hAsub hAav hAdeg hAcap hAphi h01 h02 h12 hPeq hPR hdeg2 hnoScL hav2 ⟨h01L, h02L, h12L⟩
  have hE2_eq : ∀ v : Fin 13, E2.filter (v ∈ ·) = L.filter fun x => x.card = 2 /\ v ∈ x := fun v => by
    ext x; simp only [E2, mem_filter, and_assoc]
  have hE2_av : ∀ v c, E2.filter (fun x => v ∈ x /\ Disjoint x (S c)) = (L.filter fun x => x.card = 2 /\ v ∈ x).filter fun x => Disjoint x (S c) := fun v c => by
    ext x; simp only [E2, mem_filter, and_assoc]
  have hd2_eq : ∀ v, d2 v = (L.filter fun x => x.card = 2 /\ v ∈ x).card := fun v => by dsimp only [d2]; rw [hE2_eq v]
  have hav_eq : ∀ v c, av v c = ((L.filter fun x => x.card = 2 /\ v ∈ x).filter fun x => Disjoint x (S c)).card := fun v c => by dsimp only [av]; rw [hE2_av v c]
  have hN2_eq : ∀ v, N2 v = (L.filter fun x => x.card = 2 /\ v ∈ x).biUnion fun x => x.erase v := fun v => by dsimp only [N2]; rw [hE2_eq v]
  have hP_eq : P = univ.filter fun v : Fin 13 => 7 <= (L.filter fun x => x.card = 2 /\ v ∈ x).card := by
    ext v; simp only [P, mem_filter, hd2_eq]
  have hP3_le : (univ.filter fun v : Fin 13 => 7 <= (L.filter fun x => x.card = 2 /\ v ∈ x).card).card <= 3 := by
    rw [← hP_eq, hPeq]; exact (cil v0 _).trans (by have := cil v1 ({v2} : Finset (Fin 13)); rw [csing] at this; omega)
  have hpair' : ∀ v ca cb, ca ≠ cb ->
      (L.filter fun x => x.card = 2 /\ v ∈ x).card - ((if ca = cL then 1 else 2) * (if cb = cL then 1 else 2)) <=
        ((((L.filter fun x => x.card = 2 /\ v ∈ x).biUnion fun x => x.erase v) \ S ca) ∪
         (((L.filter fun x => x.card = 2 /\ v ∈ x).biUnion fun x => x.erase v) \ S cb)).card := fun v ca cb hne => by
    have := hpair v ca cb hne; rw [hd2_eq v, hN2_eq v] at this; exact this
  have hcLw_eq : ∀ c, (S c).card <= 4 -> c = cL := fun c hc => by
    by_contra hne; have := (hrestS c hne).1; omega
  have hLg1_eq : (univ.filter fun c : Fin 7 => (S c).card <= 4) = {cL} := by
    ext c; simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨hcLw_eq c, fun h => h ▸ hcLw⟩
  have hLg1 : (univ.filter fun c : Fin 7 => (S c).card <= 4).card = 1 := by rw [hLg1_eq, csing]

  let e : P3Env := {
    L := L, hlin := hlin, S := S, w := fun c => (S c).card, hw_def := fun _ => rfl,
    s := s, hP3 := hP3_le, cL := cL, hcLw_eq := hcLw_eq, hpair := hpair', hnoScL := hnoScL
  }
  have hP_e : e.P = P := hP_eq.symm
  have hcap_e : ∀ c, cap1 e c = cap c := fun c => by
    dsimp only [cap1, cap, e]
    by_cases hc : c = cL
    · rw [hc, if_pos hcLw, if_pos rfl]
    · rw [if_neg (fun h => hc (hcLw_eq c h)), if_neg hc]
  have hT_spec :
      (T = {e.s} /\ (∀ v ∈ e.P, v ≠ e.s -> 8 <= e.d2 v) /\ (e.P.card = 3 -> ∀ v ∈ e.P, e.d2 v = 9)) \/
      (∃ y2 ∈ e.P, e.s ≠ y2 /\ T = {e.s, y2} /\
        (e.d2 e.s = 7 \/ e.d2 y2 = 7 \/ (univ.filter fun u : Fin 13 => u ∉ e.P /\ e.d4 u = 0).card <= 1) /\
        True) := by
    rcases hT_pure with ⟨h1', hall9⟩ | ⟨y, hy, hne, h2'⟩
    · refine Or.inl ⟨h1', fun v hv _ => ?_, fun _ v hv => ?_⟩
      · rw [hP_e] at hv; have := hall9 v hv; rw [hd2_eq v] at this; change 8 <= (L.filter _).card; omega
      · rw [hP_e] at hv; have := hall9 v hv; rw [hd2_eq v] at this; exact this
    · refine Or.inr ⟨y, by rw [hP_e]; exact hy, hne, h2', Or.inr (Or.inr ?_), trivial⟩
      have hemp : (univ.filter fun u : Fin 13 => u ∉ e.P /\ e.d4 u = 0) = ∅ :=
        filter_eq_empty_iff.mpr fun u _ h => by have : e.d4 u = 1 := rfl; omega
      rw [hemp, card_empty]; omega
  have hrest_e : ∀ c : Fin 7, c ≠ cL -> e.m c = 2 /\ 6 <= e.w c /\ e.w c <= 8 /\ cap1 e c = 2 := fun c hc =>
    ⟨by dsimp only [P3Env.m, e]; rw [if_neg hc], (hrestS c hc).1, (hrestS c hc).2, by rw [hcap_e c]; dsimp only [cap]; rw [if_neg hc]⟩
  have hTP_e : T ⊆ e.P := by rw [hP_e]; exact hTP
  have hAsub_e : ∀ c, A c ⊆ e.P := fun c => by rw [hP_e]; exact hAsub c
  have hAav_e : ∀ c, ∀ w ∈ A c, 1 <= e.avail w c := fun c w hw => by have := hAav c w hw; rw [hav_eq] at this; exact this
  have hAdeg_e : ∀ w ∈ e.P, (univ.filter fun c : Fin 7 => w ∈ A c).card = if w ∈ T then e.d2 w - 6 else e.d2 w - 5 := fun w hw => by
    rw [hP_e] at hw; have := hAdeg w hw; rw [hd2_eq w] at this; exact this
  have hAcap_e : ∀ c, (A c).card <= cap1 e c := fun c => by rw [hcap_e c]; exact hAcap c
  have hAphi_e : ∀ w ∈ e.P, ∀ j1 j2 : Fin 7, j1 ≠ j2 -> w ∈ A j1 -> 1 <= e.avail w j2 -> w ∉ A j2 -> (A j2).card + 1 <= cap1 e j2 ->
      (A j1).card + 100 * e.avail w j2 <= ((A j2).card + 1) + 100 * e.avail w j1 := fun w hw j1 j2 hne h1' h2' h3' h4' => by
    rw [hP_e] at hw; rw [hcap_e j2] at h4'
    have := hAphi w hw j1 j2 hne h1' (by rw [hav_eq]; exact h2') h3' h4'
    rw [hav_eq, hav_eq] at this; exact this

  have hPeq_e : e.P = {v0, v1, v2} := by rw [hP_e]; exact hPeq
  have h0_ge2 := hdeg2 v0 (mis _ _)
  have h1_ge2 := hdeg2 v1 (mim (mis _ _))
  have h2_ge2 := hdeg2 v2 (mim (mim (mss _)))
  have h0_av2 : ∀ c ∈ (univ.erase cL).filter fun c => v0 ∈ A c, 2 <= e.avail v0 c := fun c hc => by have := hav2 v0 (mis _ _) c hc; rw [hav_eq] at this; exact this
  have h1_av2 : ∀ c ∈ (univ.erase cL).filter fun c => v1 ∈ A c, 2 <= e.avail v1 c := fun c hc => by have := hav2 v1 (mim (mis _ _)) c hc; rw [hav_eq] at this; exact this
  have h2_av2 : ∀ c ∈ (univ.erase cL).filter fun c => v2 ∈ A c, 2 <= e.avail v2 c := fun c hc => by have := hav2 v2 (mim (mim (mss _))) c hc; rw [hav_eq] at this; exact this
  exact deg2_main_E3 e hcLw hrest_e T hTP_e hsT hT_spec A hAsub_e hAcap_e hAdeg_e hAphi_e h01 h02 h12 hPeq_e
    h0_ge2 h1_ge2 h2_ge2 h0_av2 h1_av2 h2_av2 h01L h02L h12L

end
