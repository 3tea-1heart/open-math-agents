import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
/-!
# Proof of `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H4.R1.H3.R1.H3.R1.H2.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2` (Branch B Case 3B-main `|E| <= 2`)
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
lemma mk_nb_two (e : P3Env) (R : Finset (Fin 7))
   {p q : Fin 13} (hpq : p ≠ q)
   (Cp Cq : Finset (Fin 7)) (hCpR : Cp ⊆ R) (hCqR : Cq ⊆ R)
   (hpS : ∀ c ∈ Cp, p ∉ e.S c) (hqS : ∀ c ∈ Cq, q ∉ e.S c)
   (c0_opt : Option (Fin 7))
   (hc0_ok : ∀ c0, c0_opt = some c0 ->
     c0 ∈ R /\ ({p, q} : (Finset (Fin 13))) ∈ e.L /\ Disjoint ({p, q} : (Finset (Fin 13))) (e.S c0) /\ c0 ∉ Cp /\ c0 ∉ Cq)
   (fp : ↑Cp -> Fin 13) (hfp_inj : Function.Injective fp)
   (hfp_mem : ∀ c : ↑Cp, fp c ∈ ((e.L.filter fun x => x.card = 2 /\ p ∈ x).biUnion fun x => x.erase p) \ e.S c.1)
   (hfp_neq : ∀ c : ↑Cp, fp c ≠ q)
   (fq : ↑Cq -> Fin 13) (hfq_inj : Function.Injective fq)
   (hfq_mem : ∀ c : ↑Cq, fq c ∈ ((e.L.filter fun x => x.card = 2 /\ q ∈ x).biUnion fun x => x.erase q) \ e.S c.1)
   (hfq_nep : ∀ c : ↑Cq, fq c ≠ p)
   (hdisj_pq : ∀ (c : Fin 7) (hp : c ∈ Cp) (hq : c ∈ Cq), fp ⟨c, hp⟩ ≠ fq ⟨c, hq⟩) :
   ∃ Nb : Fin 7 -> Finset (Finset (Fin 13)),
     (∀ c, Nb c ⊆ e.L.filter fun x => x.card = 2) /\
     (∀ c, ∀ e₁ ∈ Nb c, ∀ e₂ ∈ Nb c, e₁ ≠ e₂ -> Disjoint e₁ e₂) /\
     (∀ c, ∀ x ∈ Nb c, Disjoint x (e.S c)) /\
     (∀ c₁ c₂, c₁ ≠ c₂ -> Disjoint (Nb c₁) (Nb c₂)) /\
     (∀ c, c ∉ R -> Nb c = ∅) /\
     (∀ c0, c0_opt = some c0 -> ({p, q} : (Finset (Fin 13))) ∈ Nb c0) /\
     (∀ c ∈ Cp, ∃ x ∈ Nb c, p ∈ x) /\
     (∀ c ∈ Cq, ∃ x ∈ Nb c, q ∈ x) /\
     (∀ c, ∀ x ∈ Nb c, p ∈ x \/ q ∈ x) /\
     (∀ c, c0_opt ≠ some c -> c ∉ Cp -> c ∉ Cq -> Nb c = ∅) /\
     (∀ c, ∀ x ∈ Nb c, (c0_opt = some c /\ x = {p, q}) \/
       (∃ hp : c ∈ Cp, x = {p, fp ⟨c, hp⟩}) \/ (∃ hq : c ∈ Cq, x = {q, fq ⟨c, hq⟩})) := by
 let Nb : Fin 7 -> Finset (Finset (Fin 13)) := fun c =>
   (if c0_opt = some c then ({({p, q} : (Finset (Fin 13)))} : Finset (Finset (Fin 13))) else ∅) ∪
   (if hp : c ∈ Cp then ({({p, fp ⟨c, hp⟩} : (Finset (Fin 13)))} : Finset (Finset (Fin 13))) else ∅) ∪
   (if hq : c ∈ Cq then ({({q, fq ⟨c, hq⟩} : (Finset (Fin 13)))} : Finset (Finset (Fin 13))) else ∅)
 have hmem_Nb : ∀ c x, x ∈ Nb c ->
     (c0_opt = some c /\ x = {p, q}) \/
     (∃ hp : c ∈ Cp, x = {p, fp ⟨c, hp⟩}) \/
     (∃ hq : c ∈ Cq, x = {q, fq ⟨c, hq⟩}) := fun c x hx => by
   dsimp only [Nb] at hx
   rcases mump hx with h12 | h3
   · rcases mump h12 with h1 | h2
     · split_ifs at h1 with hc0; exact Or.inl ⟨hc0, msmp h1⟩; exact absurd h1 (nme x)
     · split_ifs at h2 with hp; exact Or.inr (Or.inl ⟨hp, msmp h2⟩); exact absurd h2 (nme x)
   · split_ifs at h3 with hq; exact Or.inr (Or.inr ⟨hq, msmp h3⟩); exact absurd h3 (nme x)
 have hp_edge : ∀ (c : Fin 7) (hp : c ∈ Cp),
     ({p, fp ⟨c, hp⟩} : (Finset (Fin 13))) ∈ e.L /\ ({p, fp ⟨c, hp⟩} : (Finset (Fin 13))).card = 2 /\
     fp ⟨c, hp⟩ ≠ p /\ Disjoint ({p, fp ⟨c, hp⟩} : (Finset (Fin 13))) (e.S c) := fun c hp => by
   have hX := msdp (hfp_mem ⟨c, hp⟩)
   obtain ⟨hL, hc2, hne⟩ := edge_of_N2 e.L e.hlin hX.1
   refine ⟨hL, hc2, hne, dlp fun u hu huS => ?_⟩
   rcases mimp hu with rfl | hu'
   · exact hpS c hp huS
   · rw [msmp hu'] at huS; exact hX.2 huS
 have hq_edge : ∀ (c : Fin 7) (hq : c ∈ Cq),
     ({q, fq ⟨c, hq⟩} : (Finset (Fin 13))) ∈ e.L /\ ({q, fq ⟨c, hq⟩} : (Finset (Fin 13))).card = 2 /\
     fq ⟨c, hq⟩ ≠ q /\ Disjoint ({q, fq ⟨c, hq⟩} : (Finset (Fin 13))) (e.S c) := fun c hq => by
   have hX := msdp (hfq_mem ⟨c, hq⟩)
   obtain ⟨hL, hc2, hne⟩ := edge_of_N2 e.L e.hlin hX.1
   refine ⟨hL, hc2, hne, dlp fun u hu huS => ?_⟩
   rcases mimp hu with rfl | hu'
   · exact hqS c hq huS
   · rw [msmp hu'] at huS; exact hX.2 huS
 have hpq_ne_p : ∀ (c : Fin 7) (hp : c ∈ Cp), ({p, q} : (Finset (Fin 13))) ≠ {p, fp ⟨c, hp⟩} := fun c hp hEq => by
   have hm : q ∈ ({p, fp ⟨c, hp⟩} : (Finset (Fin 13))) := hEq ▸ mim (mss q)
   rcases mimp hm with h | h
   · exact hpq h.symm
   · exact hfp_neq ⟨c, hp⟩ (msmp h).symm
 have hpq_ne_q : ∀ (c : Fin 7) (hq : c ∈ Cq), ({p, q} : (Finset (Fin 13))) ≠ {q, fq ⟨c, hq⟩} := fun c hq hEq => by
   have hm : p ∈ ({q, fq ⟨c, hq⟩} : (Finset (Fin 13))) := hEq ▸ mis p {q}
   rcases mimp hm with h | h
   · exact hpq h
   · exact hfq_nep ⟨c, hq⟩ (msmp h).symm
 have hp_ne_q : ∀ (c1 : Fin 7) (hp : c1 ∈ Cp) (c2 : Fin 7) (hq : c2 ∈ Cq),
     ({p, fp ⟨c1, hp⟩} : (Finset (Fin 13))) ≠ {q, fq ⟨c2, hq⟩} := fun c1 hp c2 hq hEq => by
   have hm : p ∈ ({q, fq ⟨c2, hq⟩} : (Finset (Fin 13))) := hEq ▸ mis p _
   rcases mimp hm with h | h
   · exact hpq h
   · exact hfq_nep ⟨c2, hq⟩ (msmp h).symm
 refine ⟨Nb, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hmem_Nb⟩
 · intro c x hx; rcases hmem_Nb c x hx with ⟨hc0, rfl⟩ | ⟨hp, rfl⟩ | ⟨hq, rfl⟩
   · exact mfr ⟨(hc0_ok c hc0).2.1, cpair hpq⟩
   · exact mfr ⟨(hp_edge c hp).1, (hp_edge c hp).2.1⟩
   · exact mfr ⟨(hq_edge c hq).1, (hq_edge c hq).2.1⟩
 · intro c e1 h1 e2 h2 hne
   rcases hmem_Nb c e1 h1 with ⟨hc0, rfl⟩ | ⟨hp, rfl⟩ | ⟨hq, rfl⟩ <;>
     rcases hmem_Nb c e2 h2 with ⟨hc0', rfl⟩ | ⟨hp', rfl⟩ | ⟨hq', rfl⟩
   · exact absurd rfl hne
   · exact absurd hp' (hc0_ok c hc0).2.2.2.1
   · exact absurd hq' (hc0_ok c hc0).2.2.2.2
   · exact absurd hp (hc0_ok c hc0').2.2.2.1
   · exact absurd rfl hne
   · refine dlp fun u hu1 hu2 => ?_
     rcases mimp hu1 with rfl | hu1' <;> rcases mimp hu2 with h | hu2'
     · exact hpq h
     · exact hfq_nep ⟨c, hq'⟩ (msmp hu2').symm
     · exact hfp_neq ⟨c, hp⟩ ((msmp hu1').symm.trans h)
     · exact hdisj_pq c hp hq' ((msmp hu1').symm.trans (msmp hu2'))
   · exact absurd hq (hc0_ok c hc0').2.2.2.2
   · refine dlp fun u hu1 hu2 => ?_
     rcases mimp hu1 with rfl | hu1' <;> rcases mimp hu2 with h | hu2'
     · exact hpq h.symm
     · exact hfp_neq ⟨c, hp'⟩ (msmp hu2').symm
     · exact hfq_nep ⟨c, hq⟩ ((msmp hu1').symm.trans h)
     · exact hdisj_pq c hp' hq ((msmp hu2').symm.trans (msmp hu1'))
   · exact absurd rfl hne
 · intro c x hx; rcases hmem_Nb c x hx with ⟨hc0, rfl⟩ | ⟨hp, rfl⟩ | ⟨hq, rfl⟩
   · exact (hc0_ok c hc0).2.2.1
   · exact (hp_edge c hp).2.2.2
   · exact (hq_edge c hq).2.2.2
 · intro c1 c2 hne; refine dlp fun x h1 h2 => ?_
   rcases hmem_Nb c1 x h1 with ⟨hc01, rfl⟩ | ⟨hp1, rfl⟩ | ⟨hq1, rfl⟩ <;>
     rcases hmem_Nb c2 _ h2 with ⟨hc02, hEq⟩ | ⟨hp2, hEq⟩ | ⟨hq2, hEq⟩
   · exact hne (Option.some.inj (hc01.symm.trans hc02))
   · exact hpq_ne_p c2 hp2 hEq
   · exact hpq_ne_q c2 hq2 hEq
   · exact hpq_ne_p c1 hp1 hEq.symm
   · have hm : fp ⟨c1, hp1⟩ ∈ ({p, fp ⟨c2, hp2⟩} : (Finset (Fin 13))) := hEq ▸ mim (mss _)
     rcases mimp hm with h | h
     · exact (hp_edge c1 hp1).2.2.1 h
     · exact hne (congrArg Subtype.val (hfp_inj (msmp h)))
   · exact hp_ne_q c1 hp1 c2 hq2 hEq
   · exact hpq_ne_q c1 hq1 hEq.symm
   · exact hp_ne_q c2 hp2 c1 hq1 hEq.symm
   · have hm : fq ⟨c1, hq1⟩ ∈ ({q, fq ⟨c2, hq2⟩} : (Finset (Fin 13))) := hEq ▸ mim (mss _)
     rcases mimp hm with h | h
     · exact (hq_edge c1 hq1).2.2.1 h
     · exact hne (congrArg Subtype.val (hfq_inj (msmp h)))
 · intro c hcR; rw [eq_empty_iff_forall_notMem]; intro x hx
   rcases hmem_Nb c x hx with ⟨hc0, _⟩ | ⟨hp, _⟩ | ⟨hq, _⟩
   · exact hcR (hc0_ok c hc0).1
   · exact hcR (hCpR hp)
   · exact hcR (hCqR hq)
 · intro c0 hc0; dsimp only [Nb]
   exact mul_ _ (mul_ _ (by rw [if_pos hc0]; exact mss _))
 · intro c hc; exact ⟨{p, fp ⟨c, hc⟩}, by dsimp only [Nb]; exact mul_ _ (mur_ _ (by rw [dif_pos hc]; exact mss _)), mis _ _⟩
 · intro c hc; exact ⟨{q, fq ⟨c, hc⟩}, by dsimp only [Nb]; exact mur_ _ (by rw [dif_pos hc]; exact mss _), mis _ _⟩
 · intro c x hx; rcases hmem_Nb c x hx with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
   · exact Or.inl (mis _ _)
   · exact Or.inl (mis _ _)
   · exact Or.inr (mis _ _)
 · intro c hc0 hnp hnq; rw [eq_empty_iff_forall_notMem]; intro x hx
   rcases hmem_Nb c x hx with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
   · exact hc0 h
   · exact hnp h
   · exact hnq h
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
lemma deg2_main_E0 (e : P3Env)
   {cL : Fin 7} (hrest : ∀ c : Fin 7, c ≠ cL -> e.m c = 2 /\ 6 <= e.w c /\ e.w c <= 8 /\ cap1 e c = 2)
   (A : Fin 7 -> (Finset (Fin 13))) (hAsub : ∀ c, A c ⊆ e.P) (hAcap : ∀ c, (A c).card <= cap1 e c)
   {v0 v1 v2 : Fin 13} (h01 : v0 ≠ v1) (h02 : v0 ≠ v2) (h12 : v1 ≠ v2)
   (hPeq : e.P = {v0, v1, v2})
   (h0_av2 : ∀ c ∈ (univ.erase cL).filter fun c => v0 ∈ A c, 2 <= e.avail v0 c)
   (h1_av2 : ∀ c ∈ (univ.erase cL).filter fun c => v1 ∈ A c, 2 <= e.avail v1 c)
   (h2_av2 : ∀ c ∈ (univ.erase cL).filter fun c => v2 ∈ A c, 2 <= e.avail v2 c)
   (hs0 : ((univ.erase cL).filter fun c => v0 ∈ A c).card + 1 <= e.d2 v0 - 4)
   (hs1 : ((univ.erase cL).filter fun c => v1 ∈ A c).card + 1 <= e.d2 v1 - 4)
   (hs2 : ((univ.erase cL).filter fun c => v2 ∈ A c).card + 2 <= e.d2 v2 - 4)
   (hn01 : ({v0, v1} : (Finset (Fin 13))) ∉ e.L) (hn02 : ({v0, v2} : (Finset (Fin 13))) ∉ e.L) (hn12 : ({v1, v2} : (Finset (Fin 13))) ∉ e.L) :
   ∃ N_base : Fin 7 -> Finset (Finset (Fin 13)),
     (∀ c, N_base c ⊆ e.L.filter fun z => z.card = 2) /\
     (∀ c, ∀ e₁ ∈ N_base c, ∀ e₂ ∈ N_base c, e₁ ≠ e₂ -> Disjoint e₁ e₂) /\
     (∀ c, ∀ z ∈ N_base c, Disjoint z (e.S c)) /\
     (∀ c₁ c₂, c₁ ≠ c₂ -> Disjoint (N_base c₁) (N_base c₂)) /\
     (∀ c, c ∉ (univ.erase cL) -> N_base c = ∅) /\
     (∀ c ∈ (univ.erase cL), ∀ w ∈ A c, ∃ z ∈ N_base c, w ∈ z) := by
 let R := (univ : Finset (Fin 7)).erase cL
 let C0 := R.filter fun c => v0 ∈ A c
 let C1 := R.filter fun c => v1 ∈ A c
 let C2 := R.filter fun c => v2 ∈ A c
 let N2 : Fin 13 -> (Finset (Fin 13)) := fun w => (e.L.filter fun z => z.card = 2 /\ w ∈ z).biUnion fun z => z.erase w
 let U : Fin 13 -> Fin 7 -> (Finset (Fin 13)) := fun w c => N2 w \ e.S c
 change C0.card + 1 <= e.d2 v0 - 4 at hs0
 change C1.card + 1 <= e.d2 v1 - 4 at hs1
 change C2.card + 2 <= e.d2 v2 - 4 at hs2
 have hRm2 : ∀ c ∈ R, e.m c = 2 := fun c hc => (hrest c (memp hc).1).1
 have hAcap2 : ∀ c ∈ R, (A c).card <= 2 := fun c hc => by have := hAcap c; rw [(hrest c (memp hc).1).2.2.2] at this; exact this
 have h012 : ∀ c, c ∈ C0 -> c ∈ C1 -> c ∉ C2 := fun c h0 h1 h2 => by
   have hsub : ({v0, v1, v2} : (Finset (Fin 13))) ⊆ A c := isub (mfp h0).2 (isub (mfp h1).2 (ssir (mfp h2).2))
   have hc3 : ({v0, v1, v2} : (Finset (Fin 13))).card = 3 := by
     rw [cinm (by simp only [mem_insert, mem_singleton, h01, h02, or_self, not_false_eq_true]), cpair h12]
   have := clc hsub; have := hAcap2 c (mfp h0).1; omega
 have hU_card2 : ∀ {w : Fin 13} {Cw : Finset (Fin 7)}, (∀ c ∈ Cw, 2 <= e.avail w c) -> ∀ c ∈ Cw, 2 <= (U w c).card :=
   fun {w Cw} hw2 c hc => by
     rw [card_N2_sdiff_eq_avail e.L e.hlin w (e.S c) (not_mem_S_of_avail_pos e.L (e.S c) w (show 1 <= e.avail w c by have := hw2 c hc; omega))]
     exact hw2 c hc
 have hU_pair : ∀ w ca cb, ca ∈ R -> cb ∈ R -> ca ≠ cb -> e.d2 w - 4 <= (U w ca ∪ U w cb).card := fun w ca cb h1 h2 hne => by
   have h := p3_union_pair e w ca cb hne; rw [hRm2 ca h1, hRm2 cb h2] at h; exact h
 have hnotU : ∀ {a b : Fin 13}, ({a, b} : (Finset (Fin 13))) ∉ e.L -> ∀ c, b ∉ U a c :=
   fun hnL c hb => hnL (edge_of_N2 e.L e.hlin (msdp hb).1).1
 obtain ⟨f0, f1, f2, hf0_inj, hf0_mem, hf1_inj, hf1_mem, hf2_inj, hf2_mem, hd01, hd02, hd12⟩ :=
   hall_three_general C0 C1 C2 h012 (U v0) (U v1) (U v2)
     (fun c hc => by have := hU_card2 h0_av2 c hc; omega)
     (fun ca ha cb hb hne => by have := hU_pair v0 ca cb (mfp ha).1 (mfp hb).1 hne; omega)
     (fun c hc => by have := hU_card2 h1_av2 c hc; omega)
     (fun ca ha cb hb hne => by have := hU_pair v1 ca cb (mfp ha).1 (mfp hb).1 hne; omega)
     (fun c hc => by have := hU_card2 h2_av2 c hc; omega)
     (fun ca ha cb hb hne => by have := hU_pair v2 ca cb (mfp ha).1 (mfp hb).1 hne; omega)
     (fun c hc ⟨_, h1⟩ => by have := hU_card2 h0_av2 c (minp hc).1; omega)
     (fun c hc ⟨_, h1⟩ => by have := hU_card2 h0_av2 c (minp hc).1; omega)
     (fun c hc ⟨_, h1⟩ => by have := hU_card2 h1_av2 c (minp hc).1; omega)
     (fun c hc h1 => by have := hU_card2 h2_av2 c hc; omega)
 obtain ⟨Nb, a1, a2, a3, a4, a5, hc0, hc1, hc2, _, _⟩ :=
   mk_nb_three e R h01 h02 h12 C0 C1 C2 (fsub _ _) (fsub _ _) (fsub _ _) h012
     (fun c hc => not_mem_S_of_avail_pos e.L (e.S c) v0 (show 1 <= e.avail v0 c by have := h0_av2 c hc; omega))
     (fun c hc => not_mem_S_of_avail_pos e.L (e.S c) v1 (show 1 <= e.avail v1 c by have := h1_av2 c hc; omega))
     (fun c hc => not_mem_S_of_avail_pos e.L (e.S c) v2 (show 1 <= e.avail v2 c by have := h2_av2 c hc; omega))
     f0 hf0_inj hf0_mem f1 hf1_inj hf1_mem f2 hf2_inj hf2_mem
     (fun c h0 h1 => ⟨hd01 c h0 h1, fun h => hnotU hn01 c (h ▸ hf0_mem ⟨c, h0⟩), fun h => hnotU (by rw [pair_comm]; exact hn01) c (h ▸ hf1_mem ⟨c, h1⟩)⟩)
     (fun c h0 h2 => ⟨hd02 c h0 h2, fun h => hnotU hn02 c (h ▸ hf0_mem ⟨c, h0⟩), fun h => hnotU (by rw [pair_comm]; exact hn02) c (h ▸ hf2_mem ⟨c, h2⟩)⟩)
     (fun c h1 h2 => ⟨hd12 c h1 h2, fun h => hnotU hn12 c (h ▸ hf1_mem ⟨c, h1⟩), fun h => hnotU (by rw [pair_comm]; exact hn12) c (h ▸ hf2_mem ⟨c, h2⟩)⟩)
     (fun c0 _ ⟨h, _⟩ => hnotU hn01 c0.1 (h ▸ hf0_mem c0))
     (fun c0 _ ⟨h, _⟩ => hnotU hn02 c0.1 (h ▸ hf0_mem c0))
     (fun c1 _ ⟨h, _⟩ => hnotU hn12 c1.1 (h ▸ hf1_mem c1))
 refine ⟨Nb, a1, a2, a3, a4, a5, fun c hcR w hwA => ?_⟩
 have hwP : w ∈ ({v0, v1, v2} : (Finset (Fin 13))) := hPeq ▸ hAsub c hwA
 rcases mimp hwP with hw0 | hw'
 · rw [hw0] at hwA ⊢; exact hc0 c (mfr ⟨hcR, hwA⟩)
 · rcases mimp hw' with hw1 | hw''
   · rw [hw1] at hwA ⊢; exact hc1 c (mfr ⟨hcR, hwA⟩)
   · rw [msmp hw''] at hwA ⊢; exact hc2 c (mfr ⟨hcR, hwA⟩)
set_option maxHeartbeats 1200000 in
lemma deg2_main_E1 (e : P3Env)
   {cL : Fin 7} (hrest : ∀ c : Fin 7, c ≠ cL -> e.m c = 2 /\ 6 <= e.w c /\ e.w c <= 8 /\ cap1 e c = 2)
   (A : Fin 7 -> (Finset (Fin 13))) (hAsub : ∀ c, A c ⊆ e.P) (hAcap : ∀ c, (A c).card <= cap1 e c)
   {w p q : Fin 13} (hwp : w ≠ p) (hwq : w ≠ q) (hpq : p ≠ q)
   (hPeq : e.P = {w, p, q})
   (hw_ge2 : 2 <= ((univ.erase cL).filter fun c => w ∈ A c).card)
   (hp_ge2 : 2 <= ((univ.erase cL).filter fun c => p ∈ A c).card)
   (hq_ge2 : 2 <= ((univ.erase cL).filter fun c => q ∈ A c).card)
   (hw_av2 : ∀ c ∈ (univ.erase cL).filter fun c => w ∈ A c, 2 <= e.avail w c)
   (hp_av2 : ∀ c ∈ (univ.erase cL).filter fun c => p ∈ A c, 2 <= e.avail p c)
   (hq_av2 : ∀ c ∈ (univ.erase cL).filter fun c => q ∈ A c, 2 <= e.avail q c)
   (hsw1 : ((univ.erase cL).filter fun c => w ∈ A c).card + 1 <= e.d2 w - 4)
   (hsp1 : ((univ.erase cL).filter fun c => p ∈ A c).card + 1 <= e.d2 p - 4)
   (hsq1 : ((univ.erase cL).filter fun c => q ∈ A c).card + 1 <= e.d2 q - 4)
   (hsum_sl :
     ((univ.erase cL).filter fun c => w ∈ A c).card + 2 <= e.d2 w - 4 \/
     ((univ.erase cL).filter fun c => p ∈ A c).card + 2 <= e.d2 p - 4 \/
     ((univ.erase cL).filter fun c => q ∈ A c).card + 2 <= e.d2 q - 4)
   (hdisj_pq : (((univ.erase cL).filter fun c => p ∈ A c) ∩ ((univ.erase cL).filter fun c => q ∈ A c)) = ∅ ->
     ((univ.erase cL).filter fun c => p ∈ A c).card + 2 <= e.d2 p - 4 /\
     ((univ.erase cL).filter fun c => q ∈ A c).card + 2 <= e.d2 q - 4 \/
     ((univ.erase cL).filter fun c => p ∈ A c).card + 3 <= e.d2 p - 4 \/
     ((univ.erase cL).filter fun c => q ∈ A c).card + 3 <= e.d2 q - 4 \/
     (((univ.erase cL).filter fun c => w ∈ A c).card + 2 <= e.d2 w - 4 /\
      (((univ.erase cL).filter fun c => p ∈ A c).card + 2 <= e.d2 p - 4 \/
       ((univ.erase cL).filter fun c => q ∈ A c).card + 2 <= e.d2 q - 4)))
   (hLpq : ({p, q} : (Finset (Fin 13))) ∈ e.L) (hnwp : ({w, p} : (Finset (Fin 13))) ∉ e.L) (hnwq : ({w, q} : (Finset (Fin 13))) ∉ e.L)
   (h8pq : 8 <= e.d2 p \/ 8 <= e.d2 q) :
   ∃ N_base : Fin 7 -> Finset (Finset (Fin 13)),
     (∀ c, N_base c ⊆ e.L.filter fun z => z.card = 2) /\
     (∀ c, ∀ e₁ ∈ N_base c, ∀ e₂ ∈ N_base c, e₁ ≠ e₂ -> Disjoint e₁ e₂) /\
     (∀ c, ∀ z ∈ N_base c, Disjoint z (e.S c)) /\
     (∀ c₁ c₂, c₁ ≠ c₂ -> Disjoint (N_base c₁) (N_base c₂)) /\
     (∀ c, c ∉ (univ.erase cL) -> N_base c = ∅) /\
     (∀ c ∈ (univ.erase cL), ∀ x ∈ A c, ∃ z ∈ N_base c, x ∈ z) := by
 let R := (univ : Finset (Fin 7)).erase cL
 let Cw := R.filter fun c => w ∈ A c
 let Cp := R.filter fun c => p ∈ A c
 let Cq := R.filter fun c => q ∈ A c
 let N2 : Fin 13 -> (Finset (Fin 13)) := fun u => (e.L.filter fun z => z.card = 2 /\ u ∈ z).biUnion fun z => z.erase u
 let U : Fin 13 -> Fin 7 -> (Finset (Fin 13)) := fun u c => N2 u \ e.S c
 change 2 <= Cw.card at hw_ge2; change 2 <= Cp.card at hp_ge2; change 2 <= Cq.card at hq_ge2
 change Cw.card + 1 <= e.d2 w - 4 at hsw1
 change Cp.card + 1 <= e.d2 p - 4 at hsp1
 change Cq.card + 1 <= e.d2 q - 4 at hsq1
 change Cw.card + 2 <= e.d2 w - 4 \/ Cp.card + 2 <= e.d2 p - 4 \/ Cq.card + 2 <= e.d2 q - 4 at hsum_sl
 change Cp ∩ Cq = ∅ ->
   (Cp.card + 2 <= e.d2 p - 4 /\ Cq.card + 2 <= e.d2 q - 4) \/
   Cp.card + 3 <= e.d2 p - 4 \/ Cq.card + 3 <= e.d2 q - 4 \/
   (Cw.card + 2 <= e.d2 w - 4 /\ (Cp.card + 2 <= e.d2 p - 4 \/ Cq.card + 2 <= e.d2 q - 4)) at hdisj_pq
 have hRm2 : ∀ c ∈ R, e.m c = 2 := fun c hc => (hrest c (memp hc).1).1
 have hAcap2 : ∀ c ∈ R, (A c).card <= 2 := fun c hc => by have := hAcap c; rw [(hrest c (memp hc).1).2.2.2] at this; exact this
 have h012 : ∀ c, c ∈ Cw -> c ∈ Cp -> c ∉ Cq := fun c h0 h1 h2 => by
   have hsub : ({w, p, q} : (Finset (Fin 13))) ⊆ A c := isub (mfp h0).2 (isub (mfp h1).2 (ssir (mfp h2).2))
   have hc3 : ({w, p, q} : (Finset (Fin 13))).card = 3 := by
     rw [cinm (by simp only [mem_insert, mem_singleton, hwp, hwq, or_self, not_false_eq_true]), cpair hpq]
   have := clc hsub; have := hAcap2 c (mfp h0).1; omega
 have hU_card2 : ∀ {u : Fin 13} {Cu : Finset (Fin 7)}, (∀ c ∈ Cu, 2 <= e.avail u c) -> ∀ c ∈ Cu, 2 <= (U u c).card :=
   fun {u Cu} hu2 c hc => by
     rw [card_N2_sdiff_eq_avail e.L e.hlin u (e.S c) (not_mem_S_of_avail_pos e.L (e.S c) u (show 1 <= e.avail u c by have := hu2 c hc; omega))]
     exact hu2 c hc
 have hU_pair : ∀ u ca cb, ca ∈ R -> cb ∈ R -> ca ≠ cb -> e.d2 u - 4 <= (U u ca ∪ U u cb).card := fun u ca cb h1 h2 hne => by
   have h := p3_union_pair e u ca cb hne; rw [hRm2 ca h1, hRm2 cb h2] at h; exact h
 have hnotU : ∀ {a b : Fin 13}, ({a, b} : (Finset (Fin 13))) ∉ e.L -> ∀ c, b ∉ U a c :=
   fun hnL c hb => hnL (edge_of_N2 e.L e.hlin (msdp hb).1).1
 have hwS : ∀ c ∈ Cw, w ∉ e.S c := fun c hc => not_mem_S_of_avail_pos e.L (e.S c) w (show 1 <= e.avail w c by have := hw_av2 c hc; omega)
 have hpS : ∀ c ∈ Cp, p ∉ e.S c := fun c hc => not_mem_S_of_avail_pos e.L (e.S c) p (show 1 <= e.avail p c by have := hp_av2 c hc; omega)
 have hqS : ∀ c ∈ Cq, q ∉ e.S c := fun c hc => not_mem_S_of_avail_pos e.L (e.S c) q (show 1 <= e.avail q c by have := hq_av2 c hc; omega)
 have hpair_sub1 : ∀ (u z : Fin 13) (ca cb : Fin 7), ca ∈ R -> cb ∈ R -> ca ≠ cb ->
     e.d2 u - 5 <= ((U u ca \ {z}) ∪ (U u cb \ {z})).card := fun u z ca cb h1 h2 hne => by
   have hu := hU_pair u ca cb h1 h2 hne
   have hsub : U u ca ∪ U u cb ⊆ ((U u ca \ {z}) ∪ (U u cb \ {z})) ∪ {z} := fun x hx => by
     by_cases hxz : x = z; exact mur_ _ (hxz ▸ mss _)
     rcases mump hx with h | h
     · exact mul_ _ (mul_ _ (msdr ⟨h, fun hm => hxz (msmp hm)⟩))
     · exact mul_ _ (mur_ _ (msdr ⟨h, fun hm => hxz (msmp hm)⟩))
   have := clc hsub; have := cul ((U u ca \ {z}) ∪ (U u cb \ {z})) ({z} : (Finset (Fin 13))); rw [csing] at this; omega
 have hcard_sub1 : ∀ {u : Fin 13} {Cu : Finset (Fin 7)}, (∀ c ∈ Cu, 2 <= e.avail u c) ->
     ∀ (z : Fin 13), ∀ c ∈ Cu, 1 <= (U u c \ {z}).card := fun {u Cu} hu2 z c hc => by
   have h2 := hU_card2 hu2 c hc
   have := csdi (U u c) {z}
   have := clc (inter_subset_right : U u c ∩ {z} ⊆ {z}); rw [csing] at this; omega
 have mk_from_3 : ∀ (Cp' Cq' : Finset (Fin 7)) (hCp' : Cp' ⊆ Cp) (hCq' : Cq' ⊆ Cq)
     (fw : ↑Cw -> Fin 13) (fp : ↑Cp' -> Fin 13) (fq : ↑Cq' -> Fin 13),
     Function.Injective fw -> (∀ c, fw c ∈ U w c.1) ->
     Function.Injective fp -> (∀ c, fp c ∈ U p c.1) ->
     Function.Injective fq -> (∀ c, fq c ∈ U q c.1) ->
     (∀ (c : Fin 7) (h0 : c ∈ Cw) (h1 : c ∈ Cp'), fw ⟨c, h0⟩ ≠ fp ⟨c, h1⟩) ->
     (∀ (c : Fin 7) (h0 : c ∈ Cw) (h2 : c ∈ Cq'), fw ⟨c, h0⟩ ≠ fq ⟨c, h2⟩) ->
     (∀ (c : Fin 7) (h1 : c ∈ Cp') (h2 : c ∈ Cq'), fp ⟨c, h1⟩ ≠ fq ⟨c, h2⟩ /\ fp ⟨c, h1⟩ ≠ q /\ fq ⟨c, h2⟩ ≠ p) ->
     (∀ (c1 : ↑Cp') (c2 : ↑Cq'), ¬ (fp c1 = q /\ fq c2 = p)) ->
     (Cp' = Cp /\ Cq' = Cq) \/
     (∃ c0 ∈ Cp ∩ Cq, Cp' = Cp.erase c0 /\ Cq' = Cq.erase c0 /\ (∀ c : ↑Cp', fp c ≠ q) /\ (∀ c : ↑Cq', fq c ≠ p)) ->
     ∃ N_base : Fin 7 -> Finset (Finset (Fin 13)),
       (∀ c, N_base c ⊆ e.L.filter fun z => z.card = 2) /\
       (∀ c, ∀ e₁ ∈ N_base c, ∀ e₂ ∈ N_base c, e₁ ≠ e₂ -> Disjoint e₁ e₂) /\
       (∀ c, ∀ z ∈ N_base c, Disjoint z (e.S c)) /\
       (∀ c₁ c₂, c₁ ≠ c₂ -> Disjoint (N_base c₁) (N_base c₂)) /\
       (∀ c, c ∉ R -> N_base c = ∅) /\
       (∀ c ∈ R, ∀ x ∈ A c, ∃ z ∈ N_base c, x ∈ z) :=
   fun Cp' Cq' hCp' hCq' fw fp fq hfw_i hfw_m hfp_i hfp_m hfq_i hfq_m hdwp hdwq hdpq hnc_pq hmode => by
     obtain ⟨Nb0, a1, a2, a3, a4, a5, hcw0, hcp0, hcq0, hemp0, hmem0⟩ :=
       mk_nb_three e R hwp hwq hpq Cw Cp' Cq' (fsub _ _) (hCp'.trans (fsub _ _)) (hCq'.trans (fsub _ _))
         (fun c h0 h1 h2 => h012 c h0 (hCp' h1) (hCq' h2))
         hwS (fun c hc => hpS c (hCp' hc)) (fun c hc => hqS c (hCq' hc))
         fw hfw_i hfw_m fp hfp_i hfp_m fq hfq_i hfq_m
         (fun c h0 h1 => ⟨hdwp c h0 h1, fun h => hnotU hnwp c (h ▸ hfw_m ⟨c, h0⟩), fun h => hnotU (by rw [pair_comm]; exact hnwp) c (h ▸ hfp_m ⟨c, h1⟩)⟩)
         (fun c h0 h2 => ⟨hdwq c h0 h2, fun h => hnotU hnwq c (h ▸ hfw_m ⟨c, h0⟩), fun h => hnotU (by rw [pair_comm]; exact hnwq) c (h ▸ hfq_m ⟨c, h2⟩)⟩)
         hdpq
         (fun c0 _ ⟨h, _⟩ => hnotU hnwp c0.1 (h ▸ hfw_m c0))
         (fun c0 _ ⟨h, _⟩ => hnotU hnwq c0.1 (h ▸ hfw_m c0))
         hnc_pq
     rcases hmode with ⟨rfl, rfl⟩ | ⟨c0, hc0_sh, rfl, rfl, hfp_nq, hfq_np⟩
     · refine ⟨Nb0, a1, a2, a3, a4, a5, fun c hcR x hxA => ?_⟩
       have hxP : x ∈ ({w, p, q} : (Finset (Fin 13))) := hPeq ▸ hAsub c hxA
       rcases mimp hxP with hxw | hx'
       · rw [hxw] at hxA ⊢; exact hcw0 c (mfr ⟨hcR, hxA⟩)
       · rcases mimp hx' with hxp | hx''
         · rw [hxp] at hxA ⊢; exact hcp0 c (mfr ⟨hcR, hxA⟩)
         · rw [msmp hx''] at hxA ⊢; exact hcq0 c (mfr ⟨hcR, hxA⟩)
     · have hc0p := (minp hc0_sh).1; have hc0q := (minp hc0_sh).2
       have hc0_nw : c0 ∉ Cw := fun h => h012 c0 h hc0p hc0q
       have hdj_S0 : Disjoint ({p, q} : (Finset (Fin 13))) (e.S c0) := dlp fun u hu huS => by
         rcases mimp hu with rfl | hu'; exact hpS c0 hc0p huS; rw [msmp hu'] at huS; exact hqS c0 hc0q huS
       have hNb0_c0 : Nb0 c0 = ∅ := hemp0 c0 hc0_nw (nmer _ _) (nmer _ _)
       have hnu_pq : ∀ c, ({p, q} : (Finset (Fin 13))) ∉ Nb0 c := fun c hm => by
         rcases hmem0 c {p, q} hm with ⟨hw', hEq⟩ | ⟨hp', hEq⟩ | ⟨hq', hEq⟩
         · have hw_in : w ∈ ({p, q} : (Finset (Fin 13))) := hEq ▸ mis _ _
           rcases mimp hw_in with h | h; exact hwp h; exact hwq (msmp h)
         · have hq_in : q ∈ ({p, fp ⟨c, hp'⟩} : (Finset (Fin 13))) := hEq.symm ▸ mim (mss _)
           rcases mimp hq_in with h | h; exact hpq h.symm; exact hfp_nq ⟨c, hp'⟩ (msmp h).symm
         · have hp_in : p ∈ ({q, fq ⟨c, hq'⟩} : (Finset (Fin 13))) := hEq.symm ▸ mis _ _
           rcases mimp hp_in with h | h; exact hpq h; exact hfq_np ⟨c, hq'⟩ (msmp h).symm
       obtain ⟨Nb1, b1, b2, b3, b4, b5, hsub1, hm0, _⟩ :=
         add_edge_to_color e R Nb0 a1 a2 a3 a4 a5 (mfp hc0p).1 hpq hLpq hdj_S0
           (fun z hz => by rw [hNb0_c0] at hz; exact absurd hz (nme _)) hnu_pq
       refine ⟨Nb1, b1, b2, b3, b4, b5, fun c hcR x hxA => ?_⟩
       have hxP : x ∈ ({w, p, q} : (Finset (Fin 13))) := hPeq ▸ hAsub c hxA
       rcases mimp hxP with hxw | hx'
       · rw [hxw] at hxA ⊢; obtain ⟨z, hz, hxz⟩ := hcw0 c (mfr ⟨hcR, hxA⟩); exact ⟨z, hsub1 c hz, hxz⟩
       · rcases mimp hx' with hxp | hx''
         · rw [hxp] at hxA ⊢
           by_cases hc0' : c = c0; exact ⟨{p, q}, hc0' ▸ hm0, mis _ _⟩
           obtain ⟨z, hz, hxz⟩ := hcp0 c (memr ⟨hc0', mfr ⟨hcR, hxA⟩⟩); exact ⟨z, hsub1 c hz, hxz⟩
         · rw [msmp hx''] at hxA ⊢
           by_cases hc0' : c = c0; exact ⟨{p, q}, hc0' ▸ hm0, mim (mss _)⟩
           obtain ⟨z, hz, hxz⟩ := hcq0 c (memr ⟨hc0', mfr ⟨hcR, hxA⟩⟩); exact ⟨z, hsub1 c hz, hxz⟩
 by_cases hsh : (Cp ∩ Cq).Nonempty
 ·
   have hpeel_dir : ∀ (a b : Fin 13) (hab : a ≠ b) (Ca Cb : Finset (Fin 7))
       (h_eq : (a = p /\ b = q /\ Ca = Cp /\ Cb = Cq) \/ (a = q /\ b = p /\ Ca = Cq /\ Cb = Cp)),
       8 <= e.d2 b -> (Cb.card + 2 <= e.d2 b - 4 \/ Cw.card + 2 <= e.d2 w - 4) ->
       ∃ N_base : Fin 7 -> Finset (Finset (Fin 13)),
         (∀ c, N_base c ⊆ e.L.filter fun z => z.card = 2) /\
         (∀ c, ∀ e₁ ∈ N_base c, ∀ e₂ ∈ N_base c, e₁ ≠ e₂ -> Disjoint e₁ e₂) /\
         (∀ c, ∀ z ∈ N_base c, Disjoint z (e.S c)) /\
         (∀ c₁ c₂, c₁ ≠ c₂ -> Disjoint (N_base c₁) (N_base c₂)) /\
         (∀ c, c ∉ R -> N_base c = ∅) /\
         (∀ c ∈ R, ∀ x ∈ A c, ∃ z ∈ N_base c, x ∈ z) :=
     fun a b hab Ca Cb h_eq hdb8 hsl => by
       have hCaR : Ca ⊆ R := by rcases h_eq with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ <;> exact fsub _ _
       have hCbR : Cb ⊆ R := by rcases h_eq with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> exact fsub _ _
       have haS : ∀ c ∈ Ca, a ∉ e.S c := by rcases h_eq with ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩; exact hpS; exact hqS
       have hbS : ∀ c ∈ Cb, b ∉ e.S c := by rcases h_eq with ⟨_, rfl, _, rfl⟩ | ⟨_, rfl, _, rfl⟩; exact hqS; exact hpS
       have ha_av2 : ∀ c ∈ Ca, 2 <= e.avail a c := by rcases h_eq with ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩; exact hp_av2; exact hq_av2
       have hb_av2 : ∀ c ∈ Cb, 2 <= e.avail b c := by rcases h_eq with ⟨_, rfl, _, rfl⟩ | ⟨_, rfl, _, rfl⟩; exact hq_av2; exact hp_av2
       have hsa1 : Ca.card + 1 <= e.d2 a - 4 := by rcases h_eq with ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩; exact hsp1; exact hsq1
       have hsb1 : Cb.card + 1 <= e.d2 b - 4 := by rcases h_eq with ⟨_, rfl, _, rfl⟩ | ⟨_, rfl, _, rfl⟩; exact hsq1; exact hsp1
       have ha_ge2 : 2 <= Ca.card := by rcases h_eq with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩; exact hp_ge2; exact hq_ge2
       have hwa : w ≠ a := by rcases h_eq with ⟨rfl, _, _, _⟩ | ⟨rfl, _, _, _⟩; exact hwp; exact hwq
       have hwb : w ≠ b := by rcases h_eq with ⟨_, rfl, _, _⟩ | ⟨_, rfl, _, _⟩; exact hwq; exact hwp
       have hnwa : ({w, a} : (Finset (Fin 13))) ∉ e.L := by rcases h_eq with ⟨rfl, _, _, _⟩ | ⟨rfl, _, _, _⟩; exact hnwp; exact hnwq
       have hnwb : ({w, b} : (Finset (Fin 13))) ∉ e.L := by rcases h_eq with ⟨_, rfl, _, _⟩ | ⟨_, rfl, _, _⟩; exact hnwq; exact hnwp
       have hLab : ({a, b} : (Finset (Fin 13))) ∈ e.L := by rcases h_eq with ⟨rfl, rfl, _, _⟩ | ⟨rfl, rfl, _, _⟩; exact hLpq; rw [pair_comm]; exact hLpq
       have hsh_ab : (Ca ∩ Cb).Nonempty := by rcases h_eq with ⟨_, _, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩; exact hsh; rw [inter_comm]; exact hsh
       obtain ⟨c0, hc0_sh, hc0_min⟩ := exists_min_image (Ca ∩ Cb) (fun c => (U b c \ {a}).card) hsh_ab
       have hc0a := (minp hc0_sh).1; have hc0b := (minp hc0_sh).2
       let Ca' := Ca.erase c0; let Cb' := Cb.erase c0
       have hCa'_c : Ca'.card = Ca.card - 1 := ceom hc0a
       have hCb'_c : Cb'.card = Cb.card - 1 := ceom hc0b
       let Ua' : Fin 7 -> (Finset (Fin 13)) := fun c => U a c \ {b}
       let Ub' : Fin 7 -> (Finset (Fin 13)) := fun c => U b c \ {a}
       have hUb'_ge2 : ∀ c ∈ Ca' ∩ Cb', 2 <= (Ub' c).card := fun c hc => by
         have hc_sh : c ∈ Ca ∩ Cb := minr ⟨mme (minp hc).1, mme (minp hc).2⟩
         have hmin := hc0_min c hc_sh
         have hu := hpair_sub1 b a c0 c (hCbR hc0b) (hCbR (minp hc_sh).2) (memp (minp hc).2).1.symm
         have hle := cul (Ub' c0) (Ub' c); dsimp only [Ub'] at hle hmin ⊢; omega
       have h012_ab : ∀ c, c ∈ Cw -> c ∈ Ca' -> c ∉ Cb' := fun c h0 h1 h2 => by
         rcases h_eq with ⟨_, _, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩
         · exact h012 c h0 (mme h1) (mme h2)
         · exact h012 c h0 (mme h2) (mme h1)
       have finish_tri : (∃ (fw : ↑Cw -> Fin 13) (fa : ↑Ca' -> Fin 13) (fb : ↑Cb' -> Fin 13),
           Function.Injective fw /\ (∀ c, fw c ∈ U w c.1) /\
           Function.Injective fa /\ (∀ c, fa c ∈ Ua' c.1) /\
           Function.Injective fb /\ (∀ c, fb c ∈ Ub' c.1) /\
           (∀ (c : Fin 7) (h0 : c ∈ Cw) (h1 : c ∈ Ca'), fw ⟨c, h0⟩ ≠ fa ⟨c, h1⟩) /\
           (∀ (c : Fin 7) (h0 : c ∈ Cw) (h2 : c ∈ Cb'), fw ⟨c, h0⟩ ≠ fb ⟨c, h2⟩) /\
           (∀ (c : Fin 7) (h1 : c ∈ Ca') (h2 : c ∈ Cb'), fa ⟨c, h1⟩ ≠ fb ⟨c, h2⟩)) ->
           ∃ N_base : Fin 7 -> Finset (Finset (Fin 13)),
             (∀ c, N_base c ⊆ e.L.filter fun z => z.card = 2) /\
             (∀ c, ∀ e₁ ∈ N_base c, ∀ e₂ ∈ N_base c, e₁ ≠ e₂ -> Disjoint e₁ e₂) /\
             (∀ c, ∀ z ∈ N_base c, Disjoint z (e.S c)) /\
             (∀ c₁ c₂, c₁ ≠ c₂ -> Disjoint (N_base c₁) (N_base c₂)) /\
             (∀ c, c ∉ R -> N_base c = ∅) /\
             (∀ c ∈ R, ∀ x ∈ A c, ∃ z ∈ N_base c, x ∈ z) :=
         fun ⟨fw, fa, fb, h1, h2, h3, h4, h5, h6, d01, d02, d12⟩ => by
           have hfa_U : ∀ c : ↑Ca', fa c ∈ U a c.1 := fun c => (msdp (h4 c)).1
           have hfa_nb : ∀ c : ↑Ca', fa c ≠ b := fun c h => (msdp (h4 c)).2 (h ▸ mss _)
           have hfb_U : ∀ c : ↑Cb', fb c ∈ U b c.1 := fun c => (msdp (h6 c)).1
           have hfb_na : ∀ c : ↑Cb', fb c ≠ a := fun c h => (msdp (h6 c)).2 (h ▸ mss _)
           rcases h_eq with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
           · exact mk_from_3 Ca' Cb' (esub _ _) (esub _ _) fw fa fb h1 h2 h3 hfa_U h5 hfb_U
               d01 d02 (fun c h1' h2' => ⟨d12 c h1' h2', hfa_nb ⟨c, h1'⟩, hfb_na ⟨c, h2'⟩⟩)
               (fun c1 _ ⟨h, _⟩ => hfa_nb c1 h)
               (Or.inr ⟨c0, hc0_sh, rfl, rfl, hfa_nb, hfb_na⟩)
           · exact mk_from_3 Cb' Ca' (esub _ _) (esub _ _) fw fb fa h1 h2 h5 hfb_U h3 hfa_U
               d02 d01 (fun c h1' h2' => ⟨(d12 c h2' h1').symm, hfb_na ⟨c, h1'⟩, hfa_nb ⟨c, h2'⟩⟩)
               (fun c1 _ ⟨h, _⟩ => hfb_na c1 h)
               (Or.inr ⟨c0, inter_comm Cq Cp ▸ hc0_sh, rfl, rfl, hfb_na, hfa_nb⟩)
       rcases hsl with hsb2 | hsw2
       · by_cases hchain : ∃ c ∈ Cb' ∩ Cw, (Ub' c).card = 1 /\ (Cw ∩ Ca').card = 1 /\ ∃ k ∈ Cw ∩ Ca', (Ua' k).card = 1
         · obtain ⟨c, hc_bw, hUbc1, hwa1, k, hk_wa, hUak1⟩ := hchain
           have hc_b' := (minp hc_bw).1; have hc_w := (minp hc_bw).2
           have hc_b : c ∈ Cb := mme hc_b'
           have hk_w := (minp hk_wa).1; have hk_a' := (minp hk_wa).2
           have hk_a : k ∈ Ca := mme hk_a'
           have hkc : k ≠ c := fun h => h012_ab c hc_w (h ▸ hk_a') hc_b'
           have hc_na : c ∉ Ca := fun h => by
             rcases h_eq with ⟨_, _, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩
             · exact h012 c hc_w h hc_b
             · exact h012 c hc_w hc_b h
           have hk_nb : k ∉ Cb := fun h => by
             rcases h_eq with ⟨_, _, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩
             · exact h012 k hk_w hk_a h
             · exact h012 k hk_w h hk_a
           have hwa_eq : Cw ∩ Ca' = {k} := eoscl (fun x hx => by
             have hsub : ({k} : Finset (Fin 7)) ⊆ Cw ∩ Ca' := ssir hk_wa
             exact (eoscl hsub (by rw [csing]; omega)) ▸ hx) (by rw [csing]; omega)
           obtain ⟨z_b, hzb_eq⟩ := ce1p hUbc1
           obtain ⟨z_a, hza_eq⟩ := ce1p hUak1
           have hzb_Ub : z_b ∈ Ub' c := hzb_eq ▸ mss _
           have hza_Ua : z_a ∈ Ua' k := hza_eq ▸ mss _
           have hUb_c_eq : U b c = {a, z_b} := by
             have hsub : U b c ⊆ {a, z_b} := fun x hx => by
               by_cases hxa : x = a; exact hxa ▸ mis _ _
               have hm : x ∈ Ub' c := msdr ⟨hx, fun h => hxa (msmp h)⟩
               rw [hzb_eq, mem_singleton] at hm; exact hm ▸ mim (mss _)
             have h2 := hU_card2 hb_av2 c hc_b
             have hne : a ≠ z_b := fun h => (msdp hzb_Ub).2 (h ▸ mss _)
             exact eoscl hsub (by rw [cpair hne]; omega)
           have hUa_k_eq : U a k = {b, z_a} := by
             have hsub : U a k ⊆ {b, z_a} := fun x hx => by
               by_cases hxb : x = b; exact hxb ▸ mis _ _
               have hm : x ∈ Ua' k := msdr ⟨hx, fun h => hxb (msmp h)⟩
               rw [hza_eq, mem_singleton] at hm; exact hm ▸ mim (mss _)
             have h2 := hU_card2 ha_av2 k hk_a
             have hne : b ≠ z_a := fun h => (msdp hza_Ua).2 (h ▸ mss _)
             exact eoscl hsub (by rw [cpair hne]; omega)
           let Vw : Fin 7 -> (Finset (Fin 13)) := fun x => if x = k then (U w k).erase z_a else if x = c then (U w c).erase z_b else U w x
           have hVw1 : ∀ x ∈ Cw, 1 <= (Vw x).card := fun x hx => by
             have h2 := hU_card2 hw_av2 x hx; dsimp only [Vw]; split_ifs with h1' h2'
             · rw [h1'] at h2; by_cases hm : z_a ∈ U w k; rw [ceom hm]; omega; rw [eenm hm]; omega
             · rw [h2'] at h2; by_cases hm : z_b ∈ U w c; rw [ceom hm]; omega; rw [eenm hm]; omega
             · omega
           by_cases hVw_hall : ∀ S : Finset ↑Cw, S.card <= (S.biUnion fun x => Vw x.1).card
           ·
             obtain ⟨fw, hfw_inj, hfw_mem'⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective (fun x : ↑Cw => Vw x.1)).mp hVw_hall
             have hfw_U : ∀ x : ↑Cw, fw x ∈ U w x.1 := fun x => by
               have hm := hfw_mem' x; dsimp only [Vw] at hm; split_ifs at hm with h1 h2
               · exact h1 ▸ mme hm
               · exact h2 ▸ mme hm
               · exact hm
             have hfw_k_nza : fw ⟨k, hk_w⟩ ≠ z_a := by
               have hm := hfw_mem' ⟨k, hk_w⟩; dsimp only [Vw] at hm; rw [if_pos rfl] at hm; exact (memp hm).1
             have hfw_c_nzb : fw ⟨c, hc_w⟩ ≠ z_b := by
               have hm := hfw_mem' ⟨c, hc_w⟩; dsimp only [Vw] at hm; rw [if_neg hkc.symm, if_pos rfl] at hm; exact (memp hm).1
             let Ca'' := Ca'.erase k
             have hUa''_big : ∀ x ∈ Ca'', Ca''.card <= (Ua' x \ {z_a}).card := fun x hx => by
               have hu := hU_pair a k x (hCaR hk_a) (hCaR (mme (mme hx))) (memp hx).1.symm
               have hsub : U a k ∪ U a x ⊆ ({b, z_a} : (Finset (Fin 13))) ∪ (Ua' x \ {z_a}) := fun u hu' => by
                 by_cases hm : u ∈ ({b, z_a} : (Finset (Fin 13))); exact mul_ _ hm
                 rcases mump hu' with h | h; exact absurd (hUa_k_eq ▸ h) hm
                 exact mur_ _ (msdr ⟨msdr ⟨h, fun h1 => hm (msmp h1 ▸ mis _ _)⟩,
                   fun h1 => hm (msmp h1 ▸ mim (mss _))⟩)
               have := clc hsub; have := cul ({b, z_a} : (Finset (Fin 13))) (Ua' x \ {z_a})
               have hne : b ≠ z_a := fun h => (msdp hza_Ua).2 (h ▸ mss _)
               have := cpair hne; have hc_er : Ca''.card = Ca'.card - 1 := ceom hk_a'; omega
             obtain ⟨fa0, hfa0_inj, hfa0_mem⟩ := hall_single Ca'' (fun x => Ua' x \ {z_a})
               (fun x hx => by have := hUa''_big x hx; have := cp_r ⟨x, hx⟩; omega)
               (fun ca ha _ _ _ => (hUa''_big ca ha).trans (clc subset_union_left))
             let fa : ↑Ca' -> Fin 13 := fun x => if hx : x.1 = k then z_a else fa0 ⟨x.1, memr ⟨hx, x.2⟩⟩
             have hfa_inj : Function.Injective fa := fun x1 x2 hEq => by
               dsimp only [fa] at hEq; split_ifs at hEq with h1 h2 h2
               · exact Subtype.ext (h1.trans h2.symm)
               · exact absurd hEq.symm (fun h => (msdp (hfa0_mem ⟨x2.1, memr ⟨h2, x2.2⟩⟩)).2 (h ▸ mss _))
               · exact absurd hEq (fun h => (msdp (hfa0_mem ⟨x1.1, memr ⟨h1, x1.2⟩⟩)).2 (h ▸ mss _))
               · exact Subtype.ext (congrArg (fun z : ↑Ca'' => z.1) (hfa0_inj hEq))
             have hfa_mem : ∀ x : ↑Ca', fa x ∈ Ua' x.1 := fun x => by
               dsimp only [fa]; split_ifs with h1; exact h1.symm ▸ hza_Ua; exact (msdp (hfa0_mem ⟨x.1, memr ⟨h1, x.2⟩⟩)).1
             let Cb'' := Cb'.erase c
             let Vb : Fin 7 -> (Finset (Fin 13)) := fun x =>
               let B0 := Ub' x \ {z_b}
               if hw' : x ∈ Cw then B0.erase (fw ⟨x, hw'⟩) else if ha' : x ∈ Ca' then B0.erase (fa ⟨x, ha'⟩) else B0
             have hVb_big : ∀ x ∈ Cb'', Cb''.card <= (Vb x).card := fun x hx => by
               have hu := hU_pair b c x (hCbR hc_b) (hCbR (mme (mme hx))) (memp hx).1.symm
               have hsub : U b c ∪ U b x ⊆ ({a, z_b} : (Finset (Fin 13))) ∪ (Ub' x \ {z_b}) := fun u hu' => by
                 by_cases hm : u ∈ ({a, z_b} : (Finset (Fin 13))); exact mul_ _ hm
                 rcases mump hu' with h | h; exact absurd (hUb_c_eq ▸ h) hm
                 exact mur_ _ (msdr ⟨msdr ⟨h, fun h1 => hm (msmp h1 ▸ mis _ _)⟩,
                   fun h1 => hm (msmp h1 ▸ mim (mss _))⟩)
               have := clc hsub; have := cul ({a, z_b} : (Finset (Fin 13))) (Ub' x \ {z_b})
               have hne : a ≠ z_b := fun h => (msdp hzb_Ub).2 (h ▸ mss _)
               have := cpair hne; have hc_er : Cb''.card = Cb'.card - 1 := ceom hc_b'
               dsimp only [Vb]; split_ifs with hw' ha'
               · by_cases hm : fw ⟨x, hw'⟩ ∈ Ub' x \ {z_b}; rw [ceom hm]; omega; rw [eenm hm]; omega
               · by_cases hm : fa ⟨x, ha'⟩ ∈ Ub' x \ {z_b}; rw [ceom hm]; omega; rw [eenm hm]; omega
               · omega
             obtain ⟨fb0, hfb0_inj, hfb0_mem⟩ := hall_single Cb'' Vb
               (fun x hx => by have := hVb_big x hx; have := cp_r ⟨x, hx⟩; omega)
               (fun ca ha _ _ _ => (hVb_big ca ha).trans (clc subset_union_left))
             have hfb0_sub : ∀ x : ↑Cb'', fb0 x ∈ Ub' x.1 \ {z_b} := fun x => by
               have hm := hfb0_mem x; dsimp only [Vb] at hm; split_ifs at hm
               · exact mme hm
               · exact mme hm
               · exact hm
             let fb : ↑Cb' -> Fin 13 := fun x => if hx : x.1 = c then z_b else fb0 ⟨x.1, memr ⟨hx, x.2⟩⟩
             have hfb_inj : Function.Injective fb := fun x1 x2 hEq => by
               dsimp only [fb] at hEq; split_ifs at hEq with h1 h2 h2
               · exact Subtype.ext (h1.trans h2.symm)
               · exact absurd hEq.symm (fun h => (msdp (hfb0_sub ⟨x2.1, memr ⟨h2, x2.2⟩⟩)).2 (h ▸ mss _))
               · exact absurd hEq (fun h => (msdp (hfb0_sub ⟨x1.1, memr ⟨h1, x1.2⟩⟩)).2 (h ▸ mss _))
               · exact Subtype.ext (congrArg (fun z : ↑Cb'' => z.1) (hfb0_inj hEq))
             have hfb_mem : ∀ x : ↑Cb', fb x ∈ Ub' x.1 := fun x => by
               dsimp only [fb]; split_ifs with h1; exact h1.symm ▸ hzb_Ub; exact (msdp (hfb0_sub ⟨x.1, memr ⟨h1, x.2⟩⟩)).1
             refine finish_tri ⟨fw, fa, fb, hfw_inj, hfw_U, hfa_inj, hfa_mem, hfb_inj, hfb_mem, fun x h0 h1 => ?_, fun x h0 h2 => ?_, fun x h1 h2 => ?_⟩
             · have hxk : x = k := msmp (hwa_eq ▸ minr ⟨h0, h1⟩)
               subst hxk; dsimp only [fa]; rw [dif_pos rfl]; exact hfw_k_nza
             · dsimp only [fb]; split_ifs with hxc
               · subst hxc; exact hfw_c_nzb
               · have hm := hfb0_mem ⟨x, memr ⟨hxc, h2⟩⟩; dsimp only [Vb] at hm; rw [dif_pos h0] at hm
                 exact (memp hm).1.symm
             · dsimp only [fb]; split_ifs with hxc
               · exact absurd (hxc ▸ h1) (fun h => hc_na (mme h))
               · have hm := hfb0_mem ⟨x, memr ⟨hxc, h2⟩⟩; dsimp only [Vb] at hm
                 have hnw : x ∉ Cw := fun h0 => h012_ab x h0 h1 h2
                 rw [dif_neg hnw, dif_pos h1] at hm; exact (memp hm).1.symm
           ·
             push_neg at hVw_hall
             obtain ⟨S, hS⟩ := hVw_hall
             have hS_ge2 : 2 <= S.card := by
               by_contra hlt; push_neg at hlt
               by_cases h0 : S.card = 0; omega
               obtain ⟨x, hx⟩ := cp_p (by omega : 0 < S.card)
               have := clc (sbum (fun y : ↑Cw => Vw y.1) hx); have := hVw1 x.1 x.2; omega
             have hS_sub_kc : ∀ x ∈ S, x.1 = k \/ x.1 = c := fun x hx => by
               by_contra hne; push_neg at hne
               obtain ⟨y, hy⟩ := cp_p (by rw [ceom hx]; omega : 0 < (S.erase x).card)
               have hxy : x.1 ≠ y.1 := fun h => (memp hy).1 (Subtype.ext h.symm)
               have hu := hU_pair w x.1 y.1 (mfp x.2).1 (mfp y.2).1 hxy
               have hVwx : Vw x.1 = U w x.1 := by dsimp only [Vw]; rw [if_neg hne.1, if_neg hne.2]
               have hsub1 : U w x.1 ∪ U w y.1 ⊆ (Vw x.1 ∪ Vw y.1) ∪ (if y.1 = k then {z_a} else if y.1 = c then {z_b} else ∅) := fun u hu' => by
                 rcases mump hu' with h1 | h1
                 · exact mul_ _ (mul_ _ (hVwx.symm ▸ h1))
                 · by_cases h1' : y.1 = k
                   · rw [if_pos h1']; by_cases huz : u = z_a; exact mur_ _ (huz ▸ mss _)
                     exact mul_ _ (mur_ _ (by dsimp only [Vw]; rw [if_pos h1']; exact memr ⟨huz, h1' ▸ h1⟩))
                   · by_cases h2' : y.1 = c
                     · rw [if_neg h1', if_pos h2']; by_cases huz : u = z_b; exact mur_ _ (huz ▸ mss _)
                       exact mul_ _ (mur_ _ (by dsimp only [Vw]; rw [if_neg h1', if_pos h2']; exact memr ⟨huz, h2' ▸ h1⟩))
                     · rw [if_neg h1', if_neg h2']
                       exact mul_ _ (mur_ _ (by dsimp only [Vw]; rw [if_neg h1', if_neg h2']; exact h1))
               have hsub2 : Vw x.1 ∪ Vw y.1 ⊆ S.biUnion fun z => Vw z.1 :=
                 usub (sbum (fun z : ↑Cw => Vw z.1) hx) (sbum (fun z : ↑Cw => Vw z.1) (mme hy))
               have h1 := clc hsub1; have h2 := cul (Vw x.1 ∪ Vw y.1) (if y.1 = k then ({z_a} : (Finset (Fin 13))) else if y.1 = c then {z_b} else ∅)
               have h3 : (if y.1 = k then ({z_a} : (Finset (Fin 13))) else if y.1 = c then {z_b} else ∅).card <= 1 := by split_ifs <;> simp
               have h4 := clc hsub2; have hSle : S.card <= Cw.card := (clc (suniv S)).trans (by rw [cuniv, Fintype.card_coe]); omega
             have hkS : (⟨k, hk_w⟩ : ↑Cw) ∈ S := by
               by_contra hnk
               have hsub : S ⊆ {⟨c, hc_w⟩} := fun x hx => mem_singleton.mpr (Subtype.ext ((hS_sub_kc x hx).resolve_left (fun h => hnk ((show x = ⟨k, hk_w⟩ from Subtype.ext h) ▸ hx))))
               have := clc hsub; rw [csing] at this; omega
             have hcS : (⟨c, hc_w⟩ : ↑Cw) ∈ S := by
               by_contra hnc
               have hsub : S ⊆ {⟨k, hk_w⟩} := fun x hx => mem_singleton.mpr (Subtype.ext ((hS_sub_kc x hx).resolve_right (fun h => hnc ((show x = ⟨c, hc_w⟩ from Subtype.ext h) ▸ hx))))
               have := clc hsub; rw [csing] at this; omega
             have hS_card2 : S.card = 2 := by
               have hsub : S ⊆ {⟨k, hk_w⟩, ⟨c, hc_w⟩} := fun x hx => by
                 rcases hS_sub_kc x hx with h | h; exact mem_insert.mpr (Or.inl (Subtype.ext h)); exact mem_insert.mpr (Or.inr (mem_singleton.mpr (Subtype.ext h)))
               have := clc hsub; have := cpair (show (⟨k, hk_w⟩ : ↑Cw) ≠ ⟨c, hc_w⟩ from fun h => hkc (congrArg Subtype.val h)); omega
             have hB_card1 : (S.biUnion fun x => Vw x.1).card = 1 := by
               have hle := clc (sbum (fun x : ↑Cw => Vw x.1) hkS)
               change (Vw k).card <= (S.biUnion fun x : ↑Cw => Vw x.1).card at hle
               have := hVw1 k hk_w; omega
             obtain ⟨r, hr_eq⟩ := ce1p hB_card1
             have hVwk : Vw k = {r} := eoscl (hr_eq ▸ sbum (fun x : ↑Cw => Vw x.1) hkS) (by rw [csing]; exact hVw1 k hk_w)
             have hVwc : Vw c = {r} := eoscl (hr_eq ▸ sbum (fun x : ↑Cw => Vw x.1) hcS) (by rw [csing]; exact hVw1 c hc_w)
             have hr_Uk : r ∈ U w k := by
               have hm : r ∈ (U w k).erase z_a := by have h := hVwk; dsimp only [Vw] at h; rw [if_pos rfl] at h; exact h ▸ mss r
               exact mme hm
             have hr_nza : r ≠ z_a := by
               have hm : r ∈ (U w k).erase z_a := by have h := hVwk; dsimp only [Vw] at h; rw [if_pos rfl] at h; exact h ▸ mss r
               exact (memp hm).1
             have hr_nzb : r ≠ z_b := by
               have hm : r ∈ (U w c).erase z_b := by have h := hVwc; dsimp only [Vw] at h; rw [if_neg hkc.symm, if_pos rfl] at h; exact h ▸ mss r
               exact (memp hm).1
             have hzb_Uwc : z_b ∈ U w c := by
               by_contra hnz
               have heq : (U w c).erase z_b = U w c := eenm hnz
               have h := hVwc; dsimp only [Vw] at h; rw [if_neg hkc.symm, if_pos rfl, heq] at h
               have := hU_card2 hw_av2 c hc_w; rw [h, csing] at this; omega
             have hCw_eq : Cw = {k, c} := by
               have hUk_sub : U w k ⊆ {z_a, r} := fun u hu => by
                 by_cases h1 : u = z_a; exact h1 ▸ mis _ _
                 have hm : u ∈ Vw k := by dsimp only [Vw]; rw [if_pos rfl]; exact memr ⟨h1, hu⟩
                 rw [hVwk, mem_singleton] at hm; exact hm ▸ mim (mss _)
               have hUc_sub : U w c ⊆ {z_b, r} := fun u hu => by
                 by_cases h1 : u = z_b; exact h1 ▸ mis _ _
                 have hm : u ∈ Vw c := by dsimp only [Vw]; rw [if_neg hkc.symm, if_pos rfl]; exact memr ⟨h1, hu⟩
                 rw [hVwc, mem_singleton] at hm; exact hm ▸ mim (mss _)
               have hu := hU_pair w k c (mfp hk_w).1 (mfp hc_w).1 hkc
               have hsub_u : U w k ∪ U w c ⊆ {z_a, z_b, r} := usub
                 (hUk_sub.trans (isub (mis _ _) (ssir (mim (mim (mss _))))))
                 (hUc_sub.trans (isub (mim (mis _ _)) (ssir (mim (mim (mss _))))))
               have hc3 : ({z_a, z_b, r} : (Finset (Fin 13))).card <= 3 := (cil z_a {z_b, r}).trans (by have := cil z_b {r}; rw [csing] at this; omega)
               have := clc hsub_u; have hsub_kc : ({k, c} : Finset (Fin 7)) ⊆ Cw := isub hk_w (ssir hc_w)
               exact (eoscl hsub_kc (by rw [cpair hkc]; omega)).symm
             let Cb_nc := Cb.erase c
             have hUb_nc_ge2 : ∀ x ∈ Cb_nc, 2 <= (Ub' x).card := fun x hx => by
               have hu := hU_pair b c x (hCbR hc_b) (hCbR (mme hx)) (memp hx).1.symm
               have hsub : U b c ∪ U b x ⊆ ({a, z_b} : (Finset (Fin 13))) ∪ Ub' x := fun u hu' => by
                 by_cases hm : u ∈ ({a, z_b} : (Finset (Fin 13))); exact mul_ _ hm
                 rcases mump hu' with h | h; exact absurd (hUb_c_eq ▸ h) hm
                 exact mur_ _ (msdr ⟨h, fun h1 => hm (msmp h1 ▸ mis _ _)⟩)
               have := clc hsub; have := cul ({a, z_b} : (Finset (Fin 13))) (Ub' x)
               have hne : a ≠ z_b := fun h => (msdp hzb_Ub).2 (h ▸ mss _)
               have := cpair hne; omega
             obtain ⟨fa, fb, hfa_inj, hfa_mem, hfb_inj, hfb_mem, hdj_ab⟩ :=
               hall_two_vertex_match_slack2 Ca Cb_nc Ua' Ub'
                 (fun x hx => hcard_sub1 ha_av2 b x hx)
                 (fun ca ha cb hb hne => by have := hpair_sub1 a b ca cb (hCaR ha) (hCaR hb) hne; dsimp only [Ua']; omega)
                 (fun x hx => by have := hUb_nc_ge2 x hx; omega)
                 (fun x hx => hUb_nc_ge2 x (minp hx).2)
                 (fun ca ha cb hb hne => by
                   have := hpair_sub1 b a ca cb (hCbR (mme ha)) (hCbR (mme hb)) hne
                   have hc_er : Cb_nc.card = Cb.card - 1 := ceom hc_b; dsimp only [Ub']; omega)
             have hfa_U : ∀ x : ↑Ca, fa x ∈ U a x.1 := fun x => (msdp (hfa_mem x)).1
             have hfa_nb : ∀ x : ↑Ca, fa x ≠ b := fun x h => (msdp (hfa_mem x)).2 (h ▸ mss _)
             have hfb_U : ∀ x : ↑Cb_nc, fb x ∈ U b x.1 := fun x => (msdp (hfb_mem x)).1
             have hfb_na : ∀ x : ↑Cb_nc, fb x ≠ a := fun x h => (msdp (hfb_mem x)).2 (h ▸ mss _)
             obtain ⟨Nb0, a1, a2, a3, a4, a5, _, hcov_a0, hcov_b0, _, hemp0, hmem0⟩ :=
               mk_nb_two e R hab Ca Cb_nc hCaR (fun x hx => hCbR (mme hx)) haS (fun x hx => hbS x (mme hx))
                 none (fun _ h => absurd h (by simp)) fa hfa_inj hfa_U hfa_nb fb hfb_inj hfb_U hfb_na hdj_ab
             have ha_nSc : a ∉ e.S c := (msdp (hUb_c_eq ▸ mis a {z_b} : a ∈ U b c)).2
             have hdj_ab_Sc : Disjoint ({a, b} : (Finset (Fin 13))) (e.S c) := dlp fun u hu huS => by
               rcases mimp hu with rfl | hu'; exact ha_nSc huS; rw [msmp hu'] at huS; exact hbS c hc_b huS
             have hNb0_c : Nb0 c = ∅ := hemp0 c (by simp) hc_na (nmer _ _)
             have hnu_ab : ∀ x, ({a, b} : (Finset (Fin 13))) ∉ Nb0 x := fun x hm => by
               rcases hmem0 x {a, b} hm with ⟨h', _⟩ | ⟨ha', hEq⟩ | ⟨hb', hEq⟩
               · exact absurd h' (by simp)
               · have hb_in : b ∈ ({a, fa ⟨x, ha'⟩} : (Finset (Fin 13))) := hEq.symm ▸ mim (mss _)
                 rcases mimp hb_in with h | h; exact hab h.symm; exact hfa_nb ⟨x, ha'⟩ (msmp h).symm
               · have ha_in : a ∈ ({b, fb ⟨x, hb'⟩} : (Finset (Fin 13))) := hEq.symm ▸ mis _ _
                 rcases mimp ha_in with h | h; exact hab h; exact hfb_na ⟨x, hb'⟩ (msmp h).symm
             obtain ⟨Nb1, b1, b2, b3, b4, b5, hsub1, hm_ab, hdef1⟩ :=
               add_edge_to_color e R Nb0 a1 a2 a3 a4 a5 (hCbR hc_b) hab hLab hdj_ab_Sc
                 (fun z hz => by rw [hNb0_c] at hz; exact absurd hz (nme _)) hnu_ab
             obtain ⟨hLwzb, _, hzb_nw⟩ := edge_of_N2 e.L e.hlin (msdp hzb_Uwc).1
             have hzb_na : z_b ≠ a := fun h => (msdp hzb_Ub).2 (h ▸ mss _)
             have hzb_nb : z_b ≠ b := (edge_of_N2 e.L e.hlin (msdp (msdp hzb_Ub).1).1).2.2
             have hdj_wzb_Sc : Disjoint ({w, z_b} : (Finset (Fin 13))) (e.S c) := dlp fun u hu huS => by
               rcases mimp hu with rfl | hu'; exact hwS c hc_w huS; rw [msmp hu'] at huS; exact (msdp hzb_Uwc).2 huS
             have hnu_w_other : ∀ (z : Fin 13), z ≠ a -> z ≠ b -> ∀ x, ({w, z} : (Finset (Fin 13))) ∉ Nb1 x := fun z hza' hzb' x hm => by
               rw [hdef1 x] at hm
               have hm0 : ({w, z} : (Finset (Fin 13))) ∈ Nb0 x := by
                 split_ifs at hm with hx
                 · rcases mimp hm with hEq | h'
                   · have hw_in : w ∈ ({a, b} : (Finset (Fin 13))) := hEq ▸ mis _ _
                     rcases mimp hw_in with h | h; exact absurd h hwa; exact absurd (msmp h) hwb
                   · exact h'
                 · exact hm
               rcases hmem0 x {w, z} hm0 with ⟨h', _⟩ | ⟨ha', hEq⟩ | ⟨hb', hEq⟩
               · exact absurd h' (by simp)
               · have ha_in : a ∈ ({w, z} : (Finset (Fin 13))) := hEq ▸ mis _ _
                 rcases mimp ha_in with h | h; exact hwa h.symm; exact hza' (msmp h).symm
               · have hb_in : b ∈ ({w, z} : (Finset (Fin 13))) := hEq ▸ mis _ _
                 rcases mimp hb_in with h | h; exact hwb h.symm; exact hzb' (msmp h).symm
             obtain ⟨Nb2, c1', c2', c3', c4', c5', hsub2, hm_wzb, hdef2⟩ :=
               add_edge_to_color e R Nb1 b1 b2 b3 b4 b5 (mfp hc_w).1 hzb_nw.symm hLwzb hdj_wzb_Sc
                 (fun z hz => by
                   rw [hdef1 c, if_pos rfl, hNb0_c] at hz; rw [msmp hz]
                   refine dlp fun u hu1 hu2 => ?_
                   rcases mimp hu1 with rfl | hu1'
                   · rcases mimp hu2 with h | h; exact hwa h; exact hwb (msmp h)
                   · rw [msmp hu1'] at hu2; rcases mimp hu2 with h | h; exact hzb_na h; exact hzb_nb (msmp h))
                 (hnu_w_other z_b hzb_na hzb_nb)
             obtain ⟨hLwr, _, hr_nw⟩ := edge_of_N2 e.L e.hlin (msdp hr_Uk).1
             have hr_na : r ≠ a := fun h => hnotU hnwa k (h ▸ hr_Uk)
             have hr_nb : r ≠ b := fun h => hnotU hnwb k (h ▸ hr_Uk)
             have hdj_wr_Sk : Disjoint ({w, r} : (Finset (Fin 13))) (e.S k) := dlp fun u hu huS => by
               rcases mimp hu with rfl | hu'; exact hwS k hk_w huS; rw [msmp hu'] at huS; exact (msdp hr_Uk).2 huS
             have hfa_k_eq : fa ⟨k, hk_a⟩ = z_a := msmp (hza_eq ▸ hfa_mem ⟨k, hk_a⟩)
             obtain ⟨Nb3, d1, d2, d3, d4, d5, hsub3, hm_wr, _⟩ :=
               add_edge_to_color e R Nb2 c1' c2' c3' c4' c5' (mfp hk_w).1 hr_nw.symm hLwr hdj_wr_Sk
                 (fun z hz => by
                   rw [hdef2 k, if_neg hkc, hdef1 k, if_neg hkc] at hz
                   rcases hmem0 k z hz with ⟨h', _⟩ | ⟨ha', rfl⟩ | ⟨hb', _⟩
                   · exact absurd h' (by simp)
                   · rw [hfa_k_eq]; refine dlp fun u hu1 hu2 => ?_
                     rcases mimp hu1 with huw | hu1'
                     · rw [huw] at hu2; rcases mimp hu2 with h | h; exact hwa h
                       exact hnotU (by rw [pair_comm]; exact hnwa) k (by have hEq : w = z_a := msmp h; exact hEq ▸ (msdp hza_Ua).1)
                     · rw [msmp hu1'] at hu2; rcases mimp hu2 with h | h; exact hr_na h; exact hr_nza (msmp h)
                   · exact absurd (mme hb') hk_nb)
                 (fun x hm => by
                   rw [hdef2 x] at hm; split_ifs at hm with hx
                   · rcases mimp hm with hEq | h'
                     · have hr_in : r ∈ ({w, z_b} : (Finset (Fin 13))) := hEq ▸ mim (mss _)
                       rcases mimp hr_in with h | h; exact hr_nw h; exact hr_nzb (msmp h)
                     · exact hnu_w_other r hr_na hr_nb x h'
                   · exact hnu_w_other r hr_na hr_nb x hm)
             refine ⟨Nb3, d1, d2, d3, d4, d5, fun x hxR u huA => ?_⟩
             have huP : u ∈ ({w, a, b} : (Finset (Fin 13))) := by
               have h1 : u ∈ ({w, p, q} : (Finset (Fin 13))) := hPeq ▸ hAsub x huA
               rcases h_eq with ⟨hap, hbq, _, _⟩ | ⟨haq, hbp, _, _⟩
               · rw [hap, hbq]; exact h1
               · rw [haq, hbp]
                 rcases mimp h1 with h | h; exact h ▸ mis _ _
                 rcases mimp h with h' | h'; exact mim (mim (mem_singleton.mpr h'))
                 exact mim (msmp h' ▸ mis _ _)
             rcases mimp huP with huw | hu'
             · rw [huw] at huA ⊢
               have hxw : x ∈ ({k, c} : Finset (Fin 7)) := hCw_eq ▸ mfr ⟨hxR, huA⟩
               rcases mimp hxw with hxk | hxc
               · rw [hxk]; exact ⟨({w, r} : (Finset (Fin 13))), hm_wr, mis _ _⟩
               · rw [msmp hxc]; exact ⟨({w, z_b} : (Finset (Fin 13))), hsub3 c hm_wzb, mis _ _⟩
             · rcases mimp hu' with hua | hu''
               · rw [hua] at huA ⊢
                 have hxa : x ∈ Ca := by rcases h_eq with ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩ <;> exact mfr ⟨hxR, huA⟩
                 obtain ⟨z, hz, huz⟩ := hcov_a0 x hxa; exact ⟨z, hsub3 x (hsub2 x (hsub1 x hz)), huz⟩
               · rw [msmp hu''] at huA ⊢
                 have hxb : x ∈ Cb := by rcases h_eq with ⟨_, rfl, _, rfl⟩ | ⟨_, rfl, _, rfl⟩ <;> exact mfr ⟨hxR, huA⟩
                 by_cases hxc : x = c; rw [hxc]; exact ⟨({a, b} : (Finset (Fin 13))), hsub3 c (hsub2 c hm_ab), mim (mss _)⟩
                 obtain ⟨z, hz, huz⟩ := hcov_b0 x (memr ⟨hxc, hxb⟩); exact ⟨z, hsub3 x (hsub2 x (hsub1 x hz)), huz⟩
         ·
           refine finish_tri (hall_three_general Cw Ca' Cb' h012_ab (U w) Ua' Ub'
             (fun c hc => by have := hU_card2 hw_av2 c hc; omega)
             (fun ca ha cb hb hne => by have := hU_pair w ca cb (mfp ha).1 (mfp hb).1 hne; omega)
             (fun c hc => hcard_sub1 ha_av2 b c (mme hc))
             (fun ca ha cb hb hne => by have := hpair_sub1 a b ca cb (hCaR (mme ha)) (hCaR (mme hb)) hne; dsimp only [Ua']; omega)
             (fun c hc => hcard_sub1 hb_av2 a c (mme hc))
             (fun ca ha cb hb hne => by have := hpair_sub1 b a ca cb (hCbR (mme ha)) (hCbR (mme hb)) hne; dsimp only [Ub']; omega)
             (fun c hc ⟨_, h1⟩ => by have := hU_card2 hw_av2 c (minp hc).1; omega)
             (fun c hc ⟨_, h1⟩ => by have := hU_card2 hw_av2 c (minp hc).1; omega)
             (fun c hc ⟨hEq, h1⟩ => by have := hUb'_ge2 c hc; rw [hEq] at h1; omega)
             (fun c hc h1 => ⟨fun _ => Or.inr fun k hk => hU_card2 hw_av2 k (minp hk).1,
               fun hc0 => by
                 by_cases hge2 : 2 <= (Cw ∩ Ca').card; exact Or.inl hge2
                 refine Or.inr fun k hk => ?_
                 have h1k := hcard_sub1 ha_av2 b k (mme (minp hk).2)
                 have hwa1 : (Cw ∩ Ca').card = 1 := by have := cp_r ⟨k, hk⟩; omega
                 by_contra hlt; push_neg at hlt; dsimp only [Ua'] at hlt
                 exact hchain ⟨c, minr ⟨hc, hc0⟩, h1, hwa1, k, hk, by dsimp only [Ua']; omega⟩⟩))
       · refine finish_tri (by
           obtain ⟨fa, fb, fw, h1, h2, h3, h4, h5, h6, d01, d02, d12⟩ :=
             hall_three_general Ca' Cb' Cw (fun c h0 h1 h2 => h012_ab c h2 h0 h1) Ua' Ub' (U w)
               (fun c hc => hcard_sub1 ha_av2 b c (mme hc))
               (fun ca ha cb hb hne => by have := hpair_sub1 a b ca cb (hCaR (mme ha)) (hCaR (mme hb)) hne; dsimp only [Ua']; omega)
               (fun c hc => hcard_sub1 hb_av2 a c (mme hc))
               (fun ca ha cb hb hne => by have := hpair_sub1 b a ca cb (hCbR (mme ha)) (hCbR (mme hb)) hne; dsimp only [Ub']; omega)
               (fun c hc => by have := hU_card2 hw_av2 c hc; omega)
               (fun ca ha cb hb hne => by have := hU_pair w ca cb (mfp ha).1 (mfp hb).1 hne; omega)
               (fun c hc ⟨hEq, h1⟩ => by have := hUb'_ge2 c hc; rw [hEq] at h1; omega)
               (fun c hc ⟨hEq, h1⟩ => by have := hU_card2 hw_av2 c (minp hc).2; rw [hEq] at h1; omega)
               (fun c hc ⟨hEq, h1⟩ => by have := hU_card2 hw_av2 c (minp hc).2; rw [hEq] at h1; omega)
               (fun c hc h1 => by have := hU_card2 hw_av2 c hc; omega)
           exact ⟨fw, fa, fb, h5, h6, h1, h2, h3, h4, fun c h0 h1 => (d02 c h1 h0).symm, fun c h0 h2 => (d12 c h2 h0).symm, d01⟩)
   rcases hsum_sl with hsw2 | hsp2 | hsq2
   · rcases h8pq with hdp8 | hdq8
     · exact hpeel_dir q p hpq.symm Cq Cp (Or.inr ⟨rfl, rfl, rfl, rfl⟩) hdp8 (Or.inr hsw2)
     · exact hpeel_dir p q hpq Cp Cq (Or.inl ⟨rfl, rfl, rfl, rfl⟩) hdq8 (Or.inr hsw2)
   · exact hpeel_dir q p hpq.symm Cq Cp (Or.inr ⟨rfl, rfl, rfl, rfl⟩) (by omega) (Or.inl hsp2)
   · exact hpeel_dir p q hpq Cp Cq (Or.inl ⟨rfl, rfl, rfl, rfl⟩) (by omega) (Or.inl hsq2)
 ·
   have hdisj : Cp ∩ Cq = ∅ := not_nonempty_iff_eq_empty.mp hsh
   have hcases := hdisj_pq hdisj
   have horient : ∀ (a b : Fin 13) (hab : a ≠ b) (Ca Cb : Finset (Fin 7))
       (h_eq : (a = p /\ b = q /\ Ca = Cp /\ Cb = Cq) \/ (a = q /\ b = p /\ Ca = Cq /\ Cb = Cp)),
       (Cb.card + 3 <= e.d2 b - 4) \/
       (Ca.card + 2 <= e.d2 a - 4 /\ Cb.card + 2 <= e.d2 b - 4) \/
       (Cw.card + 2 <= e.d2 w - 4 /\ Cb.card + 2 <= e.d2 b - 4) ->
       ∃ N_base : Fin 7 -> Finset (Finset (Fin 13)),
         (∀ c, N_base c ⊆ e.L.filter fun z => z.card = 2) /\
         (∀ c, ∀ e₁ ∈ N_base c, ∀ e₂ ∈ N_base c, e₁ ≠ e₂ -> Disjoint e₁ e₂) /\
         (∀ c, ∀ z ∈ N_base c, Disjoint z (e.S c)) /\
         (∀ c₁ c₂, c₁ ≠ c₂ -> Disjoint (N_base c₁) (N_base c₂)) /\
         (∀ c, c ∉ R -> N_base c = ∅) /\
         (∀ c ∈ R, ∀ x ∈ A c, ∃ z ∈ N_base c, x ∈ z) :=
     fun a b hab Ca Cb h_eq hsl => by
       have hCaR : Ca ⊆ R := by rcases h_eq with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ <;> exact fsub _ _
       have hCbR : Cb ⊆ R := by rcases h_eq with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> exact fsub _ _
       have ha_av2 : ∀ c ∈ Ca, 2 <= e.avail a c := by rcases h_eq with ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩; exact hp_av2; exact hq_av2
       have hb_av2 : ∀ c ∈ Cb, 2 <= e.avail b c := by rcases h_eq with ⟨_, rfl, _, rfl⟩ | ⟨_, rfl, _, rfl⟩; exact hq_av2; exact hp_av2
       have hsa1 : Ca.card + 1 <= e.d2 a - 4 := by rcases h_eq with ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩; exact hsp1; exact hsq1
       have hdisj_ab : Ca ∩ Cb = ∅ := by rcases h_eq with ⟨_, _, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩; exact hdisj; rw [inter_comm]; exact hdisj
       have h012_ab : ∀ c, c ∈ Cw -> c ∈ Ca -> c ∉ Cb := fun c _ ha hb => nme c (hdisj_ab ▸ minr ⟨ha, hb⟩)
       let Ub' : Fin 7 -> (Finset (Fin 13)) := fun c => U b c \ {a}
       have htri : ∃ (fw : ↑Cw -> Fin 13) (fa : ↑Ca -> Fin 13) (fb : ↑Cb -> Fin 13),
           Function.Injective fw /\ (∀ c, fw c ∈ U w c.1) /\
           Function.Injective fa /\ (∀ c, fa c ∈ U a c.1) /\
           Function.Injective fb /\ (∀ c, fb c ∈ Ub' c.1) /\
           (∀ (c : Fin 7) (h0 : c ∈ Cw) (h1 : c ∈ Ca), fw ⟨c, h0⟩ ≠ fa ⟨c, h1⟩) /\
           (∀ (c : Fin 7) (h0 : c ∈ Cw) (h2 : c ∈ Cb), fw ⟨c, h0⟩ ≠ fb ⟨c, h2⟩) := by
         rcases hsl with hsb3 | ⟨hsa2, hsb2⟩ | ⟨hsw2, hsb2⟩
         · obtain ⟨fw, fa, fb, h1, h2, h3, h4, h5, h6, d01, d02, _⟩ :=
             hall_three_general Cw Ca Cb h012_ab (U w) (U a) Ub'
               (fun c hc => by have := hU_card2 hw_av2 c hc; omega)
               (fun ca ha cb hb hne => by have := hU_pair w ca cb (mfp ha).1 (mfp hb).1 hne; omega)
               (fun c hc => by have := hU_card2 ha_av2 c hc; omega)
               (fun ca ha cb hb hne => by have := hU_pair a ca cb (hCaR ha) (hCaR hb) hne; omega)
               (fun c hc => hcard_sub1 hb_av2 a c hc)
               (fun ca ha cb hb hne => by have := hpair_sub1 b a ca cb (hCbR ha) (hCbR hb) hne; dsimp only [Ub']; omega)
               (fun c hc ⟨_, h1⟩ => by have := hU_card2 hw_av2 c (minp hc).1; omega)
               (fun c hc ⟨_, h1⟩ => by have := hU_card2 hw_av2 c (minp hc).1; omega)
               (fun c hc ⟨_, h1⟩ => by have := hU_card2 ha_av2 c (minp hc).1; omega)
               (fun _ _ _ => ⟨fun _ => Or.inr fun k hk => hU_card2 hw_av2 k (minp hk).1,
                 fun _ => Or.inr fun k hk => hU_card2 ha_av2 k (minp hk).2⟩)
           exact ⟨fw, fa, fb, h1, h2, h3, h4, h5, h6, d01, d02⟩
         · obtain ⟨fw, fb, fa, h1, h2, h3, h4, h5, h6, d01, d02, _⟩ :=
             hall_three_general Cw Cb Ca (fun c h0 h1 h2 => h012_ab c h0 h2 h1) (U w) Ub' (U a)
               (fun c hc => by have := hU_card2 hw_av2 c hc; omega)
               (fun ca ha cb hb hne => by have := hU_pair w ca cb (mfp ha).1 (mfp hb).1 hne; omega)
               (fun c hc => hcard_sub1 hb_av2 a c hc)
               (fun ca ha cb hb hne => by have := hpair_sub1 b a ca cb (hCbR ha) (hCbR hb) hne; dsimp only [Ub']; omega)
               (fun c hc => by have := hU_card2 ha_av2 c hc; omega)
               (fun ca ha cb hb hne => by have := hU_pair a ca cb (hCaR ha) (hCaR hb) hne; omega)
               (fun c hc ⟨_, h1⟩ => by have := hU_card2 hw_av2 c (minp hc).1; omega)
               (fun c hc ⟨_, h1⟩ => by have := hU_card2 hw_av2 c (minp hc).1; omega)
               (fun c hc ⟨hEq, h1⟩ => by have := hU_card2 ha_av2 c (minp hc).2; rw [hEq] at h1; omega)
               (fun c hc h1 => by have := hU_card2 ha_av2 c hc; omega)
           exact ⟨fw, fa, fb, h1, h2, h5, h6, h3, h4, d02, d01⟩
         · obtain ⟨fa, fb, fw, h1, h2, h3, h4, h5, h6, _, d02, d12⟩ :=
             hall_three_general Ca Cb Cw (fun c h0 h1 h2 => h012_ab c h2 h0 h1) (U a) Ub' (U w)
               (fun c hc => by have := hU_card2 ha_av2 c hc; omega)
               (fun ca ha cb hb hne => by have := hU_pair a ca cb (hCaR ha) (hCaR hb) hne; omega)
               (fun c hc => hcard_sub1 hb_av2 a c hc)
               (fun ca ha cb hb hne => by have := hpair_sub1 b a ca cb (hCbR ha) (hCbR hb) hne; dsimp only [Ub']; omega)
               (fun c hc => by have := hU_card2 hw_av2 c hc; omega)
               (fun ca ha cb hb hne => by have := hU_pair w ca cb (mfp ha).1 (mfp hb).1 hne; omega)
               (fun c hc ⟨_, h1⟩ => by have := hU_card2 ha_av2 c (minp hc).1; omega)
               (fun c hc ⟨_, h1⟩ => by have := hU_card2 ha_av2 c (minp hc).1; omega)
               (fun c hc ⟨hEq, h1⟩ => by have := hU_card2 hw_av2 c (minp hc).2; rw [hEq] at h1; omega)
               (fun c hc h1 => by have := hU_card2 hw_av2 c hc; omega)
           exact ⟨fw, fa, fb, h5, h6, h1, h2, h3, h4, fun c h0 h1 => (d02 c h1 h0).symm, fun c h0 h2 => (d12 c h2 h0).symm⟩
       obtain ⟨fw, fa, fb, h1, h2, h3, h4, h5, h6, d01, d02⟩ := htri
       have hfb_U : ∀ c : ↑Cb, fb c ∈ U b c.1 := fun c => (msdp (h6 c)).1
       have hfb_na : ∀ c : ↑Cb, fb c ≠ a := fun c h => (msdp (h6 c)).2 (h ▸ mss _)
       rcases h_eq with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
       · exact mk_from_3 Cp Cq Subset.rfl Subset.rfl fw fa fb h1 h2 h3 h4 h5 hfb_U d01 d02
           (fun c h1' h2' => absurd (minr ⟨h1', h2'⟩) (by rw [hdisj_ab]; exact nme _))
           (fun _ c2 ⟨_, h⟩ => hfb_na c2 h) (Or.inl ⟨rfl, rfl⟩)
       · exact mk_from_3 Cp Cq Subset.rfl Subset.rfl fw fb fa h1 h2 h5 hfb_U h3 h4 d02 d01
           (fun c h1' h2' => absurd (minr ⟨h2', h1'⟩) (by rw [hdisj_ab]; exact nme _))
           (fun c1 _ ⟨h, _⟩ => hfb_na c1 h) (Or.inl ⟨rfl, rfl⟩)
   rcases hcases with ⟨hsp2, hsq2⟩ | hsp3 | hsq3 | ⟨hsw2, hsp2 | hsq2⟩
   · exact horient p q hpq Cp Cq (Or.inl ⟨rfl, rfl, rfl, rfl⟩) (Or.inr (Or.inl ⟨hsp2, hsq2⟩))
   · exact horient q p hpq.symm Cq Cp (Or.inr ⟨rfl, rfl, rfl, rfl⟩) (Or.inl hsp3)
   · exact horient p q hpq Cp Cq (Or.inl ⟨rfl, rfl, rfl, rfl⟩) (Or.inl hsq3)
   · exact horient q p hpq.symm Cq Cp (Or.inr ⟨rfl, rfl, rfl, rfl⟩) (Or.inr (Or.inr ⟨hsw2, hsp2⟩))
   · exact horient p q hpq Cp Cq (Or.inl ⟨rfl, rfl, rfl, rfl⟩) (Or.inr (Or.inr ⟨hsw2, hsq2⟩))
lemma hall_two_eq4_slack01 (C : Finset (Fin 7)) (hC4 : C.card = 4)
   (Up Uq : Fin 7 -> (Finset (Fin 13)))
   (hp1 : ∀ c ∈ C, 1 <= (Up c).card)
   (hp2 : ∀ c1 ∈ C, ∀ c2 ∈ C, c1 ≠ c2 -> 4 <= (Up c1 ∪ Up c2).card)
   (hq1 : ∀ c ∈ C, 2 <= (Uq c).card)
   (hq2 : ∀ c1 ∈ C, ∀ c2 ∈ C, c1 ≠ c2 -> 5 <= (Uq c1 ∪ Uq c2).card) :
   ∃ (fp fq : ↑C -> Fin 13),
     Function.Injective fp /\ (∀ c, fp c ∈ Up c.1) /\
     Function.Injective fq /\ (∀ c, fq c ∈ Uq c.1) /\
     ∀ c : ↑C, fp c ≠ fq c := by
 obtain ⟨fp, hfp_inj, hfp_mem⟩ := hall_single C Up hp1 (fun c1 h1 c2 h2 hne => by rw [hC4]; exact hp2 c1 h1 c2 h2 hne)
 have htry : ∀ fp' : ↑C -> Fin 13, Function.Injective fp' -> (∀ c, fp' c ∈ Up c.1) ->
     (4 <= (univ.biUnion fun c : ↑C => (Uq c.1).erase (fp' c)).card) ->
     ∃ (fp0 fq0 : ↑C -> Fin 13),
       Function.Injective fp0 /\ (∀ c, fp0 c ∈ Up c.1) /\
       Function.Injective fq0 /\ (∀ c, fq0 c ∈ Uq c.1) /\
       ∀ c : ↑C, fp0 c ≠ fq0 c := fun fp' hi' hm' h4 => by
   let V : ↑C -> (Finset (Fin 13)) := fun c => (Uq c.1).erase (fp' c)
   obtain ⟨fq, hfq_inj, hfq_mem⟩ :=
     (Finset.all_card_le_biUnion_card_iff_exists_injective V).mp fun S => by
       by_cases h0 : S.card = 0; omega
       by_cases h1 : S.card = 1
       · obtain ⟨c, rfl⟩ := ce1p h1; rw [csing, singleton_biUnion]
         have h2 := hq1 c.1 c.2; dsimp only [V]
         by_cases hm : fp' c ∈ Uq c.1; rw [ceom hm]; omega; rw [eenm hm]; omega
       · by_cases hle3 : S.card <= 3
         · obtain ⟨a, ha⟩ := cp_p (by omega : 0 < S.card)
           obtain ⟨b, hb⟩ := cp_p (by rw [ceom ha]; omega : 0 < (S.erase a).card)
           have hne : a.1 ≠ b.1 := fun h => (memp hb).1 (Subtype.ext h.symm)
           have hu := hq2 a.1 a.2 b.1 b.2 hne
           have hsub : Uq a.1 ∪ Uq b.1 ⊆ (V a ∪ V b) ∪ ({fp' a, fp' b} : (Finset (Fin 13))) := fun x hx => by
             by_cases hxa : x = fp' a; exact mur_ _ (hxa ▸ mis _ _)
             by_cases hxb : x = fp' b; exact mur_ _ (hxb ▸ mim (mss _))
             rcases mump hx with h | h
             · exact mul_ _ (mul_ _ (memr ⟨hxa, h⟩))
             · exact mul_ _ (mur_ _ (memr ⟨hxb, h⟩))
           have hsub2 : V a ∪ V b ⊆ S.biUnion V :=
             usub (sbum V ha) (sbum V (mme hb))
           have := clc hsub; have := clc hsub2
           have := cul (V a ∪ V b) ({fp' a, fp' b} : (Finset (Fin 13)))
           have := cil (fp' a) ({fp' b} : (Finset (Fin 13))); rw [csing] at this; omega
         · have hSle : S.card <= 4 := (clc (suniv S)).trans (by rw [cuniv, Fintype.card_coe, hC4])
           have hSu : S = univ := eoscl (suniv S) (by rw [cuniv, Fintype.card_coe, hC4]; omega)
           rw [hSu, cuniv, Fintype.card_coe, hC4]; exact h4
   exact ⟨fp', fq, hi', hm', hfq_inj, fun c => mme (hfq_mem c), fun c hEq => (memp (hfq_mem c)).1 hEq.symm⟩
 let R0 : (Finset (Fin 13)) := univ.biUnion fun c : ↑C => (Uq c.1).erase (fp c)
 by_cases h4 : 4 <= R0.card
 · exact htry fp hfp_inj hfp_mem h4
 ·
   obtain ⟨c0, hc0⟩ := cp_p (by rw [cuniv, Fintype.card_coe, hC4]; omega : 0 < (univ : Finset ↑C).card)
   obtain ⟨c1, hc1⟩ := cp_p (by rw [ceom hc0, cuniv, Fintype.card_coe, hC4]; omega : 0 < ((univ : Finset ↑C).erase c0).card)
   obtain ⟨c2, hc2⟩ := cp_p (by rw [ceom hc1, ceom hc0, cuniv, Fintype.card_coe, hC4]; omega : 0 < (((univ : Finset ↑C).erase c0).erase c1).card)
   have h01 : c0 ≠ c1 := (memp hc1).1.symm
   have h02 : c0 ≠ c2 := (memp (mme hc2)).1.symm
   have h12 : c1 ≠ c2 := (memp hc2).1.symm
   have hpair_R0 : ∀ a b : ↑C, a ≠ b -> Uq a.1 ∪ Uq b.1 ⊆ R0 ∪ ({fp a, fp b} : (Finset (Fin 13))) := fun a b _ x hx => by
     by_cases hxa : x = fp a; exact mur_ _ (hxa ▸ mis _ _)
     by_cases hxb : x = fp b; exact mur_ _ (hxb ▸ mim (mss _))
     rcases mump hx with h | h
     · exact mul_ _ (mbur ⟨a, mem_univ a, memr ⟨hxa, h⟩⟩)
     · exact mul_ _ (mbur ⟨b, mem_univ b, memr ⟨hxb, h⟩⟩)
   have hR0_eq3 : R0.card = 3 := by
     have hu := hq2 c0.1 c0.2 c1.1 c1.2 (fun h => h01 (Subtype.ext h))
     have := clc (hpair_R0 c0 c1 h01)
     have := cul R0 ({fp c0, fp c1} : (Finset (Fin 13)))
     have := cil (fp c0) ({fp c1} : (Finset (Fin 13))); rw [csing] at this; omega
   have hfp_notR0 : ∀ a : ↑C, fp a ∉ R0 /\ fp a ∈ Uq a.1 := fun a => by
     obtain ⟨b, hb⟩ := cp_p (by rw [ceom (mem_univ a), cuniv, Fintype.card_coe, hC4]; omega : 0 < ((univ : Finset ↑C).erase a).card)
     have hab : a ≠ b := (memp hb).1.symm
     have hu := hq2 a.1 a.2 b.1 b.2 (fun h => hab (Subtype.ext h))
     constructor
     · intro hR
       have hsub : Uq a.1 ∪ Uq b.1 ⊆ insert (fp b) R0 := fun x hx => by
         have := hpair_R0 a b hab hx
         rcases mump this with h | h; exact mim h
         rcases mimp h with rfl | h'; exact mim hR; exact msmp h' ▸ mis _ _
       have := clc hsub; have := cil (fp b) R0; omega
     · by_contra hna
       have hsub : Uq a.1 ∪ Uq b.1 ⊆ insert (fp b) R0 := fun x hx => by
         by_cases hxb : x = fp b; exact hxb ▸ mis _ _
         rcases mump hx with h | h
         · exact mim (mbur ⟨a, mem_univ a, memr ⟨fun he => hna (he ▸ h), h⟩⟩)
         · exact mim (mbur ⟨b, mem_univ b, memr ⟨hxb, h⟩⟩)
       have := clc hsub; have := cil (fp b) R0; omega
   have hR0_sub_pair : ∀ a b : ↑C, a ≠ b -> R0 ⊆ Uq a.1 ∪ Uq b.1 := fun a b hab => by
     have hu := hq2 a.1 a.2 b.1 b.2 (fun h => hab (Subtype.ext h))
     have hcard_rhs : (R0 ∪ ({fp a, fp b} : (Finset (Fin 13)))).card = 5 := by
       rw [cuod (dlp fun x hx1 hx2 => by
         rcases mimp hx2 with rfl | h'; exact (hfp_notR0 a).1 hx1
         exact (hfp_notR0 b).1 (msmp h' ▸ hx1)), hR0_eq3, cpair (fun h => hab (hfp_inj h))]
     have hEq : Uq a.1 ∪ Uq b.1 = R0 ∪ ({fp a, fp b} : (Finset (Fin 13))) := eoscl (hpair_R0 a b hab) (by omega)
     rw [hEq]; exact subset_union_left
   let Im : (Finset (Fin 13)) := univ.image fp
   have hIm_card : Im.card = 4 := by rw [card_image_of_injective _ hfp_inj, cuniv, Fintype.card_coe, hC4]
   by_cases hfresh : ∃ c : ↑C, ∃ z ∈ Up c.1, z ∉ Im
   · obtain ⟨cs, z, hz_Up, hz_nIm⟩ := hfresh
     let fp' : ↑C -> Fin 13 := fun c => if c = cs then z else fp c
     have hi' : Function.Injective fp' := fun a b hEq => by
       dsimp only [fp'] at hEq
       by_cases ha : a = cs <;> by_cases hb : b = cs
       · exact ha.trans hb.symm
       · rw [if_pos ha, if_neg hb] at hEq; exact absurd (hEq ▸ mem_image_of_mem fp (mem_univ b)) hz_nIm
       · rw [if_neg ha, if_pos hb] at hEq; exact absurd (hEq.symm ▸ mem_image_of_mem fp (mem_univ a)) hz_nIm
       · rw [if_neg ha, if_neg hb] at hEq; exact hfp_inj hEq
     have hm' : ∀ c, fp' c ∈ Up c.1 := fun c => by dsimp only [fp']; split_ifs with h; exact h ▸ hz_Up; exact hfp_mem c
     refine htry fp' hi' hm' ?_
     obtain ⟨ca, hca⟩ := cp_p (by rw [ceom (mem_univ cs), cuniv, Fintype.card_coe, hC4]; omega : 0 < ((univ : Finset ↑C).erase cs).card)
     obtain ⟨cb, hcb⟩ := cp_p (by rw [ceom hca, ceom (mem_univ cs), cuniv, Fintype.card_coe, hC4]; omega : 0 < (((univ : Finset ↑C).erase cs).erase ca).card)
     have ha_ns : ca ≠ cs := (memp hca).1
     have hb_ns : cb ≠ cs := (memp (mme hcb)).1
     have hab : ca ≠ cb := (memp hcb).1.symm
     have hsub : insert (fp cs) R0 ⊆ univ.biUnion fun c : ↑C => (Uq c.1).erase (fp' c) := fun x hx => by
       rcases mimp hx with rfl | hxR
       · refine mbur ⟨cs, mem_univ cs, memr ⟨?_, (hfp_notR0 cs).2⟩⟩
         dsimp only [fp']; rw [if_pos rfl]; exact fun h => hz_nIm (h ▸ mem_image_of_mem fp (mem_univ cs))
       · rcases mump (hR0_sub_pair ca cb hab hxR) with h | h
         · refine mbur ⟨ca, mem_univ ca, memr ⟨?_, h⟩⟩
           dsimp only [fp']; rw [if_neg ha_ns]; exact fun he => (hfp_notR0 ca).1 (he ▸ hxR)
         · refine mbur ⟨cb, mem_univ cb, memr ⟨?_, h⟩⟩
           dsimp only [fp']; rw [if_neg hb_ns]; exact fun he => (hfp_notR0 cb).1 (he ▸ hxR)
     have := clc hsub; rw [cinm (hfp_notR0 cs).1, hR0_eq3] at this; exact this
   ·
     push Not at hfresh
     have hEq_Im : ∀ a b : ↑C, a ≠ b -> Up a.1 ∪ Up b.1 = Im := fun a b hab =>
       eoscl (usub (fun x hx => hfresh a x hx) (fun x hx => hfresh b x hx))
         (by rw [hIm_card]; exact hp2 a.1 a.2 b.1 b.2 (fun h => hab (Subtype.ext h)))
     have htry_perm : ∀ fp' : ↑C -> Fin 13, Function.Injective fp' -> (∀ c, fp' c ∈ Up c.1) ->
         (∀ c, fp' c ∈ Im) -> (∃ cs : ↑C, fp' cs ≠ fp cs) ->
         ∃ (fp0 fq0 : ↑C -> Fin 13),
           Function.Injective fp0 /\ (∀ c, fp0 c ∈ Up c.1) /\
           Function.Injective fq0 /\ (∀ c, fq0 c ∈ Uq c.1) /\
           ∀ c : ↑C, fp0 c ≠ fq0 c := fun fp' hi' hm' hIm' ⟨cs, hcs⟩ =>
       htry fp' hi' hm' (by
         have hsub : insert (fp cs) R0 ⊆ univ.biUnion fun c : ↑C => (Uq c.1).erase (fp' c) := fun x hx => by
           rcases mimp hx with rfl | hxR
           · exact mbur ⟨cs, mem_univ cs, memr ⟨hcs.symm, (hfp_notR0 cs).2⟩⟩
           · rcases mump (hR0_sub_pair c0 c1 h01 hxR) with h | h
             · refine mbur ⟨c0, mem_univ c0, memr ⟨fun he => ?_, h⟩⟩
               obtain ⟨d, _, hd⟩ := mem_image.mp (he ▸ hIm' c0); exact (hfp_notR0 d).1 (hd ▸ hxR)
             · refine mbur ⟨c1, mem_univ c1, memr ⟨fun he => ?_, h⟩⟩
               obtain ⟨d, _, hd⟩ := mem_image.mp (he ▸ hIm' c1); exact (hfp_notR0 d).1 (hd ▸ hxR)
         have := clc hsub; rw [cinm (hfp_notR0 cs).1, hR0_eq3] at this; exact this)
     have hswap2 : ∀ a b : ↑C, a ≠ b -> fp b ∈ Up a.1 -> fp a ∈ Up b.1 ->
         ∃ (fp0 fq0 : ↑C -> Fin 13),
           Function.Injective fp0 /\ (∀ c, fp0 c ∈ Up c.1) /\
           Function.Injective fq0 /\ (∀ c, fq0 c ∈ Uq c.1) /\
           ∀ c : ↑C, fp0 c ≠ fq0 c := fun a b hab hba hab' =>
       let σ : ↑C -> ↑C := fun c => if c = a then b else if c = b then a else c
       have hσ_inv : Function.Involutive σ := fun c => by
         dsimp only [σ]; by_cases h1 : c = a
         · rw [if_pos h1, if_neg hab.symm, if_pos rfl, h1]
         · by_cases h2 : c = b
           · rw [if_neg h1, if_pos h2, if_pos rfl, h2]
           · rw [if_neg h1, if_neg h2, if_neg h1, if_neg h2]
       htry_perm (fp ∘ σ) (hfp_inj.comp hσ_inv.injective)
         (fun c => by dsimp only [Function.comp, σ]; split_ifs with h1 h2; exact h1 ▸ hba; exact h2 ▸ hab'; exact hfp_mem c)
         (fun c => mem_image_of_mem fp (mem_univ (σ c)))
         ⟨a, by dsimp only [Function.comp, σ]; rw [if_pos rfl]; exact fun h => hab (hfp_inj h).symm⟩
     have hrot3 : ∀ a b d : ↑C, a ≠ b -> a ≠ d -> b ≠ d ->
         fp b ∈ Up a.1 -> fp d ∈ Up b.1 -> fp a ∈ Up d.1 ->
         ∃ (fp0 fq0 : ↑C -> Fin 13),
           Function.Injective fp0 /\ (∀ c, fp0 c ∈ Up c.1) /\
           Function.Injective fq0 /\ (∀ c, fq0 c ∈ Uq c.1) /\
           ∀ c : ↑C, fp0 c ≠ fq0 c := fun a b d hab had hbd h1 h2 h3 =>
       let σ : ↑C -> ↑C := fun c => if c = a then b else if c = b then d else if c = d then a else c
       let τ : ↑C -> ↑C := fun c => if c = b then a else if c = d then b else if c = a then d else c
       have hτσ : Function.LeftInverse τ σ := fun c => by
         dsimp only [σ, τ]; by_cases ha : c = a
         · rw [if_pos ha, if_pos rfl, ha]
         · by_cases hb : c = b
           · rw [if_neg ha, if_pos hb, if_neg hbd.symm, if_pos rfl, hb]
           · by_cases hd : c = d
             · rw [if_neg ha, if_neg hb, if_pos hd, if_neg hab, if_neg had, if_pos rfl, hd]
             · rw [if_neg ha, if_neg hb, if_neg hd, if_neg hb, if_neg hd, if_neg ha]
       htry_perm (fp ∘ σ) (hfp_inj.comp hτσ.injective)
         (fun c => by dsimp only [Function.comp, σ]; split_ifs with h1' h2' h3'; exact h1' ▸ h1; exact h2' ▸ h2; exact h3' ▸ h3; exact hfp_mem c)
         (fun c => mem_image_of_mem fp (mem_univ (σ c)))
         ⟨a, by dsimp only [Function.comp, σ]; rw [if_pos rfl]; exact fun h => hab (hfp_inj h).symm⟩
     have h0_in : fp c0 ∈ Up c1.1 \/ fp c0 ∈ Up c2.1 := mump (hEq_Im c1 c2 h12 ▸ mem_image_of_mem fp (mem_univ c0))
     have h1_in : fp c1 ∈ Up c0.1 \/ fp c1 ∈ Up c2.1 := mump (hEq_Im c0 c2 h02 ▸ mem_image_of_mem fp (mem_univ c1))
     have h2_in : fp c2 ∈ Up c0.1 \/ fp c2 ∈ Up c1.1 := mump (hEq_Im c0 c1 h01 ▸ mem_image_of_mem fp (mem_univ c2))
     rcases h0_in with h10 | h20 <;> rcases h1_in with h01' | h21 <;> rcases h2_in with h02' | h12'
     · exact hswap2 c0 c1 h01 h01' h10
     · exact hswap2 c0 c1 h01 h01' h10
     · exact hrot3 c0 c2 c1 h02 h01 h12.symm h02' h21 h10
     · exact hswap2 c1 c2 h12 h12' h21
     · exact hswap2 c0 c2 h02 h02' h20
     · exact hrot3 c0 c1 c2 h01 h02 h12 h01' h12' h20
     · exact hswap2 c0 c2 h02 h02' h20
     · exact hswap2 c1 c2 h12 h12' h21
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
set_option maxHeartbeats 1200000 in
lemma deg2_main_E2_shared_sing (e : P3Env)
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
   {u p q : Fin 13} (hup : u ≠ p) (huq : u ≠ q) (hpq : p ≠ q)
   (hPeq : e.P = {u, p, q})
   (hu_ge2 : 2 <= ((univ.erase cL).filter fun c => u ∈ A c).card)
   (hp_ge2 : 2 <= ((univ.erase cL).filter fun c => p ∈ A c).card)
   (hq_ge2 : 2 <= ((univ.erase cL).filter fun c => q ∈ A c).card)
   (hu_av2 : ∀ c ∈ (univ.erase cL).filter fun c => u ∈ A c, 2 <= e.avail u c)
   (hp_av2 : ∀ c ∈ (univ.erase cL).filter fun c => p ∈ A c, 2 <= e.avail p c)
   (hq_av2 : ∀ c ∈ (univ.erase cL).filter fun c => q ∈ A c, 2 <= e.avail q c)
   (hLup : ({u, p} : (Finset (Fin 13))) ∈ e.L) (hLuq : ({u, q} : (Finset (Fin 13))) ∈ e.L) (hnpq : ({p, q} : (Finset (Fin 13))) ∉ e.L)
   {c0 : Fin 7} (hc0p : c0 ∈ (univ.erase cL).filter fun c => p ∈ A c)
   (hc0q : c0 ∈ (univ.erase cL).filter fun c => q ∈ A c)
   {w0 : Fin 13}
   (hUp0 : ((e.L.filter fun z => z.card = 2 /\ p ∈ z).biUnion fun z => z.erase p) \ e.S c0 = {u, w0})
   (hUq0 : ((e.L.filter fun z => z.card = 2 /\ q ∈ z).biUnion fun z => z.erase q) \ e.S c0 = {u, w0})
   (hup_sh : (((univ.erase cL).filter fun c => u ∈ A c) ∩ ((univ.erase cL).filter fun c => p ∈ A c)).Nonempty)
   (hq2_or_uq : ((univ.erase cL).filter fun c => q ∈ A c).card + 2 <= e.d2 q - 4 \/
     (((univ.erase cL).filter fun c => u ∈ A c) ∩ ((univ.erase cL).filter fun c => q ∈ A c)).Nonempty) :
   ∃ N_base : Fin 7 -> Finset (Finset (Fin 13)),
     (∀ c, N_base c ⊆ e.L.filter fun z => z.card = 2) /\
     (∀ c, ∀ e₁ ∈ N_base c, ∀ e₂ ∈ N_base c, e₁ ≠ e₂ -> Disjoint e₁ e₂) /\
     (∀ c, ∀ z ∈ N_base c, Disjoint z (e.S c)) /\
     (∀ c₁ c₂, c₁ ≠ c₂ -> Disjoint (N_base c₁) (N_base c₂)) /\
     (∀ c, c ∉ (univ.erase cL) -> N_base c = ∅) /\
     (∀ c ∈ (univ.erase cL), ∀ x ∈ A c, ∃ z ∈ N_base c, x ∈ z) := by
 let R := (univ : Finset (Fin 7)).erase cL
 let Cu := R.filter fun c => u ∈ A c
 let Cp := R.filter fun c => p ∈ A c
 let Cq := R.filter fun c => q ∈ A c
 let N2 : Fin 13 -> (Finset (Fin 13)) := fun v => (e.L.filter fun z => z.card = 2 /\ v ∈ z).biUnion fun z => z.erase v
 let U : Fin 13 -> Fin 7 -> (Finset (Fin 13)) := fun v c => N2 v \ e.S c
 change 2 <= Cu.card at hu_ge2; change 2 <= Cp.card at hp_ge2; change 2 <= Cq.card at hq_ge2
 change c0 ∈ Cp at hc0p; change c0 ∈ Cq at hc0q
 change U p c0 = {u, w0} at hUp0; change U q c0 = {u, w0} at hUq0
 change (Cu ∩ Cp).Nonempty at hup_sh
 change Cq.card + 2 <= e.d2 q - 4 \/ (Cu ∩ Cq).Nonempty at hq2_or_uq
 have huP : u ∈ e.P := hPeq ▸ mis _ _
 have hpP : p ∈ e.P := hPeq ▸ mim (mis _ _)
 have hqP : q ∈ e.P := hPeq ▸ mim (mim (mss _))
 have hdu7 : 7 <= e.d2 u := (mfp huP).2; have hdp7 : 7 <= e.d2 p := (mfp hpP).2; have hdq7 : 7 <= e.d2 q := (mfp hqP).2
 have ⟨hfu_deg, hfu_sup⟩ := branchB_vertex_facts e hcLw T A hAsub hAdeg hAphi huP
 have ⟨hfp_deg, hfp_sup⟩ := branchB_vertex_facts e hcLw T A hAsub hAdeg hAphi hpP
 have ⟨hfq_deg, hfq_sup⟩ := branchB_vertex_facts e hcLw T A hAsub hAdeg hAphi hqP
 change Cu.card + (if u ∈ A cL then 1 else 0) = (if u ∈ T then e.d2 u - 6 else e.d2 u - 5) at hfu_deg
 change Cp.card + (if p ∈ A cL then 1 else 0) = (if p ∈ T then e.d2 p - 6 else e.d2 p - 5) at hfp_deg
 change Cq.card + (if q ∈ A cL then 1 else 0) = (if q ∈ T then e.d2 q - 6 else e.d2 q - 5) at hfq_deg
 have hsu1 : Cu.card + 1 <= e.d2 u - 4 := by split_ifs at hfu_deg <;> omega
 have hsp1 : Cp.card + 1 <= e.d2 p - 4 := by split_ifs at hfp_deg <;> omega
 have hsq1 : Cq.card + 1 <= e.d2 q - 4 := by split_ifs at hfq_deg <;> omega
 have hRm2 : ∀ c ∈ R, e.m c = 2 := fun c hc => (hrest c (memp hc).1).1
 have hAcap2 : ∀ c ∈ R, (A c).card <= 2 := fun c hc => by have := hAcap c; rw [(hrest c (memp hc).1).2.2.2] at this; exact this
 have h012 : ∀ c, c ∈ Cu -> c ∈ Cp -> c ∉ Cq := fun c h0 h1 h2 => by
   have hsub : ({u, p, q} : (Finset (Fin 13))) ⊆ A c := isub (mfp h0).2 (isub (mfp h1).2 (ssir (mfp h2).2))
   have hc3 : ({u, p, q} : (Finset (Fin 13))).card = 3 := by
     rw [cinm (by simp only [mem_insert, mem_singleton, hup, huq, or_self, not_false_eq_true]), cpair hpq]
   have := clc hsub; have := hAcap2 c (mfp h0).1; omega
 have hU_card2 : ∀ {v : Fin 13} {Cv : Finset (Fin 7)}, (∀ c ∈ Cv, 2 <= e.avail v c) -> ∀ c ∈ Cv, 2 <= (U v c).card :=
   fun {v Cv} hv2 c hc => by
     rw [card_N2_sdiff_eq_avail e.L e.hlin v (e.S c) (not_mem_S_of_avail_pos e.L (e.S c) v (show 1 <= e.avail v c by have := hv2 c hc; omega))]
     exact hv2 c hc
 have hU_pair : ∀ v ca cb, ca ∈ R -> cb ∈ R -> ca ≠ cb -> e.d2 v - 4 <= (U v ca ∪ U v cb).card := fun v ca cb h1 h2 hne => by
   have h := p3_union_pair e v ca cb hne; rw [hRm2 ca h1, hRm2 cb h2] at h; exact h
 have hnotU : ∀ {a b : Fin 13}, ({a, b} : (Finset (Fin 13))) ∉ e.L -> ∀ c, b ∉ U a c :=
   fun hnL c hb => hnL (edge_of_N2 e.L e.hlin (msdp hb).1).1
 have huS : ∀ c ∈ Cu, u ∉ e.S c := fun c hc => not_mem_S_of_avail_pos e.L (e.S c) u (show 1 <= e.avail u c by have := hu_av2 c hc; omega)
 have hpS : ∀ c ∈ Cp, p ∉ e.S c := fun c hc => not_mem_S_of_avail_pos e.L (e.S c) p (show 1 <= e.avail p c by have := hp_av2 c hc; omega)
 have hqS : ∀ c ∈ Cq, q ∉ e.S c := fun c hc => not_mem_S_of_avail_pos e.L (e.S c) q (show 1 <= e.avail q c by have := hq_av2 c hc; omega)
 have hc0_nu : c0 ∉ Cu := fun h => h012 c0 h hc0p hc0q
 have hw0_Up0 : w0 ∈ U p c0 := hUp0 ▸ mim (mss _)
 have hw0_Uq0 : w0 ∈ U q c0 := hUq0 ▸ mim (mss _)
 have hu_Up0 : u ∈ U p c0 := hUp0 ▸ mis _ _
 have hw0_nu : w0 ≠ u := fun h => by
   have h2 := hU_card2 hp_av2 c0 hc0p; rw [hUp0, h, insert_eq_of_mem (mss _), csing] at h2; omega
 have hw0_np : w0 ≠ p := (edge_of_N2 e.L e.hlin (msdp hw0_Up0).1).2.2
 have hw0_nq : w0 ≠ q := (edge_of_N2 e.L e.hlin (msdp hw0_Uq0).1).2.2
 have hLpw0 : ({p, w0} : (Finset (Fin 13))) ∈ e.L := (edge_of_N2 e.L e.hlin (msdp hw0_Up0).1).1
 have hLqw0 : ({q, w0} : (Finset (Fin 13))) ∈ e.L := (edge_of_N2 e.L e.hlin (msdp hw0_Uq0).1).1
 have hu_nSc0 : u ∉ e.S c0 := (msdp hu_Up0).2
 have hw0_nSc0 : w0 ∉ e.S c0 := (msdp hw0_Up0).2
 have hp_nsup : p ∈ e.S cL \/ p ∈ A cL := by
   by_contra h; push Not at h
   have h1 := hfp_sup h.1 h.2 c0 hc0p
   have h2 : (U p c0).card = e.avail p c0 := card_N2_sdiff_eq_avail e.L e.hlin p (e.S c0) (hpS c0 hc0p)
   rw [hUp0, cpair hw0_nu.symm] at h2; omega
 have hq_nsup : q ∈ e.S cL \/ q ∈ A cL := by
   by_contra h; push Not at h
   have h1 := hfq_sup h.1 h.2 c0 hc0q
   have h2 : (U q c0).card = e.avail q c0 := card_N2_sdiff_eq_avail e.L e.hlin q (e.S c0) (hqS c0 hc0q)
   rw [hUq0, cpair hw0_nu.symm] at h2; omega
 have hUp_big : ∀ c ∈ Cp.erase c0, e.d2 p - 6 <= (U p c \ {u, w0}).card := fun c hc => by
   have hne : c0 ≠ c := (memp hc).1.symm
   have hu := hU_pair p c0 c (mfp hc0p).1 (mfp (mme hc)).1 hne
   have hsub : U p c0 ∪ U p c ⊆ (U p c \ {u, w0}) ∪ ({u, w0} : (Finset (Fin 13))) := fun x hx => by
     by_cases hx2 : x ∈ ({u, w0} : (Finset (Fin 13))); exact mur_ _ hx2
     rcases mump hx with h | h; rw [hUp0] at h; exact absurd h hx2; exact mul_ _ (msdr ⟨h, hx2⟩)
   have := clc hsub; have := cul (U p c \ {u, w0}) ({u, w0} : (Finset (Fin 13))); rw [cpair hw0_nu.symm] at this; omega
 have hUq_big : ∀ c ∈ Cq.erase c0, e.d2 q - 6 <= (U q c \ {u, w0}).card := fun c hc => by
   have hne : c0 ≠ c := (memp hc).1.symm
   have hu := hU_pair q c0 c (mfp hc0q).1 (mfp (mme hc)).1 hne
   have hsub : U q c0 ∪ U q c ⊆ (U q c \ {u, w0}) ∪ ({u, w0} : (Finset (Fin 13))) := fun x hx => by
     by_cases hx2 : x ∈ ({u, w0} : (Finset (Fin 13))); exact mur_ _ hx2
     rcases mump hx with h | h; rw [hUq0] at h; exact absurd h hx2; exact mul_ _ (msdr ⟨h, hx2⟩)
   have := clc hsub; have := cul (U q c \ {u, w0}) ({u, w0} : (Finset (Fin 13))); rw [cpair hw0_nu.symm] at this; omega
 have hsolve_ab : ∀ (a b : Fin 13) (Ca Cb : Finset (Fin 7))
     (h_eq : (a = p /\ b = q /\ Ca = Cp /\ Cb = Cq) \/ (a = q /\ b = p /\ Ca = Cq /\ Cb = Cp))
     (c_ua : Fin 7) (hcua_u : c_ua ∈ Cu) (hcua_nb : c_ua ∉ Cb) (ha_nScua : a ∉ e.S c_ua)
     (fu : ↑(Cu.erase c_ua) -> Fin 13) (fa : ↑((Ca.erase c0).erase c_ua) -> Fin 13) (fb : ↑(Cb.erase c0) -> Fin 13),
     Function.Injective fu -> (∀ c, fu c ∈ U u c.1 \ {p, q}) ->
     Function.Injective fa -> (∀ c, fa c ∈ U a c.1 \ {u, w0}) ->
     Function.Injective fb -> (∀ c, fb c ∈ U b c.1 \ {u, w0}) ->
     (∀ (c : Fin 7) (h0 : c ∈ Cu.erase c_ua) (h1 : c ∈ (Ca.erase c0).erase c_ua), fu ⟨c, h0⟩ ≠ fa ⟨c, h1⟩) ->
     (∀ (c : Fin 7) (h0 : c ∈ Cu.erase c_ua) (h2 : c ∈ Cb.erase c0), fu ⟨c, h0⟩ ≠ fb ⟨c, h2⟩) ->
     (∀ (c : Fin 7) (h1 : c ∈ (Ca.erase c0).erase c_ua) (h2 : c ∈ Cb.erase c0), fa ⟨c, h1⟩ ≠ fb ⟨c, h2⟩) ->
     ∃ N_base : Fin 7 -> Finset (Finset (Fin 13)),
       (∀ c, N_base c ⊆ e.L.filter fun z => z.card = 2) /\
       (∀ c, ∀ e₁ ∈ N_base c, ∀ e₂ ∈ N_base c, e₁ ≠ e₂ -> Disjoint e₁ e₂) /\
       (∀ c, ∀ z ∈ N_base c, Disjoint z (e.S c)) /\
       (∀ c₁ c₂, c₁ ≠ c₂ -> Disjoint (N_base c₁) (N_base c₂)) /\
       (∀ c, c ∉ R -> N_base c = ∅) /\
       (∀ c ∈ R, ∀ x ∈ A c, ∃ z ∈ N_base c, x ∈ z) :=
   fun a b Ca Cb h_eq c_ua hcua_u hcua_nb ha_nScua fu fa fb hfu_i hfu_m hfa_i hfa_m hfb_i hfb_m hdu_a hdu_b hda_b => by
     have hua : u ≠ a := by rcases h_eq with ⟨rfl, _, _, _⟩ | ⟨rfl, _, _, _⟩; exact hup; exact huq
     have hub : u ≠ b := by rcases h_eq with ⟨_, rfl, _, _⟩ | ⟨_, rfl, _, _⟩; exact huq; exact hup
     have hab : a ≠ b := by rcases h_eq with ⟨rfl, rfl, _, _⟩ | ⟨rfl, rfl, _, _⟩; exact hpq; exact hpq.symm
     have hwa : w0 ≠ a := by rcases h_eq with ⟨rfl, _, _, _⟩ | ⟨rfl, _, _, _⟩; exact hw0_np; exact hw0_nq
     have hwb : w0 ≠ b := by rcases h_eq with ⟨_, rfl, _, _⟩ | ⟨_, rfl, _, _⟩; exact hw0_nq; exact hw0_np
     have hLua : ({u, a} : (Finset (Fin 13))) ∈ e.L := by rcases h_eq with ⟨rfl, _, _, _⟩ | ⟨rfl, _, _, _⟩; exact hLup; exact hLuq
     have hLbu : ({b, u} : (Finset (Fin 13))) ∈ e.L := by rcases h_eq with ⟨_, rfl, _, _⟩ | ⟨_, rfl, _, _⟩ <;> rw [pair_comm]; exact hLuq; exact hLup
     have hLaw0 : ({a, w0} : (Finset (Fin 13))) ∈ e.L := by rcases h_eq with ⟨rfl, _, _, _⟩ | ⟨rfl, _, _, _⟩; exact hLpw0; exact hLqw0
     have hnab : ({a, b} : (Finset (Fin 13))) ∉ e.L := by rcases h_eq with ⟨rfl, rfl, _, _⟩ | ⟨rfl, rfl, _, _⟩; exact hnpq; rw [pair_comm]; exact hnpq
     have hCaR : Ca ⊆ R := by rcases h_eq with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ <;> exact fsub _ _
     have hCbR : Cb ⊆ R := by rcases h_eq with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> exact fsub _ _
     have haS : ∀ c ∈ Ca, a ∉ e.S c := by rcases h_eq with ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩; exact hpS; exact hqS
     have hbS : ∀ c ∈ Cb, b ∉ e.S c := by rcases h_eq with ⟨_, rfl, _, rfl⟩ | ⟨_, rfl, _, rfl⟩; exact hqS; exact hpS
     have hc0a : c0 ∈ Ca := by rcases h_eq with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩; exact hc0p; exact hc0q
     have hc0b : c0 ∈ Cb := by rcases h_eq with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩; exact hc0q; exact hc0p
     have h012_ab : ∀ c, c ∈ Cu -> c ∈ Ca -> c ∉ Cb := fun c h0 h1 h2 => by
       rcases h_eq with ⟨_, _, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩; exact h012 c h0 h1 h2; exact h012 c h0 h2 h1
     have hfu_na : ∀ c : ↑(Cu.erase c_ua), fu c ≠ a := fun c h => (msdp (hfu_m c)).2 (by
       rcases h_eq with ⟨rfl, _, _, _⟩ | ⟨rfl, _, _, _⟩; exact h ▸ mis _ _; exact h ▸ mim (mss _))
     have hfu_nb : ∀ c : ↑(Cu.erase c_ua), fu c ≠ b := fun c h => (msdp (hfu_m c)).2 (by
       rcases h_eq with ⟨_, rfl, _, _⟩ | ⟨_, rfl, _, _⟩; exact h ▸ mim (mss _); exact h ▸ mis _ _)
     have hfa_nu : ∀ c : ↑((Ca.erase c0).erase c_ua), fa c ≠ u := fun c h => (msdp (hfa_m c)).2 (h ▸ mis _ _)
     have hfa_nw : ∀ c : ↑((Ca.erase c0).erase c_ua), fa c ≠ w0 := fun c h => (msdp (hfa_m c)).2 (h ▸ mim (mss _))
     have hfb_nu : ∀ c : ↑(Cb.erase c0), fb c ≠ u := fun c h => (msdp (hfb_m c)).2 (h ▸ mis _ _)
     have hfb_nw : ∀ c : ↑(Cb.erase c0), fb c ≠ w0 := fun c h => (msdp (hfb_m c)).2 (h ▸ mim (mss _))
     obtain ⟨Nb0, a1, a2, a3, a4, a5, hcu0, hca0, hcb0, hemp0, hmem0⟩ :=
       mk_nb_three e R hua hub hab (Cu.erase c_ua) ((Ca.erase c0).erase c_ua) (Cb.erase c0)
         ((esub _ _).trans (fsub _ _))
         (((esub _ _).trans (esub _ _)).trans hCaR)
         ((esub _ _).trans hCbR)
         (fun c h0 h1 h2 => h012_ab c (mme h0) (mme (mme h1)) (mme h2))
         (fun c hc => huS c (mme hc))
         (fun c hc => haS c (mme (mme hc)))
         (fun c hc => hbS c (mme hc))
         fu hfu_i (fun c => (msdp (hfu_m c)).1)
         fa hfa_i (fun c => (msdp (hfa_m c)).1)
         fb hfb_i (fun c => (msdp (hfb_m c)).1)
         (fun c h0 h1 => ⟨hdu_a c h0 h1, hfu_na ⟨c, h0⟩, hfa_nu ⟨c, h1⟩⟩)
         (fun c h0 h2 => ⟨hdu_b c h0 h2, hfu_nb ⟨c, h0⟩, hfb_nu ⟨c, h2⟩⟩)
         (fun c h1 h2 => ⟨hda_b c h1 h2, fun h => hnotU hnab c (h ▸ (msdp (hfa_m ⟨c, h1⟩)).1),
           fun h => hnotU (by rw [pair_comm]; exact hnab) c (h ▸ (msdp (hfb_m ⟨c, h2⟩)).1)⟩)
         (fun c0' _ ⟨h, _⟩ => hfu_na c0' h)
         (fun c0' _ ⟨h, _⟩ => hfu_nb c0' h)
         (fun c1' _ ⟨h, _⟩ => hnotU hnab c1'.1 (h ▸ (msdp (hfa_m c1')).1))
     have hc0_ncua : c0 ≠ c_ua := fun h => hcua_nb (h ▸ hc0b)
     have hNb0_c0 : Nb0 c0 = ∅ := hemp0 c0 (fun h => hc0_nu (mme h)) (fun h => (memp (mme h)).1 rfl) (nmer _ _)
     have hNb0_cua : Nb0 c_ua = ∅ := hemp0 c_ua (nmer _ _) (nmer _ _) (fun h => hcua_nb (mme h))
     have hnu_aw0 : ∀ c, ({a, w0} : (Finset (Fin 13))) ∉ Nb0 c := fun c hm => by
       rcases hmem0 c {a, w0} hm with ⟨hu', hEq⟩ | ⟨ha', hEq⟩ | ⟨hb', hEq⟩
       · have ha_in : a ∈ ({u, fu ⟨c, hu'⟩} : (Finset (Fin 13))) := hEq.symm ▸ mis _ _
         rcases mimp ha_in with h | h; exact hua h.symm; exact hfu_na ⟨c, hu'⟩ (msmp h).symm
       · have hw_in : w0 ∈ ({a, fa ⟨c, ha'⟩} : (Finset (Fin 13))) := hEq.symm ▸ mim (mss _)
         rcases mimp hw_in with h | h; exact hwa h; exact hfa_nw ⟨c, ha'⟩ (msmp h).symm
       · have ha_in : a ∈ ({b, fb ⟨c, hb'⟩} : (Finset (Fin 13))) := hEq.symm ▸ mis _ _
         rcases mimp ha_in with h | h; exact hab h
         exact hnotU (by rw [pair_comm]; exact hnab) c ((msmp h).symm ▸ (msdp (hfb_m ⟨c, hb'⟩)).1)
     have hdj_aw0 : Disjoint ({a, w0} : (Finset (Fin 13))) (e.S c0) := dlp fun x hx hxS => by
       rcases mimp hx with rfl | hx'; exact haS c0 hc0a hxS; rw [msmp hx'] at hxS; exact hw0_nSc0 hxS
     obtain ⟨Nb1, b1, b2, b3, b4, b5, hsub1, hm_aw0, hdef1⟩ :=
       add_edge_to_color e R Nb0 a1 a2 a3 a4 a5 (hCbR hc0b) hwa.symm hLaw0 hdj_aw0
         (fun z hz => by rw [hNb0_c0] at hz; exact absurd hz (nme _)) hnu_aw0
     have hnu_bu : ∀ c, ({b, u} : (Finset (Fin 13))) ∉ Nb1 c := fun c hm => by
       rw [hdef1 c] at hm
       have hm0 : ({b, u} : (Finset (Fin 13))) ∈ Nb0 c := by
         split_ifs at hm with hc
         · rcases mimp hm with hEq | h'
           · have hb_in : b ∈ ({a, w0} : (Finset (Fin 13))) := hEq ▸ mis _ _
             rcases mimp hb_in with h | h; exact (hab h.symm).elim; exact (hwb (msmp h).symm).elim
           · exact h'
         · exact hm
       rcases hmem0 c {b, u} hm0 with ⟨hu', hEq⟩ | ⟨ha', hEq⟩ | ⟨hb', hEq⟩
       · have hb_in : b ∈ ({u, fu ⟨c, hu'⟩} : (Finset (Fin 13))) := hEq.symm ▸ mis _ _
         rcases mimp hb_in with h | h; exact hub h.symm; exact hfu_nb ⟨c, hu'⟩ (msmp h).symm
       · have hu_in : u ∈ ({a, fa ⟨c, ha'⟩} : (Finset (Fin 13))) := hEq.symm ▸ mim (mss _)
         rcases mimp hu_in with h | h; exact hua h; exact hfa_nu ⟨c, ha'⟩ (msmp h).symm
       · have hu_in : u ∈ ({b, fb ⟨c, hb'⟩} : (Finset (Fin 13))) := hEq.symm ▸ mim (mss _)
         rcases mimp hu_in with h | h; exact hub h; exact hfb_nu ⟨c, hb'⟩ (msmp h).symm
     have hdj_bu : Disjoint ({b, u} : (Finset (Fin 13))) (e.S c0) := dlp fun x hx hxS => by
       rcases mimp hx with rfl | hx'; exact hbS c0 hc0b hxS; rw [msmp hx'] at hxS; exact hu_nSc0 hxS
     obtain ⟨Nb2, c1', c2', c3', c4', c5', hsub2, hm_bu, hdef2⟩ :=
       add_edge_to_color e R Nb1 b1 b2 b3 b4 b5 (hCbR hc0b) hub.symm hLbu hdj_bu
         (fun z hz => by
           rw [hdef1 c0, if_pos rfl, hNb0_c0] at hz
           rw [msmp hz]; refine dlp fun x hx1 hx2 => ?_
           rcases mimp hx1 with h1 | h1'
           · rcases mimp hx2 with h2 | h2'; exact hab (h2.symm.trans h1); exact hwb ((msmp h2').symm.trans h1)
           · rcases mimp hx2 with h2 | h2'; exact hua ((msmp h1').symm.trans h2); exact hw0_nu ((msmp h2').symm.trans (msmp h1')))
         hnu_bu
     have hnu_ua : ∀ c, ({u, a} : (Finset (Fin 13))) ∉ Nb2 c := fun c hm => by
       rw [hdef2 c, hdef1 c] at hm
       have hm0 : ({u, a} : (Finset (Fin 13))) ∈ Nb0 c := by
         split_ifs at hm with hc
         · rcases mimp hm with hEq | hm1
           · have ha_in : a ∈ ({b, u} : (Finset (Fin 13))) := hEq ▸ mim (mss _)
             rcases mimp ha_in with h | h; exact (hab h).elim; exact (hua (msmp h).symm).elim
           · rcases mimp hm1 with hEq | h'
             · have hu_in : u ∈ ({a, w0} : (Finset (Fin 13))) := hEq ▸ mis _ _
               rcases mimp hu_in with h | h; exact (hua h).elim; exact (hw0_nu (msmp h).symm).elim
             · exact h'
         · exact hm
       rcases hmem0 c {u, a} hm0 with ⟨hu', hEq⟩ | ⟨ha', hEq⟩ | ⟨hb', hEq⟩
       · have ha_in : a ∈ ({u, fu ⟨c, hu'⟩} : (Finset (Fin 13))) := hEq.symm ▸ mim (mss _)
         rcases mimp ha_in with h | h; exact hua h.symm; exact hfu_na ⟨c, hu'⟩ (msmp h).symm
       · have hu_in : u ∈ ({a, fa ⟨c, ha'⟩} : (Finset (Fin 13))) := hEq.symm ▸ mis _ _
         rcases mimp hu_in with h | h; exact hua h; exact hfa_nu ⟨c, ha'⟩ (msmp h).symm
       · have hu_in : u ∈ ({b, fb ⟨c, hb'⟩} : (Finset (Fin 13))) := hEq.symm ▸ mis _ _
         rcases mimp hu_in with h | h; exact hub h; exact hfb_nu ⟨c, hb'⟩ (msmp h).symm
     have hdj_ua : Disjoint ({u, a} : (Finset (Fin 13))) (e.S c_ua) := dlp fun x hx hxS => by
       rcases mimp hx with rfl | hx'; exact huS c_ua hcua_u hxS; rw [msmp hx'] at hxS; exact ha_nScua hxS
     obtain ⟨Nb3, d1, d2, d3, d4, d5, hsub3, hm_ua, _⟩ :=
       add_edge_to_color e R Nb2 c1' c2' c3' c4' c5' (mfp hcua_u).1 hua hLua hdj_ua
         (fun z hz => by rw [hdef2 c_ua, if_neg hc0_ncua.symm, hdef1 c_ua, if_neg hc0_ncua.symm, hNb0_cua] at hz; exact absurd hz (nme _))
         hnu_ua
     refine ⟨Nb3, d1, d2, d3, d4, d5, fun c hcR x hxA => ?_⟩
     have hxP : x ∈ ({u, a, b} : (Finset (Fin 13))) := by
       have h1 : x ∈ ({u, p, q} : (Finset (Fin 13))) := hPeq ▸ hAsub c hxA
       rcases h_eq with ⟨hap, hbq, _, _⟩ | ⟨haq, hbp, _, _⟩
       · rw [hap, hbq]; exact h1
       · rw [haq, hbp]
         rcases mimp h1 with h | h; exact h ▸ mis _ _
         rcases mimp h with h' | h'; exact mim (mim (mem_singleton.mpr h'))
         exact mim (msmp h' ▸ mis _ _)
     rcases mimp hxP with hxu | hx'
     · rw [hxu] at hxA ⊢
       by_cases hcc : c = c_ua; exact ⟨({u, a} : (Finset (Fin 13))), hcc ▸ hm_ua, mis _ _⟩
       obtain ⟨z, hz, hxz⟩ := hcu0 c (memr ⟨hcc, mfr ⟨hcR, hxA⟩⟩)
       exact ⟨z, hsub3 c (hsub2 c (hsub1 c hz)), hxz⟩
     · rcases mimp hx' with hxa | hx''
       · rw [hxa] at hxA ⊢
         by_cases h0 : c = c0; exact ⟨({a, w0} : (Finset (Fin 13))), h0 ▸ hsub3 c0 (hsub2 c0 hm_aw0), mis _ _⟩
         by_cases h1 : c = c_ua; exact ⟨({u, a} : (Finset (Fin 13))), h1 ▸ hm_ua, mim (mss _)⟩
         have hca : c ∈ Ca := by rcases h_eq with ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩ <;> exact mfr ⟨hcR, hxA⟩
         obtain ⟨z, hz, hxz⟩ := hca0 c (memr ⟨h1, memr ⟨h0, hca⟩⟩)
         exact ⟨z, hsub3 c (hsub2 c (hsub1 c hz)), hxz⟩
       · rw [msmp hx''] at hxA ⊢
         by_cases h0 : c = c0; exact ⟨({b, u} : (Finset (Fin 13))), h0 ▸ hsub3 c0 hm_bu, mis _ _⟩
         have hcb : c ∈ Cb := by rcases h_eq with ⟨_, rfl, _, rfl⟩ | ⟨_, rfl, _, rfl⟩ <;> exact mfr ⟨hcR, hxA⟩
         obtain ⟨z, hz, hxz⟩ := hcb0 c (memr ⟨h0, hcb⟩)
         exact ⟨z, hsub3 c (hsub2 c (hsub1 c hz)), hxz⟩
 by_cases hbad : ∃ c_bad ∈ Cu, U u c_bad = {p, q}
 · obtain ⟨c_bad, hcb_u, hcb_eq⟩ := hbad
   have hp_nScb : p ∉ e.S c_bad := (msdp (hcb_eq ▸ mis p {q})).2
   have hq_nScb : q ∉ e.S c_bad := (msdp (hcb_eq ▸ mim (mss q))).2
   have hUu_big : ∀ c ∈ Cu.erase c_bad, e.d2 u - 6 <= (U u c \ {p, q}).card := fun c hc => by
     have hne : c_bad ≠ c := (memp hc).1.symm
     have hu := hU_pair u c_bad c (mfp hcb_u).1 (mfp (mme hc)).1 hne
     have hsub : U u c_bad ∪ U u c ⊆ (U u c \ {p, q}) ∪ ({p, q} : (Finset (Fin 13))) := fun x hx => by
       by_cases hx2 : x ∈ ({p, q} : (Finset (Fin 13))); exact mur_ _ hx2
       rcases mump hx with h | h; rw [hcb_eq] at h; exact absurd h hx2; exact mul_ _ (msdr ⟨h, hx2⟩)
     have := clc hsub; have := cul (U u c \ {p, q}) ({p, q} : (Finset (Fin 13))); rw [cpair hpq] at this; omega
   have hu_nsup : u ∈ e.S cL \/ u ∈ A cL := by
     by_contra h; push Not at h
     have h1 := hfu_sup h.1 h.2 c_bad hcb_u
     have h2 : (U u c_bad).card = e.avail u c_bad := card_N2_sdiff_eq_avail e.L e.hlin u (e.S c_bad) (huS c_bad hcb_u)
     rw [hcb_eq, cpair hpq] at h2; omega
   have hge2_pq_or_u : (Cp.card + 2 <= e.d2 p - 4 /\ Cq.card + 2 <= e.d2 q - 4) \/ Cu.card + 2 <= e.d2 u - 4 := by
     rcases hu_nsup with huS_L | huA_L
     · have hpA : p ∈ A cL := hp_nsup.resolve_left fun h => branchB_no_edge_in_ScL e hcLw hup huS_L h hLup
       have hqA : q ∈ A cL := hq_nsup.resolve_left fun h => branchB_no_edge_in_ScL e hcLw huq huS_L h hLuq
       left; constructor <;> (split_ifs at hfp_deg hfq_deg <;> omega)
     · right; split_ifs at hfu_deg <;> omega
   have hdo_cb : ∀ (a b : Fin 13) (Ca Cb : Finset (Fin 7))
       (h_eq : (a = p /\ b = q /\ Ca = Cp /\ Cb = Cq) \/ (a = q /\ b = p /\ Ca = Cq /\ Cb = Cp)),
       c_bad ∉ Cb ->
       (Ca.card + 2 <= e.d2 a - 4 \/ c_bad ∈ Ca) ->
       (Cu.card + 2 <= e.d2 u - 4 \/ Cb.card + 2 <= e.d2 b - 4) ->
       ∃ N_base : Fin 7 -> Finset (Finset (Fin 13)),
         (∀ c, N_base c ⊆ e.L.filter fun z => z.card = 2) /\
         (∀ c, ∀ e₁ ∈ N_base c, ∀ e₂ ∈ N_base c, e₁ ≠ e₂ -> Disjoint e₁ e₂) /\
         (∀ c, ∀ z ∈ N_base c, Disjoint z (e.S c)) /\
         (∀ c₁ c₂, c₁ ≠ c₂ -> Disjoint (N_base c₁) (N_base c₂)) /\
         (∀ c, c ∉ R -> N_base c = ∅) /\
         (∀ c ∈ R, ∀ x ∈ A c, ∃ z ∈ N_base c, x ∈ z) :=
     fun a b Ca Cb h_eq hcb_nb ha_ok hub_ok => by
       have ha_nScb : a ∉ e.S c_bad := by rcases h_eq with ⟨rfl, _, _, _⟩ | ⟨rfl, _, _, _⟩; exact hp_nScb; exact hq_nScb
       have hc0a : c0 ∈ Ca := by rcases h_eq with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩; exact hc0p; exact hc0q
       have hc0b : c0 ∈ Cb := by rcases h_eq with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩; exact hc0q; exact hc0p
       have hda7 : 7 <= e.d2 a := by rcases h_eq with ⟨rfl, _, _, _⟩ | ⟨rfl, _, _, _⟩; exact hdp7; exact hdq7
       have hdb7 : 7 <= e.d2 b := by rcases h_eq with ⟨_, rfl, _, _⟩ | ⟨_, rfl, _, _⟩; exact hdq7; exact hdp7
       have hCa2 : 2 <= Ca.card := by rcases h_eq with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩; exact hp_ge2; exact hq_ge2
       have hCb2 : 2 <= Cb.card := by rcases h_eq with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩; exact hq_ge2; exact hp_ge2
       have h012_ab : ∀ c, c ∈ Cu -> c ∈ Ca -> c ∉ Cb := fun c h0 h1 h2 => by
         rcases h_eq with ⟨_, _, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩; exact h012 c h0 h1 h2; exact h012 c h0 h2 h1
       have hUa_big : ∀ c ∈ (Ca.erase c0).erase c_bad, ((Ca.erase c0).erase c_bad).card + 1 <= (U a c \ {u, w0}).card := fun c hc => by
         have hb : e.d2 a - 6 <= (U a c \ {u, w0}).card := by
           rcases h_eq with ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩
           exact hUp_big c (mme hc); exact hUq_big c (mme hc)
         have hsa1 : Ca.card + 1 <= e.d2 a - 4 := by rcases h_eq with ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩; exact hsp1; exact hsq1
         rcases ha_ok with ha2 | hcb_a
         · have hle : ((Ca.erase c0).erase c_bad).card <= Ca.card - 1 := by
             exact (clc (esub _ _)).trans (by rw [ceom hc0a])
           omega
         · have hcb_ne0 : c_bad ≠ c0 := fun h => hcb_nb (h ▸ hc0b)
           rw [ceom (memr ⟨hcb_ne0, hcb_a⟩), ceom hc0a]; omega
       have hUb_ge : ∀ c ∈ Cb.erase c0, (Cb.erase c0).card + (if Cb.card + 2 <= e.d2 b - 4 then 1 else 0) <= (U b c \ {u, w0}).card := fun c hc => by
         have hb : e.d2 b - 6 <= (U b c \ {u, w0}).card := by
           rcases h_eq with ⟨_, rfl, _, rfl⟩ | ⟨_, rfl, _, rfl⟩; exact hUq_big c hc; exact hUp_big c hc
         have hsb1 : Cb.card + 1 <= e.d2 b - 4 := by rcases h_eq with ⟨_, rfl, _, rfl⟩ | ⟨_, rfl, _, rfl⟩; exact hsq1; exact hsp1
         rw [ceom hc0b]; split_ifs <;> omega
       have hUu_ge : ∀ c ∈ Cu.erase c_bad, (Cu.erase c_bad).card + (if Cu.card + 2 <= e.d2 u - 4 then 1 else 0) <= (U u c \ {p, q}).card := fun c hc => by
         have hb := hUu_big c hc; rw [ceom hcb_u]; split_ifs <;> omega
       rcases hub_ok with hsu2 | hsb2
       · obtain ⟨fb, fu, fa, i1, m1, i2, m2, i3, m3, d12, d13, d23⟩ :=
           hall_three_seq3 (Cb.erase c0) (Cu.erase c_bad) ((Ca.erase c0).erase c_bad)
             (fun c hb hu ha => h012_ab c (mme hu) (mme (mme ha)) (mme hb))
             (fun c => U b c \ {u, w0}) (fun c => U u c \ {p, q}) (fun c => U a c \ {u, w0})
             (fun c hc => by have := hUb_ge c hc; have := cp_r ⟨c, hc⟩; omega)
             (fun ca ha _ _ _ => (by have := hUb_ge ca ha; omega : (Cb.erase c0).card <= (U b ca \ {u, w0}).card).trans (clc subset_union_left))
             (fun c hc => by have := hUu_ge c hc; rw [if_pos hsu2] at this; exact this)
             hUa_big
         exact hsolve_ab a b Ca Cb h_eq c_bad hcb_u hcb_nb ha_nScb fu fa fb i2 m2 i3 m3 i1 m1 d23 (fun c h0 h2 => (d12 c h2 h0).symm) (fun c h1 h2 => (d13 c h2 h1).symm)
       · obtain ⟨fu, fb, fa, i1, m1, i2, m2, i3, m3, d12, d13, d23⟩ :=
           hall_three_seq3 (Cu.erase c_bad) (Cb.erase c0) ((Ca.erase c0).erase c_bad)
             (fun c hu hb ha => h012_ab c (mme hu) (mme (mme ha)) (mme hb))
             (fun c => U u c \ {p, q}) (fun c => U b c \ {u, w0}) (fun c => U a c \ {u, w0})
             (fun c hc => by have := hUu_ge c hc; have := cp_r ⟨c, hc⟩; omega)
             (fun ca ha _ _ _ => (by have := hUu_ge ca ha; omega : (Cu.erase c_bad).card <= (U u ca \ {p, q}).card).trans (clc subset_union_left))
             (fun c hc => by have := hUb_ge c hc; rw [if_pos hsb2] at this; exact this)
             hUa_big
         exact hsolve_ab a b Ca Cb h_eq c_bad hcb_u hcb_nb ha_nScb fu fa fb i1 m1 i3 m3 i2 m2 d13 d12 (fun c h1 h2 => (d23 c h2 h1).symm)
   by_cases hcb_p : c_bad ∈ Cp
   · exact hdo_cb p q Cp Cq (Or.inl ⟨rfl, rfl, rfl, rfl⟩) (h012 c_bad hcb_u hcb_p) (Or.inr hcb_p)
       (by rcases hge2_pq_or_u with ⟨_, hq2⟩ | hu2; exact Or.inr hq2; exact Or.inl hu2)
   · by_cases hcb_q : c_bad ∈ Cq
     · exact hdo_cb q p Cq Cp (Or.inr ⟨rfl, rfl, rfl, rfl⟩) hcb_p (Or.inr hcb_q)
         (by rcases hge2_pq_or_u with ⟨hp2, _⟩ | hu2; exact Or.inr hp2; exact Or.inl hu2)
     ·
       rcases hge2_pq_or_u with ⟨hp2, hq2⟩ | hu2
       · exact hdo_cb p q Cp Cq (Or.inl ⟨rfl, rfl, rfl, rfl⟩) hcb_q (Or.inl hp2) (Or.inr hq2)
       · by_cases hp2 : Cp.card + 2 <= e.d2 p - 4
         · exact hdo_cb p q Cp Cq (Or.inl ⟨rfl, rfl, rfl, rfl⟩) hcb_q (Or.inl hp2) (Or.inl hu2)
         · by_cases hq2 : Cq.card + 2 <= e.d2 q - 4
           · exact hdo_cb q p Cq Cp (Or.inr ⟨rfl, rfl, rfl, rfl⟩) hcb_p (Or.inl hq2) (Or.inl hu2)
           ·
             have hq_sh : (Cu ∩ Cq).Nonempty := hq2_or_uq.resolve_left hq2
             obtain ⟨c1, hc1⟩ := hup_sh; obtain ⟨c2, hc2⟩ := hq_sh
             have h1u := (minp hc1).1; have h1p := (minp hc1).2
             have h2u := (minp hc2).1; have h2q := (minp hc2).2
             have hne12 : c1 ≠ c2 := fun h => h012 c1 h1u h1p (h ▸ h2q)
             have hneb1 : c_bad ≠ c1 := fun h => hcb_p (h ▸ h1p)
             have hneb2 : c_bad ≠ c2 := fun h => hcb_q (h ▸ h2q)
             have hCu_ge3 : 3 <= Cu.card := by
               have hsub : ({c_bad, c1, c2} : Finset (Fin 7)) ⊆ Cu := isub hcb_u (isub h1u (ssir h2u))
               have h3 : ({c_bad, c1, c2} : Finset (Fin 7)).card = 3 := by
                 rw [cinm (by simp only [mem_insert, mem_singleton, hneb1, hneb2, or_self, not_false_eq_true]), cpair hne12]
               have := clc hsub; omega
             have hp_nT : p ∉ T := fun h => hp2 (by split_ifs at hfp_deg <;> omega)
             have hq_nT : q ∉ T := fun h => hq2 (by split_ifs at hfq_deg <;> omega)
             have hp_nA : p ∉ A cL := fun h => hp2 (by split_ifs at hfp_deg <;> omega)
             have hq_nA : q ∉ A cL := fun h => hq2 (by split_ifs at hfq_deg <;> omega)
             have hu_nSL : u ∉ e.S cL := fun h => branchB_no_edge_in_ScL e hcLw hup h (hp_nsup.resolve_right hp_nA) hLup
             have hu_A : u ∈ A cL := hu_nsup.resolve_left hu_nSL
             rcases hT_spec with ⟨hTeq, _, hall9⟩ | ⟨y2, hy2P, hsy2, hTeq, _, _⟩
             · have hP3 : e.P.card = 3 := by
                 rw [hPeq, cinm (by simp only [mem_insert, mem_singleton, hup, huq, or_self, not_false_eq_true]), cpair hpq]
               have hdu9 : e.d2 u = 9 := hall9 hP3 u huP
               have huT : u ∈ T := by
                 have hsP : e.s ∈ ({u, p, q} : (Finset (Fin 13))) := hPeq ▸ hTP hsT
                 rcases mimp hsP with h | h; exact h ▸ hsT
                 rcases mimp h with h' | h'; exact absurd (h' ▸ hsT) hp_nT; exact absurd (msmp h' ▸ hsT) hq_nT
               rw [if_pos hu_A, if_pos huT, hdu9] at hfu_deg; omega
             · have hsP : e.s ∈ ({u, p, q} : (Finset (Fin 13))) := hPeq ▸ hTP hsT
               have hyP : y2 ∈ ({u, p, q} : (Finset (Fin 13))) := hPeq ▸ hy2P
               have hsu : e.s = u := by
                 rcases mimp hsP with h | h; exact h
                 rcases mimp h with h' | h'; exact absurd (h' ▸ hsT) hp_nT; exact absurd (msmp h' ▸ hsT) hq_nT
               have hyu : y2 = u := by
                 have hyT : y2 ∈ T := hTeq ▸ mim (mss _)
                 rcases mimp hyP with h | h; exact h
                 rcases mimp h with h' | h'; exact absurd (h' ▸ hyT) hp_nT; exact absurd (msmp h' ▸ hyT) hq_nT
               exact absurd (hsu.trans hyu.symm) hsy2
 ·
   push Not at hbad
   have hUu_1 : ∀ c ∈ Cu, 1 <= (U u c \ {p, q}).card := fun c hc => by
     have h2 := hU_card2 hu_av2 c hc
     by_contra hlt
     have hemp : U u c \ {p, q} = ∅ := card_eq_zero.mp (by omega)
     have hsub : U u c ⊆ {p, q} := sdiff_eq_empty_iff_subset.mp hemp
     exact hbad c hc (eoscl hsub (by rw [cpair hpq]; exact h2))
   have hUu_2 : ∀ ca ∈ Cu, ∀ cb ∈ Cu, ca ≠ cb -> e.d2 u - 6 <= ((U u ca \ {p, q}) ∪ (U u cb \ {p, q})).card := fun ca ha cb hb hne => by
     have hu := hU_pair u ca cb (mfp ha).1 (mfp hb).1 hne
     have hsub : U u ca ∪ U u cb ⊆ ((U u ca \ {p, q}) ∪ (U u cb \ {p, q})) ∪ ({p, q} : (Finset (Fin 13))) := fun x hx => by
       by_cases hx2 : x ∈ ({p, q} : (Finset (Fin 13))); exact mur_ _ hx2
       rcases mump hx with h | h
       · exact mul_ _ (mul_ _ (msdr ⟨h, hx2⟩))
       · exact mul_ _ (mur_ _ (msdr ⟨h, hx2⟩))
     have := clc hsub; have := cul ((U u ca \ {p, q}) ∪ (U u cb \ {p, q})) ({p, q} : (Finset (Fin 13))); rw [cpair hpq] at this; omega
   have hdo_b2 : ∀ (a b : Fin 13) (Ca Cb : Finset (Fin 7))
       (h_eq : (a = p /\ b = q /\ Ca = Cp /\ Cb = Cq) \/ (a = q /\ b = p /\ Ca = Cq /\ Cb = Cp)),
       (Cu ∩ Ca).Nonempty -> Cb.card + 2 <= e.d2 b - 4 ->
       ∃ N_base : Fin 7 -> Finset (Finset (Fin 13)),
         (∀ c, N_base c ⊆ e.L.filter fun z => z.card = 2) /\
         (∀ c, ∀ e₁ ∈ N_base c, ∀ e₂ ∈ N_base c, e₁ ≠ e₂ -> Disjoint e₁ e₂) /\
         (∀ c, ∀ z ∈ N_base c, Disjoint z (e.S c)) /\
         (∀ c₁ c₂, c₁ ≠ c₂ -> Disjoint (N_base c₁) (N_base c₂)) /\
         (∀ c, c ∉ R -> N_base c = ∅) /\
         (∀ c ∈ R, ∀ x ∈ A c, ∃ z ∈ N_base c, x ∈ z) :=
     fun a b Ca Cb h_eq ⟨c_ua, hcua⟩ hsb2 => by
       have hcua_u := (minp hcua).1; have hcua_a := (minp hcua).2
       have h012_ab : ∀ c, c ∈ Cu -> c ∈ Ca -> c ∉ Cb := fun c h0 h1 h2 => by
         rcases h_eq with ⟨_, _, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩; exact h012 c h0 h1 h2; exact h012 c h0 h2 h1
       have hcua_nb : c_ua ∉ Cb := h012_ab c_ua hcua_u hcua_a
       have ha_nScua : a ∉ e.S c_ua := by rcases h_eq with ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩; exact hpS c_ua hcua_a; exact hqS c_ua hcua_a
       have hc0a : c0 ∈ Ca := by rcases h_eq with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩; exact hc0p; exact hc0q
       have hc0b : c0 ∈ Cb := by rcases h_eq with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩; exact hc0q; exact hc0p
       have hda7 : 7 <= e.d2 a := by rcases h_eq with ⟨rfl, _, _, _⟩ | ⟨rfl, _, _, _⟩; exact hdp7; exact hdq7
       have hdb7 : 7 <= e.d2 b := by rcases h_eq with ⟨_, rfl, _, _⟩ | ⟨_, rfl, _, _⟩; exact hdq7; exact hdp7
       have hCa2 : 2 <= Ca.card := by rcases h_eq with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩; exact hp_ge2; exact hq_ge2
       have hCb2 : 2 <= Cb.card := by rcases h_eq with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩; exact hq_ge2; exact hp_ge2
       have hcua_ne0 : c_ua ≠ c0 := fun h => hcua_nb (h ▸ hc0b)
       obtain ⟨fu, fb, fa, i1, m1, i2, m2, i3, m3, d12, d13, d23⟩ :=
         hall_three_seq3 (Cu.erase c_ua) (Cb.erase c0) ((Ca.erase c0).erase c_ua)
           (fun c hu hb ha => h012_ab c (mme hu) (mme (mme ha)) (mme hb))
           (fun c => U u c \ {p, q}) (fun c => U b c \ {u, w0}) (fun c => U a c \ {u, w0})
           (fun c hc => hUu_1 c (mme hc))
           (fun ca ha cb hb hne => by have := hUu_2 ca (mme ha) cb (mme hb) hne; rw [ceom hcua_u]; omega)
           (fun c hc => by
             have hb : e.d2 b - 6 <= (U b c \ {u, w0}).card := by
               rcases h_eq with ⟨_, rfl, _, rfl⟩ | ⟨_, rfl, _, rfl⟩; exact hUq_big c hc; exact hUp_big c hc
             have hdb7 : 7 <= e.d2 b := by rcases h_eq with ⟨_, rfl, _, _⟩ | ⟨_, rfl, _, _⟩; exact hdq7; exact hdp7
             have hCb2 : 2 <= Cb.card := by rcases h_eq with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩; exact hq_ge2; exact hp_ge2
             rw [ceom hc0b]; omega)
           (fun c hc => by
             have hb : e.d2 a - 6 <= (U a c \ {u, w0}).card := by
               rcases h_eq with ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩
               exact hUp_big c (mme hc); exact hUq_big c (mme hc)
             have hsa1 : Ca.card + 1 <= e.d2 a - 4 := by rcases h_eq with ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩; exact hsp1; exact hsq1
             have hda7 : 7 <= e.d2 a := by rcases h_eq with ⟨rfl, _, _, _⟩ | ⟨rfl, _, _, _⟩; exact hdp7; exact hdq7
             have hCa2 : 2 <= Ca.card := by rcases h_eq with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩; exact hp_ge2; exact hq_ge2
             rw [ceom (memr ⟨hcua_ne0, hcua_a⟩), ceom hc0a]; omega)
       exact hsolve_ab a b Ca Cb h_eq c_ua hcua_u hcua_nb ha_nScua fu fa fb i1 m1 i3 m3 i2 m2 d13 d12 (fun c h1 h2 => (d23 c h2 h1).symm)
   by_cases hq2 : Cq.card + 2 <= e.d2 q - 4
   · exact hdo_b2 p q Cp Cq (Or.inl ⟨rfl, rfl, rfl, rfl⟩) hup_sh hq2
   · have hq_sh : (Cu ∩ Cq).Nonempty := hq2_or_uq.resolve_left hq2
     by_cases hp2 : Cp.card + 2 <= e.d2 p - 4
     · exact hdo_b2 q p Cq Cp (Or.inr ⟨rfl, rfl, rfl, rfl⟩) hq_sh hp2
     ·
       have hp_nT : p ∉ T := fun h => hp2 (by split_ifs at hfp_deg <;> omega)
       have hq_nT : q ∉ T := fun h => hq2 (by split_ifs at hfq_deg <;> omega)
       have hp_nA : p ∉ A cL := fun h => hp2 (by split_ifs at hfp_deg <;> omega)
       have hq_nA : q ∉ A cL := fun h => hq2 (by split_ifs at hfq_deg <;> omega)
       have hu_nSL : u ∉ e.S cL := fun h => branchB_no_edge_in_ScL e hcLw hup h (hp_nsup.resolve_right hp_nA) hLup
       have ⟨hdu9, huT⟩ : e.d2 u = 9 /\ u ∈ T := by
         rcases hT_spec with ⟨_, _, hall9⟩ | ⟨y2, hy2P, hsy2, hTeq, _, _⟩
         · have hP3 : e.P.card = 3 := by
             rw [hPeq, cinm (by simp only [mem_insert, mem_singleton, hup, huq, or_self, not_false_eq_true]), cpair hpq]
           have hsP : e.s ∈ ({u, p, q} : (Finset (Fin 13))) := hPeq ▸ hTP hsT
           have hsu : e.s = u := by
             rcases mimp hsP with h | h; exact h
             rcases mimp h with h' | h'; exact absurd (h' ▸ hsT) hp_nT; exact absurd (msmp h' ▸ hsT) hq_nT
           exact ⟨hall9 hP3 u huP, hsu ▸ hsT⟩
         · have hsP : e.s ∈ ({u, p, q} : (Finset (Fin 13))) := hPeq ▸ hTP hsT
           have hyP : y2 ∈ ({u, p, q} : (Finset (Fin 13))) := hPeq ▸ hy2P
           have hsu : e.s = u := by
             rcases mimp hsP with h | h; exact h
             rcases mimp h with h' | h'; exact absurd (h' ▸ hsT) hp_nT; exact absurd (msmp h' ▸ hsT) hq_nT
           have hyu : y2 = u := by
             have hyT : y2 ∈ T := hTeq ▸ mim (mss _)
             rcases mimp hyP with h | h; exact h
             rcases mimp h with h' | h'; exact absurd (h' ▸ hyT) hp_nT; exact absurd (msmp h' ▸ hyT) hq_nT
           exact absurd (hsu.trans hyu.symm) hsy2
       have hdo_ubig : ∀ (a b : Fin 13) (Ca Cb : Finset (Fin 7))
           (h_eq : (a = p /\ b = q /\ Ca = Cp /\ Cb = Cq) \/ (a = q /\ b = p /\ Ca = Cq /\ Cb = Cp))
           (c_ua : Fin 7) (hcua_u : c_ua ∈ Cu) (hcua_a : c_ua ∈ Ca),
           (∀ c ∈ Cu.erase c_ua, (Cu.erase c_ua).card + 1 <= (U u c \ {p, q}).card) ->
           ∃ N_base : Fin 7 -> Finset (Finset (Fin 13)),
             (∀ c, N_base c ⊆ e.L.filter fun z => z.card = 2) /\
             (∀ c, ∀ e₁ ∈ N_base c, ∀ e₂ ∈ N_base c, e₁ ≠ e₂ -> Disjoint e₁ e₂) /\
             (∀ c, ∀ z ∈ N_base c, Disjoint z (e.S c)) /\
             (∀ c₁ c₂, c₁ ≠ c₂ -> Disjoint (N_base c₁) (N_base c₂)) /\
             (∀ c, c ∉ R -> N_base c = ∅) /\
             (∀ c ∈ R, ∀ x ∈ A c, ∃ z ∈ N_base c, x ∈ z) :=
         fun a b Ca Cb h_eq c_ua hcua_u hcua_a hubig => by
           have h012_ab : ∀ c, c ∈ Cu -> c ∈ Ca -> c ∉ Cb := fun c h0 h1 h2 => by
             rcases h_eq with ⟨_, _, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩; exact h012 c h0 h1 h2; exact h012 c h0 h2 h1
           have hcua_nb : c_ua ∉ Cb := h012_ab c_ua hcua_u hcua_a
           have ha_nScua : a ∉ e.S c_ua := by rcases h_eq with ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩; exact hpS c_ua hcua_a; exact hqS c_ua hcua_a
           have hc0a : c0 ∈ Ca := by rcases h_eq with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩; exact hc0p; exact hc0q
           have hc0b : c0 ∈ Cb := by rcases h_eq with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩; exact hc0q; exact hc0p
           have hcua_ne0 : c_ua ≠ c0 := fun h => hcua_nb (h ▸ hc0b)
           have hUb_ge : ∀ c ∈ Cb.erase c0, (Cb.erase c0).card <= (U b c \ {u, w0}).card := fun c hc => by
             have hb : e.d2 b - 6 <= (U b c \ {u, w0}).card := by
               rcases h_eq with ⟨_, rfl, _, rfl⟩ | ⟨_, rfl, _, rfl⟩; exact hUq_big c hc; exact hUp_big c hc
             have hsb1 : Cb.card + 1 <= e.d2 b - 4 := by rcases h_eq with ⟨_, rfl, _, rfl⟩ | ⟨_, rfl, _, rfl⟩; exact hsq1; exact hsp1
             rw [ceom hc0b]; omega
           obtain ⟨fb, fu, fa, i1, m1, i2, m2, i3, m3, d12, d13, d23⟩ :=
             hall_three_seq3 (Cb.erase c0) (Cu.erase c_ua) ((Ca.erase c0).erase c_ua)
               (fun c hb hu ha => h012_ab c (mme hu) (mme (mme ha)) (mme hb))
               (fun c => U b c \ {u, w0}) (fun c => U u c \ {p, q}) (fun c => U a c \ {u, w0})
               (fun c hc => by have := hUb_ge c hc; have := cp_r ⟨c, hc⟩; omega)
               (fun ca ha _ _ _ => (hUb_ge ca ha).trans (clc subset_union_left))
               hubig
               (fun c hc => by
                 have hb : e.d2 a - 6 <= (U a c \ {u, w0}).card := by
                   rcases h_eq with ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩
                   exact hUp_big c (mme hc); exact hUq_big c (mme hc)
                 have hsa1 : Ca.card + 1 <= e.d2 a - 4 := by rcases h_eq with ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩; exact hsp1; exact hsq1
                 have hda7 : 7 <= e.d2 a := by rcases h_eq with ⟨rfl, _, _, _⟩ | ⟨rfl, _, _, _⟩; exact hdp7; exact hdq7
                 have hCa2 : 2 <= Ca.card := by rcases h_eq with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩; exact hp_ge2; exact hq_ge2
                 rw [ceom (memr ⟨hcua_ne0, hcua_a⟩), ceom hc0a]; omega)
           exact hsolve_ab a b Ca Cb h_eq c_ua hcua_u hcua_nb ha_nScua fu fa fb i2 m2 i3 m3 i1 m1 d23 (fun c h0 h2 => (d12 c h2 h0).symm) (fun c h1 h2 => (d13 c h2 h1).symm)
       by_cases huA : u ∈ A cL
       ·
         rw [if_pos huA, if_pos huT, hdu9] at hfu_deg
         have hCu2 : Cu.card = 2 := by omega
         obtain ⟨c1, hc1⟩ := hup_sh; obtain ⟨c2, hc2⟩ := hq_sh
         have h1u := (minp hc1).1; have h1p := (minp hc1).2
         have h2u := (minp hc2).1; have h2q := (minp hc2).2
         have hne12 : c1 ≠ c2 := fun h => h012 c1 h1u h1p (h ▸ h2q)
         have hCu_eq : Cu = {c1, c2} := (eoscl (isub h1u (ssir h2u)) (by rw [cpair hne12]; omega)).symm
         by_cases hge2 : 2 <= (U u c2 \ {p, q}).card
         · refine hdo_ubig p q Cp Cq (Or.inl ⟨rfl, rfl, rfl, rfl⟩) c1 h1u h1p fun c hc => ?_
           have hc2' : c = c2 := by
             have h1 := mme hc; rw [hCu_eq] at h1
             rcases mimp h1 with h | h; exact absurd h (memp hc).1; exact msmp h
           rw [ceom h1u, hCu2, hc2']; omega
         · have hge2_1 : 2 <= (U u c1 \ {p, q}).card := by
             have hu := hUu_2 c1 h1u c2 h2u hne12
             have := cul (U u c1 \ {p, q}) (U u c2 \ {p, q}); omega
           refine hdo_ubig q p Cq Cp (Or.inr ⟨rfl, rfl, rfl, rfl⟩) c2 h2u h2q fun c hc => ?_
           have hc1' : c = c1 := by
             have h1 := mme hc; rw [hCu_eq] at h1
             rcases mimp h1 with h | h; exact h; exact absurd (msmp h) (memp hc).1
           rw [ceom h2u, hCu2, hc1']; omega
       ·
         rw [if_neg huA, if_pos huT, hdu9] at hfu_deg
         obtain ⟨c1, hc1⟩ := hup_sh
         refine hdo_ubig p q Cp Cq (Or.inl ⟨rfl, rfl, rfl, rfl⟩) c1 (minp hc1).1 (minp hc1).2 fun c hc => ?_
         have hsup := hfu_sup hu_nSL huA c (mme hc)
         have hcard : (U u c).card = e.avail u c := card_N2_sdiff_eq_avail e.L e.hlin u (e.S c) (huS c (mme hc))
         have hsub := csdi (U u c) ({p, q} : (Finset (Fin 13)))
         have hint : (U u c ∩ ({p, q} : (Finset (Fin 13)))).card <= 2 := (clc inter_subset_right).trans (by rw [cpair hpq])
         rw [ceom (minp hc1).1]; omega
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
set_option maxHeartbeats 1200000 in
private lemma deg2_main_E2_case4 (e : P3Env)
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
   {u p q : Fin 13} (hup : u ≠ p) (huq : u ≠ q) (hpq : p ≠ q)
   (hPeq : e.P = {u, p, q})
   (hu_ge2 : 2 <= ((univ.erase cL).filter fun c => u ∈ A c).card)
   (hp_ge2 : 2 <= ((univ.erase cL).filter fun c => p ∈ A c).card)
   (hq_ge2 : 2 <= ((univ.erase cL).filter fun c => q ∈ A c).card)
   (hu_av2 : ∀ c ∈ (univ.erase cL).filter fun c => u ∈ A c, 2 <= e.avail u c)
   (hp_av2 : ∀ c ∈ (univ.erase cL).filter fun c => p ∈ A c, 2 <= e.avail p c)
   (hq_av2 : ∀ c ∈ (univ.erase cL).filter fun c => q ∈ A c, 2 <= e.avail q c)
   (hLup : ({u, p} : (Finset (Fin 13))) ∈ e.L) (hLuq : ({u, q} : (Finset (Fin 13))) ∈ e.L) (hnpq : ({p, q} : (Finset (Fin 13))) ∉ e.L)
   (hup_ne : (((univ.erase cL).filter fun c => u ∈ A c) ∩ ((univ.erase cL).filter fun c => p ∈ A c)).Nonempty)
   (huq_emp : (((univ.erase cL).filter fun c => u ∈ A c) ∩ ((univ.erase cL).filter fun c => q ∈ A c)) = ∅)
   (hpq_ne : (((univ.erase cL).filter fun c => p ∈ A c) ∩ ((univ.erase cL).filter fun c => q ∈ A c)).Nonempty) :
   ∃ N_base : Fin 7 -> Finset (Finset (Fin 13)),
     (∀ c, N_base c ⊆ e.L.filter fun z => z.card = 2) /\
     (∀ c, ∀ e₁ ∈ N_base c, ∀ e₂ ∈ N_base c, e₁ ≠ e₂ -> Disjoint e₁ e₂) /\
     (∀ c, ∀ z ∈ N_base c, Disjoint z (e.S c)) /\
     (∀ c₁ c₂, c₁ ≠ c₂ -> Disjoint (N_base c₁) (N_base c₂)) /\
     (∀ c, c ∉ (univ.erase cL) -> N_base c = ∅) /\
     (∀ c ∈ (univ.erase cL), ∀ x ∈ A c, ∃ z ∈ N_base c, x ∈ z) := by
 let R := (univ : Finset (Fin 7)).erase cL
 let Cu := R.filter fun c => u ∈ A c
 let Cp := R.filter fun c => p ∈ A c
 let Cq := R.filter fun c => q ∈ A c
 let N2 : Fin 13 -> (Finset (Fin 13)) := fun v => (e.L.filter fun z => z.card = 2 /\ v ∈ z).biUnion fun z => z.erase v
 let U : Fin 13 -> Fin 7 -> (Finset (Fin 13)) := fun v c => N2 v \ e.S c
 change 2 <= Cu.card at hu_ge2; change 2 <= Cp.card at hp_ge2; change 2 <= Cq.card at hq_ge2
 have huP : u ∈ e.P := hPeq ▸ mis _ _
 have hpP : p ∈ e.P := hPeq ▸ mim (mis _ _)
 have hqP : q ∈ e.P := hPeq ▸ mim (mim (mss _))
 have hP3 : e.P.card = 3 := by
   rw [hPeq, cinm (by simp only [mem_insert, mem_singleton, hup, huq, or_self, not_false_eq_true]), cpair hpq]
 have hdu7 : 7 <= e.d2 u := (mfp huP).2; have hdp7 : 7 <= e.d2 p := (mfp hpP).2; have hdq7 : 7 <= e.d2 q := (mfp hqP).2
 have ⟨hfu_deg, hfu_sup⟩ := branchB_vertex_facts e hcLw T A hAsub hAdeg hAphi huP
 have ⟨hfp_deg, hfp_sup⟩ := branchB_vertex_facts e hcLw T A hAsub hAdeg hAphi hpP
 have ⟨hfq_deg, hfq_sup⟩ := branchB_vertex_facts e hcLw T A hAsub hAdeg hAphi hqP
 change Cu.card + (if u ∈ A cL then 1 else 0) = (if u ∈ T then e.d2 u - 6 else e.d2 u - 5) at hfu_deg
 change Cp.card + (if p ∈ A cL then 1 else 0) = (if p ∈ T then e.d2 p - 6 else e.d2 p - 5) at hfp_deg
 change Cq.card + (if q ∈ A cL then 1 else 0) = (if q ∈ T then e.d2 q - 6 else e.d2 q - 5) at hfq_deg
 have hsu1 : Cu.card + 1 <= e.d2 u - 4 := by split_ifs at hfu_deg <;> omega
 have hsp1 : Cp.card + 1 <= e.d2 p - 4 := by split_ifs at hfp_deg <;> omega
 have hsq1 : Cq.card + 1 <= e.d2 q - 4 := by split_ifs at hfq_deg <;> omega
 have hRm2 : ∀ c ∈ R, e.m c = 2 := fun c hc => (hrest c (memp hc).1).1
 have hAcap2 : ∀ c ∈ R, (A c).card <= 2 := fun c hc => by have := hAcap c; rw [(hrest c (memp hc).1).2.2.2] at this; exact this
 have h012 : ∀ c, c ∈ Cu -> c ∈ Cp -> c ∉ Cq := fun c h0 h1 h2 => by
   have hsub : ({u, p, q} : (Finset (Fin 13))) ⊆ A c := isub (mfp h0).2 (isub (mfp h1).2 (ssir (mfp h2).2))
   have hc3 : ({u, p, q} : (Finset (Fin 13))).card = 3 := by
     rw [cinm (by simp only [mem_insert, mem_singleton, hup, huq, or_self, not_false_eq_true]), cpair hpq]
   have := clc hsub; have := hAcap2 c (mfp h0).1; omega
 have hU_card2 : ∀ {v : Fin 13} {Cv : Finset (Fin 7)}, (∀ c ∈ Cv, 2 <= e.avail v c) -> ∀ c ∈ Cv, 2 <= (U v c).card :=
   fun {v Cv} hv2 c hc => by
     rw [card_N2_sdiff_eq_avail e.L e.hlin v (e.S c) (not_mem_S_of_avail_pos e.L (e.S c) v (show 1 <= e.avail v c by have := hv2 c hc; omega))]
     exact hv2 c hc
 have hU_pair : ∀ v ca cb, ca ∈ R -> cb ∈ R -> ca ≠ cb -> e.d2 v - 4 <= (U v ca ∪ U v cb).card := fun v ca cb h1 h2 hne => by
   have h := p3_union_pair e v ca cb hne; rw [hRm2 ca h1, hRm2 cb h2] at h; exact h
 have hnotU : ∀ {a b : Fin 13}, ({a, b} : (Finset (Fin 13))) ∉ e.L -> ∀ c, b ∉ U a c :=
   fun hnL c hb => hnL (edge_of_N2 e.L e.hlin (msdp hb).1).1
 have huS : ∀ c ∈ Cu, u ∉ e.S c := fun c hc => not_mem_S_of_avail_pos e.L (e.S c) u (show 1 <= e.avail u c by have := hu_av2 c hc; omega)
 have hpS : ∀ c ∈ Cp, p ∉ e.S c := fun c hc => not_mem_S_of_avail_pos e.L (e.S c) p (show 1 <= e.avail p c by have := hp_av2 c hc; omega)
 have hqS : ∀ c ∈ Cq, q ∉ e.S c := fun c hc => not_mem_S_of_avail_pos e.L (e.S c) q (show 1 <= e.avail q c by have := hq_av2 c hc; omega)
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
 have hT_ge2_or_9 : (e.d2 u = 9 /\ e.d2 p = 9 /\ e.d2 q = 9 /\ (u ∈ T \/ p ∈ T \/ q ∈ T)) \/
     ((u ∈ T /\ p ∈ T) \/ (u ∈ T /\ q ∈ T) \/ (p ∈ T /\ q ∈ T)) := by
   rcases hT_spec with ⟨_, _, hall9⟩ | ⟨y2, hy2P, hsy2, hTeq, _, _⟩
   · left; refine ⟨hall9 hP3 u huP, hall9 hP3 p hpP, hall9 hP3 q hqP, ?_⟩
     have hsP : e.s ∈ ({u, p, q} : (Finset (Fin 13))) := hPeq ▸ hTP hsT
     rcases mimp hsP with h | h; exact Or.inl (h ▸ hsT)
     rcases mimp h with h' | h'; exact Or.inr (Or.inl (h' ▸ hsT)); exact Or.inr (Or.inr (msmp h' ▸ hsT))
   · right
     have hsP : e.s ∈ ({u, p, q} : (Finset (Fin 13))) := hPeq ▸ hTP hsT
     have hyP : y2 ∈ ({u, p, q} : (Finset (Fin 13))) := hPeq ▸ hy2P
     have hyT : y2 ∈ T := hTeq ▸ mim (mss _)
     rcases mimp hsP with h1 | h1 <;> rcases mimp hyP with h2 | h2
     · exact absurd (h1.trans h2.symm) hsy2
     · rcases mimp h2 with h2' | h2'
       · exact Or.inl ⟨h1 ▸ hsT, h2' ▸ hyT⟩
       · exact Or.inr (Or.inl ⟨h1 ▸ hsT, msmp h2' ▸ hyT⟩)
     · rcases mimp h1 with h1' | h1'
       · exact Or.inl ⟨h2 ▸ hyT, h1' ▸ hsT⟩
       · exact Or.inr (Or.inl ⟨h2 ▸ hyT, msmp h1' ▸ hsT⟩)
     · rcases mimp h1 with h1' | h1' <;> rcases mimp h2 with h2' | h2'
       · exact absurd (h1'.trans h2'.symm) hsy2
       · exact Or.inr (Or.inr ⟨h1' ▸ hsT, msmp h2' ▸ hyT⟩)
       · exact Or.inr (Or.inr ⟨h2' ▸ hyT, msmp h1' ▸ hsT⟩)
       · exact absurd ((msmp h1').trans (msmp h2').symm) hsy2
 have h8_of_T : ∀ v, v ∈ ({u, p, q} : (Finset (Fin 13))) -> v ∈ T -> 8 <= e.d2 v := fun v hv hvT => by
   rcases mimp hv with rfl | hv'
   · rw [if_pos hvT] at hfu_deg; split_ifs at hfu_deg <;> omega
   · rcases mimp hv' with rfl | hv''
     · rw [if_pos hvT] at hfp_deg; split_ifs at hfp_deg <;> omega
     · rw [msmp hv''] at hvT ⊢; rw [if_pos hvT] at hfq_deg; split_ifs at hfq_deg <;> omega
 change (Cu ∩ Cp).Nonempty at hup_ne; change Cu ∩ Cq = ∅ at huq_emp; change (Cp ∩ Cq).Nonempty at hpq_ne
 have mk_1 : ∀ (a b : Fin 13) (Ca Cb : Finset (Fin 7))
     (h_eq : (a = p /\ b = q /\ Ca = Cp /\ Cb = Cq) \/ (a = q /\ b = p /\ Ca = Cq /\ Cb = Cp))
     (c_ua : Fin 7) (hcua_u : c_ua ∈ Cu) (hcua_nb : c_ua ∉ Cb) (ha_nScua : a ∉ e.S c_ua)
     (fu : ↑(Cu.erase c_ua) -> Fin 13) (fa : ↑(Ca.erase c_ua) -> Fin 13) (fb : ↑Cb -> Fin 13),
     Function.Injective fu -> (∀ c, fu c ∈ U u c.1) -> (∀ c, fu c ≠ a) ->
     Function.Injective fa -> (∀ c, fa c ∈ U a c.1) -> (∀ c, fa c ≠ u) ->
     Function.Injective fb -> (∀ c, fb c ∈ U b c.1) ->
     (∀ (c : Fin 7) (h0 : c ∈ Cu.erase c_ua) (h1 : c ∈ Ca.erase c_ua), fu ⟨c, h0⟩ ≠ fa ⟨c, h1⟩) ->
     (∀ (c : Fin 7) (h0 : c ∈ Cu.erase c_ua) (h2 : c ∈ Cb), fu ⟨c, h0⟩ ≠ fb ⟨c, h2⟩ /\ fu ⟨c, h0⟩ ≠ b /\ fb ⟨c, h2⟩ ≠ u) ->
     (∀ (c : Fin 7) (h1 : c ∈ Ca.erase c_ua) (h2 : c ∈ Cb), fa ⟨c, h1⟩ ≠ fb ⟨c, h2⟩) ->
     (∀ (c0 : ↑(Cu.erase c_ua)) (c2 : ↑Cb), ¬ (fu c0 = b /\ fb c2 = u)) ->
     ∃ N_base : Fin 7 -> Finset (Finset (Fin 13)),
       (∀ c, N_base c ⊆ e.L.filter fun z => z.card = 2) /\
       (∀ c, ∀ e₁ ∈ N_base c, ∀ e₂ ∈ N_base c, e₁ ≠ e₂ -> Disjoint e₁ e₂) /\
       (∀ c, ∀ z ∈ N_base c, Disjoint z (e.S c)) /\
       (∀ c₁ c₂, c₁ ≠ c₂ -> Disjoint (N_base c₁) (N_base c₂)) /\
       (∀ c, c ∉ R -> N_base c = ∅) /\
       (∀ c ∈ R, ∀ x ∈ A c, ∃ z ∈ N_base c, x ∈ z) :=
   fun a b Ca Cb h_eq c_ua hcua_u hcua_nb ha_nScua fu fa fb iu mu funa ia ma fanu ib mb d01 d02 d12 nc02 => by
     have hua : u ≠ a := by rcases h_eq with ⟨rfl, _, _, _⟩ | ⟨rfl, _, _, _⟩; exact hup; exact huq
     have hub : u ≠ b := by rcases h_eq with ⟨_, rfl, _, _⟩ | ⟨_, rfl, _, _⟩; exact huq; exact hup
     have hab : a ≠ b := by rcases h_eq with ⟨rfl, rfl, _, _⟩ | ⟨rfl, rfl, _, _⟩; exact hpq; exact hpq.symm
     have hLua : ({u, a} : (Finset (Fin 13))) ∈ e.L := by rcases h_eq with ⟨rfl, _, _, _⟩ | ⟨rfl, _, _, _⟩; exact hLup; exact hLuq
     have hnab : ({a, b} : (Finset (Fin 13))) ∉ e.L := by rcases h_eq with ⟨rfl, rfl, _, _⟩ | ⟨rfl, rfl, _, _⟩; exact hnpq; rw [pair_comm]; exact hnpq
     have hCaR : Ca ⊆ R := by rcases h_eq with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ <;> exact fsub _ _
     have hCbR : Cb ⊆ R := by rcases h_eq with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> exact fsub _ _
     have haS : ∀ c ∈ Ca, a ∉ e.S c := by rcases h_eq with ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩; exact hpS; exact hqS
     have hbS : ∀ c ∈ Cb, b ∉ e.S c := by rcases h_eq with ⟨_, rfl, _, rfl⟩ | ⟨_, rfl, _, rfl⟩; exact hqS; exact hpS
     have h012_ab : ∀ c, c ∈ Cu -> c ∈ Ca -> c ∉ Cb := fun c h0 h1 h2 => by
       rcases h_eq with ⟨_, _, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩; exact h012 c h0 h1 h2; exact h012 c h0 h2 h1
     obtain ⟨Nb0, a1, a2, a3, a4, a5, hcu0, hca0, hcb0, hemp0, hmem0⟩ :=
       mk_nb_three e R hua hub hab (Cu.erase c_ua) (Ca.erase c_ua) Cb
         ((esub _ _).trans (fsub _ _)) ((esub _ _).trans hCaR) hCbR
         (fun c h0 h1 h2 => h012_ab c (mme h0) (mme h1) h2)
         (fun c hc => huS c (mme hc)) (fun c hc => haS c (mme hc)) hbS
         fu iu mu fa ia ma fb ib mb
         (fun c h0 h1 => ⟨d01 c h0 h1, funa ⟨c, h0⟩, fanu ⟨c, h1⟩⟩) d02
         (fun c h1 h2 => ⟨d12 c h1 h2, fun h => hnotU hnab c (h ▸ ma ⟨c, h1⟩), fun h => hnotU (by rw [pair_comm]; exact hnab) c (h ▸ mb ⟨c, h2⟩)⟩)
         (fun c0 _ ⟨h, _⟩ => funa c0 h) nc02 (fun c1 _ ⟨h, _⟩ => hnotU hnab c1.1 (h ▸ ma c1))
     have hNb0_cua : Nb0 c_ua = ∅ := hemp0 c_ua (nmer _ _) (nmer _ _) hcua_nb
     have hnu_ua : ∀ c, ({u, a} : (Finset (Fin 13))) ∉ Nb0 c := fun c hm => by
       rcases hmem0 c {u, a} hm with ⟨hu', hEq⟩ | ⟨ha', hEq⟩ | ⟨hb', hEq⟩
       · have ha_in : a ∈ ({u, fu ⟨c, hu'⟩} : (Finset (Fin 13))) := hEq.symm ▸ mim (mss _)
         rcases mimp ha_in with h | h; exact hua h.symm; exact funa ⟨c, hu'⟩ (msmp h).symm
       · have hu_in : u ∈ ({a, fa ⟨c, ha'⟩} : (Finset (Fin 13))) := hEq.symm ▸ mis _ _
         rcases mimp hu_in with h | h; exact hua h; exact fanu ⟨c, ha'⟩ (msmp h).symm
       · have ha_in : a ∈ ({b, fb ⟨c, hb'⟩} : (Finset (Fin 13))) := hEq.symm ▸ mim (mss _)
         rcases mimp ha_in with h | h; exact hab h
         exact hnotU (by rw [pair_comm]; exact hnab) c ((msmp h).symm ▸ mb ⟨c, hb'⟩)
     have hdj_ua : Disjoint ({u, a} : (Finset (Fin 13))) (e.S c_ua) := dlp fun x hx hxS => by
       rcases mimp hx with rfl | hx'; exact huS c_ua hcua_u hxS; rw [msmp hx'] at hxS; exact ha_nScua hxS
     obtain ⟨Nb1, b1, b2, b3, b4, b5, hsub1, hm_ua, _⟩ :=
       add_edge_to_color e R Nb0 a1 a2 a3 a4 a5 (mfp hcua_u).1 hua hLua hdj_ua
         (fun z hz => by rw [hNb0_cua] at hz; exact absurd hz (nme _)) hnu_ua
     refine ⟨Nb1, b1, b2, b3, b4, b5, fun c hcR x hxA => ?_⟩
     have hxP : x ∈ ({u, a, b} : (Finset (Fin 13))) := by
       have h1 : x ∈ ({u, p, q} : (Finset (Fin 13))) := hPeq ▸ hAsub c hxA
       rcases h_eq with ⟨hap, hbq, _, _⟩ | ⟨haq, hbp, _, _⟩
       · rw [hap, hbq]; exact h1
       · rw [haq, hbp]
         rcases mimp h1 with h | h; exact h ▸ mis _ _
         rcases mimp h with h' | h'; exact mim (mim (mem_singleton.mpr h'))
         exact mim (msmp h' ▸ mis _ _)
     rcases mimp hxP with hxu | hx'
     · rw [hxu] at hxA ⊢
       by_cases hc : c = c_ua; exact ⟨({u, a} : (Finset (Fin 13))), hc ▸ hm_ua, mis _ _⟩
       obtain ⟨z, hz, hxz⟩ := hcu0 c (memr ⟨hc, mfr ⟨hcR, hxA⟩⟩); exact ⟨z, hsub1 c hz, hxz⟩
     · rcases mimp hx' with hxa | hx''
       · rw [hxa] at hxA ⊢
         by_cases hc : c = c_ua; exact ⟨({u, a} : (Finset (Fin 13))), hc ▸ hm_ua, mim (mss _)⟩
         have hca : c ∈ Ca := by rcases h_eq with ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩ <;> exact mfr ⟨hcR, hxA⟩
         obtain ⟨z, hz, hxz⟩ := hca0 c (memr ⟨hc, hca⟩); exact ⟨z, hsub1 c hz, hxz⟩
       · rw [msmp hx''] at hxA ⊢
         have hcb : c ∈ Cb := by rcases h_eq with ⟨_, rfl, _, rfl⟩ | ⟨_, rfl, _, rfl⟩ <;> exact mfr ⟨hcR, hxA⟩
         obtain ⟨z, hz, hxz⟩ := hcb0 c hcb; exact ⟨z, hsub1 c hz, hxz⟩
 have hE2_4 : ∀ (a b : Fin 13) (Ca Cb : Finset (Fin 7))
     (h_eq : (a = p /\ b = q /\ Ca = Cp /\ Cb = Cq) \/ (a = q /\ b = p /\ Ca = Cq /\ Cb = Cp)),
     (Cu ∩ Ca).Nonempty -> Cu ∩ Cb = ∅ -> (Ca ∩ Cb).Nonempty ->
     ∃ N_base : Fin 7 -> Finset (Finset (Fin 13)),
       (∀ c, N_base c ⊆ e.L.filter fun z => z.card = 2) /\
       (∀ c, ∀ e₁ ∈ N_base c, ∀ e₂ ∈ N_base c, e₁ ≠ e₂ -> Disjoint e₁ e₂) /\
       (∀ c, ∀ z ∈ N_base c, Disjoint z (e.S c)) /\
       (∀ c₁ c₂, c₁ ≠ c₂ -> Disjoint (N_base c₁) (N_base c₂)) /\
       (∀ c, c ∉ R -> N_base c = ∅) /\
       (∀ c ∈ R, ∀ x ∈ A c, ∃ z ∈ N_base c, x ∈ z) :=
   fun a b Ca Cb h_eq hua_ne hub_emp hab_ne => by
     have ha_av2 : ∀ c ∈ Ca, 2 <= e.avail a c := by rcases h_eq with ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩; exact hp_av2; exact hq_av2
     have hb_av2 : ∀ c ∈ Cb, 2 <= e.avail b c := by rcases h_eq with ⟨_, rfl, _, rfl⟩ | ⟨_, rfl, _, rfl⟩; exact hq_av2; exact hp_av2
     have hCaR : Ca ⊆ R := by rcases h_eq with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ <;> exact fsub _ _
     have hCbR : Cb ⊆ R := by rcases h_eq with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> exact fsub _ _
     have hsa1 : Ca.card + 1 <= e.d2 a - 4 := by rcases h_eq with ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩; exact hsp1; exact hsq1
     have hsb1 : Cb.card + 1 <= e.d2 b - 4 := by rcases h_eq with ⟨_, rfl, _, rfl⟩ | ⟨_, rfl, _, rfl⟩; exact hsq1; exact hsp1
     have haS : ∀ c ∈ Ca, a ∉ e.S c := by rcases h_eq with ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩; exact hpS; exact hqS
     have hda7 : 7 <= e.d2 a := by rcases h_eq with ⟨rfl, _, _, _⟩ | ⟨rfl, _, _, _⟩; exact hdp7; exact hdq7
     have hdb7 : 7 <= e.d2 b := by rcases h_eq with ⟨_, rfl, _, _⟩ | ⟨_, rfl, _, _⟩; exact hdq7; exact hdp7
     have hCa2 : 2 <= Ca.card := by rcases h_eq with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩; exact hp_ge2; exact hq_ge2
     have hCb2 : 2 <= Cb.card := by rcases h_eq with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩; exact hq_ge2; exact hp_ge2
     have h012_ab : ∀ c, c ∈ Cu -> c ∈ Ca -> c ∉ Cb := fun c h0 _ h2 => nme c (hub_emp ▸ minr ⟨h0, h2⟩)
     have hab_ne' : a ≠ b := by rcases h_eq with ⟨rfl, rfl, _, _⟩ | ⟨rfl, rfl, _, _⟩; exact hpq; exact hpq.symm
     have hLua : ({u, a} : (Finset (Fin 13))) ∈ e.L := by rcases h_eq with ⟨rfl, _, _, _⟩ | ⟨rfl, _, _, _⟩; exact hLup; exact hLuq
     have hLub : ({u, b} : (Finset (Fin 13))) ∈ e.L := by rcases h_eq with ⟨_, rfl, _, _⟩ | ⟨_, rfl, _, _⟩; exact hLuq; exact hLup
     have hfa_deg : Ca.card + (if a ∈ A cL then 1 else 0) = (if a ∈ T then e.d2 a - 6 else e.d2 a - 5) := by
       rcases h_eq with ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩; exact hfp_deg; exact hfq_deg
     have hfb_deg : Cb.card + (if b ∈ A cL then 1 else 0) = (if b ∈ T then e.d2 b - 6 else e.d2 b - 5) := by
       rcases h_eq with ⟨_, rfl, _, rfl⟩ | ⟨_, rfl, _, rfl⟩; exact hfq_deg; exact hfp_deg
     have hfa_sup : a ∉ e.S cL -> a ∉ A cL -> ∀ c ∈ Ca, e.d2 a - 4 <= e.avail a c := by
       rcases h_eq with ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩; exact hfp_sup; exact hfq_sup
     have hfb_sup : b ∉ e.S cL -> b ∉ A cL -> ∀ c ∈ Cb, e.d2 b - 4 <= e.avail b c := by
       rcases h_eq with ⟨_, rfl, _, rfl⟩ | ⟨_, rfl, _, rfl⟩; exact hfq_sup; exact hfp_sup
     by_cases hsu2 : Cu.card + 2 <= e.d2 u - 4
     ·
       have hUu_pair : ∀ ca ∈ Cu, ∀ cb ∈ Cu, ca ≠ cb -> e.d2 u - 6 <= ((U u ca \ {a, b}) ∪ (U u cb \ {a, b})).card :=
         fun ca ha cb hb hne => hpair_sub2 u a b ca cb (mfp ha).1 (mfp hb).1 hne
       by_cases hbad : ∃ c_bad ∈ Cu, U u c_bad = {a, b}
       · obtain ⟨c_bad, hcb_u, hcb_eq⟩ := hbad
         have hcb_nb : c_bad ∉ Cb := fun h => nme c_bad (hub_emp ▸ minr ⟨hcb_u, h⟩)
         have ha_nScb : a ∉ e.S c_bad := (msdp (hcb_eq ▸ mis a {b})).2
         have hUu_big : ∀ c ∈ Cu.erase c_bad, (Cu.erase c_bad).card + 1 <= (U u c \ {a, b}).card := fun c hc => by
           have hne : c_bad ≠ c := (memp hc).1.symm
           have hu := hU_pair u c_bad c (mfp hcb_u).1 (mfp (mme hc)).1 hne
           have hsub : U u c_bad ∪ U u c ⊆ (U u c \ {a, b}) ∪ ({a, b} : (Finset (Fin 13))) := fun x hx => by
             by_cases hx2 : x ∈ ({a, b} : (Finset (Fin 13))); exact mur_ _ hx2
             rcases mump hx with h | h; rw [hcb_eq] at h; exact absurd h hx2; exact mul_ _ (msdr ⟨h, hx2⟩)
           have := clc hsub; have := cul (U u c \ {a, b}) ({a, b} : (Finset (Fin 13))); rw [cpair hab_ne'] at this; rw [ceom hcb_u]; omega
         have hfinish_cb : ∀ (fa : ↑(Ca.erase c_bad) -> Fin 13) (fb : ↑Cb -> Fin 13),
             Function.Injective fa -> (∀ c, fa c ∈ U a c.1 \ {u}) ->
             Function.Injective fb -> (∀ c, fb c ∈ U b c.1) ->
             (∀ (c : Fin 7) (h1 : c ∈ Ca.erase c_bad) (h2 : c ∈ Cb), fa ⟨c, h1⟩ ≠ fb ⟨c, h2⟩) ->
             ∃ N_base : Fin 7 -> Finset (Finset (Fin 13)),
               (∀ c, N_base c ⊆ e.L.filter fun z => z.card = 2) /\
               (∀ c, ∀ e₁ ∈ N_base c, ∀ e₂ ∈ N_base c, e₁ ≠ e₂ -> Disjoint e₁ e₂) /\
               (∀ c, ∀ z ∈ N_base c, Disjoint z (e.S c)) /\
               (∀ c₁ c₂, c₁ ≠ c₂ -> Disjoint (N_base c₁) (N_base c₂)) /\
               (∀ c, c ∉ R -> N_base c = ∅) /\
               (∀ c ∈ R, ∀ x ∈ A c, ∃ z ∈ N_base c, x ∈ z) :=
           fun fa fb ia ma ib mb d12 => by
             obtain ⟨fu, iu, mu, d01, d02⟩ :=
               hall_three_seq_last (Ca.erase c_bad) Cb (Cu.erase c_bad)
                 (fun c h1 h2 h0 => h012_ab c (mme h0) (mme h1) h2)
                 fa fb (fun c => U u c \ {a, b}) hUu_big
             exact mk_1 a b Ca Cb h_eq c_bad hcb_u hcb_nb ha_nScb fu fa fb
               iu (fun c => (msdp (mu c)).1) (fun c h => (msdp (mu c)).2 (h ▸ mis _ _))
               ia (fun c => (msdp (ma c)).1) (fun c h => (msdp (ma c)).2 (h ▸ mss _))
               ib mb (fun c h0 h1 => (d01 c h1 h0).symm)
               (fun c h0 h2 => absurd (minr ⟨mme h0, h2⟩) (by rw [hub_emp]; exact nme _))
               d12 (fun c0 _ ⟨h, _⟩ => (msdp (mu c0)).2 (h ▸ mim (mss _)))
         by_cases hcb_a : c_bad ∈ Ca
         · obtain ⟨fa, fb, ia, ma, ib, mb, d12⟩ :=
             hall_two_general (Ca.erase c_bad) Cb (fun c => U a c \ {u}) (U b)
               (fun c hc => hcard_sub1 ha_av2 u c (mme hc))
               (fun ca ha cb hb hne => by have := hpair_sub1 a u ca cb (hCaR (mme ha)) (hCaR (mme hb)) hne; rw [ceom hcb_a]; omega)
               (fun c hc => by have := hU_card2 hb_av2 c hc; omega)
               (fun ca ha cb hb hne => by have := hU_pair b ca cb (hCbR ha) (hCbR hb) hne; omega)
               (fun c hc ⟨hEq, h1⟩ => by have := hU_card2 hb_av2 c (minp hc).2; rw [hEq] at h1; omega)
           exact hfinish_cb fa fb ia ma ib mb d12
         ·
           have hCa_eq : Ca.erase c_bad = Ca := eenm hcb_a
           by_cases hsa2 : Ca.card + 2 <= e.d2 a - 4
           · obtain ⟨fa, fb, ia, ma, ib, mb, d12⟩ :=
               hall_two_general (Ca.erase c_bad) Cb (fun c => U a c \ {u}) (U b)
                 (fun c hc => hcard_sub1 ha_av2 u c (mme hc))
                 (fun ca ha cb hb hne => by have := hpair_sub1 a u ca cb (hCaR (mme ha)) (hCaR (mme hb)) hne; rw [hCa_eq]; omega)
                 (fun c hc => by have := hU_card2 hb_av2 c hc; omega)
                 (fun ca ha cb hb hne => by have := hU_pair b ca cb (hCbR ha) (hCbR hb) hne; omega)
                 (fun c hc ⟨hEq, h1⟩ => by have := hU_card2 hb_av2 c (minp hc).2; rw [hEq] at h1; omega)
             exact hfinish_cb fa fb ia ma ib mb d12
           · by_cases hsb2 : Cb.card + 2 <= e.d2 b - 4
             · obtain ⟨fa, fb, ia, ma, ib, mb, d12⟩ :=
                 hall_two_vertex_match_slack2 (Ca.erase c_bad) Cb (fun c => U a c \ {u}) (U b)
                   (fun c hc => hcard_sub1 ha_av2 u c (mme hc))
                   (fun ca ha cb hb hne => by have := hpair_sub1 a u ca cb (hCaR (mme ha)) (hCaR (mme hb)) hne; rw [hCa_eq]; omega)
                   (fun c hc => by have := hU_card2 hb_av2 c hc; omega)
                   (fun c hc => hU_card2 hb_av2 c (minp hc).2)
                   (fun ca ha cb hb hne => by have := hU_pair b ca cb (hCbR ha) (hCbR hb) hne; omega)
               exact hfinish_cb fa fb ia ma ib mb d12
             ·
               have hda9 : e.d2 a = 9 /\ e.d2 b = 9 := by
                 rcases hT_ge2_or_9 with ⟨_, hdp9, hdq9, _⟩ | h2
                 · rcases h_eq with ⟨rfl, rfl, _, _⟩ | ⟨rfl, rfl, _, _⟩; exact ⟨hdp9, hdq9⟩; exact ⟨hdq9, hdp9⟩
                 · have ha_nT : a ∉ T := fun h => hsa2 (by split_ifs at hfa_deg <;> omega)
                   have hb_nT : b ∉ T := fun h => hsb2 (by split_ifs at hfb_deg <;> omega)
                   rcases h_eq with ⟨rfl, rfl, _, _⟩ | ⟨rfl, rfl, _, _⟩
                   · rcases h2 with ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩ <;> [exact absurd h ha_nT; exact absurd h hb_nT; exact absurd h ha_nT]
                   · rcases h2 with ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩ <;> [exact absurd h hb_nT; exact absurd h ha_nT; exact absurd h hb_nT]
               have hCa4 : Ca.card = 4 := by split_ifs at hfa_deg <;> omega
               have hCb4 : Cb.card = 4 := by split_ifs at hfb_deg <;> omega
               by_cases hsub : Cb ⊆ Ca
               · have hEqC : Cb = Ca := eoscl hsub (by omega)
                 obtain ⟨fa', fb', ia, ma, ib, mb, d12⟩ :=
                   hall_two_eq4_slack01 Ca hCa4 (fun c => U a c \ {u}) (U b)
                     (fun c hc => hcard_sub1 ha_av2 u c hc)
                     (fun ca ha cb hb hne => by have := hpair_sub1 a u ca cb (hCaR ha) (hCaR hb) hne; omega)
                     (fun c hc => hU_card2 hb_av2 c (hEqC.symm ▸ hc))
                     (fun ca ha cb hb hne => by have := hU_pair b ca cb (hCbR (hEqC.symm ▸ ha)) (hCbR (hEqC.symm ▸ hb)) hne; omega)
                 refine hfinish_cb (fun c => fa' ⟨c.1, mme c.2⟩) (fun c => fb' ⟨c.1, hEqC ▸ c.2⟩)
                   (fun x y h => Subtype.ext (congrArg (fun z : ↑Ca => z.1) (ia h)))
                   (fun c => ma ⟨c.1, mme c.2⟩)
                   (fun x y h => Subtype.ext (congrArg (fun z : ↑Ca => z.1) (ib h)))
                   (fun c => mb ⟨c.1, hEqC ▸ c.2⟩)
                   (fun c h1 h2 => d12 ⟨c, mme h1⟩)
               · have hnot : ∃ c_out ∈ Cb, c_out ∉ Ca.erase c_bad := by
                   rw [hCa_eq]; by_contra hall; push Not at hall; exact hsub hall
                 obtain ⟨fa, fb, ia, ma, ib, mb, d12⟩ :=
                   hall_two_slack01_not_sub (Ca.erase c_bad) Cb hCb2 hnot (fun c => U a c \ {u}) (U b)
                     (fun c hc => hcard_sub1 ha_av2 u c (mme hc))
                     (fun ca ha cb hb hne => by have := hpair_sub1 a u ca cb (hCaR (mme ha)) (hCaR (mme hb)) hne; rw [hCa_eq]; omega)
                     (fun c hc => by have := hU_card2 hb_av2 c hc; omega)
                     (fun c hc => hU_card2 hb_av2 c (minp hc).2)
                     (fun ca ha cb hb hne => by have := hU_pair b ca cb (hCbR ha) (hCbR hb) hne; omega)
                 exact hfinish_cb fa fb ia ma ib mb d12
       ·
         push Not at hbad
         have hUu_1 : ∀ c ∈ Cu, 1 <= (U u c \ {a, b}).card := fun c hc => by
           have h2 := hU_card2 hu_av2 c hc
           by_contra hlt
           have hemp : U u c \ {a, b} = ∅ := card_eq_zero.mp (by omega)
           exact hbad c hc (eoscl (sdiff_eq_empty_iff_subset.mp hemp) (by rw [cpair hab_ne']; exact h2))
         by_cases h211 : Cu.card + 2 = e.d2 u - 4 /\ ¬ (Ca.card + 2 <= e.d2 a - 4) /\ ¬ (Cb.card + 2 <= e.d2 b - 4)
         ·
           obtain ⟨_, hsa1_eq, hsb1_eq⟩ := h211
           have ha_nT : a ∉ T := fun h => hsa1_eq (by split_ifs at hfa_deg <;> omega)
           have hb_nT : b ∉ T := fun h => hsb1_eq (by split_ifs at hfb_deg <;> omega)
           have ha_nA : a ∉ A cL := fun h => hsa1_eq (by split_ifs at hfa_deg <;> omega)
           have hb_nA : b ∉ A cL := fun h => hsb1_eq (by split_ifs at hfb_deg <;> omega)
           have ⟨hdu9, hda9, hdb9, huT⟩ : e.d2 u = 9 /\ e.d2 a = 9 /\ e.d2 b = 9 /\ u ∈ T := by
             rcases hT_ge2_or_9 with ⟨h1, h2, h3, h4⟩ | h2
             · have huT : u ∈ T := by
                 rcases h4 with h | h | h; exact h
                 · rcases h_eq with ⟨rfl, _, _, _⟩ | ⟨_, rfl, _, _⟩; exact absurd h ha_nT; exact absurd h hb_nT
                 · rcases h_eq with ⟨_, rfl, _, _⟩ | ⟨rfl, _, _, _⟩; exact absurd h hb_nT; exact absurd h ha_nT
               rcases h_eq with ⟨rfl, rfl, _, _⟩ | ⟨rfl, rfl, _, _⟩; exact ⟨h1, h2, h3, huT⟩; exact ⟨h1, h3, h2, huT⟩
             · rcases h_eq with ⟨rfl, rfl, _, _⟩ | ⟨rfl, rfl, _, _⟩
               · rcases h2 with ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩ <;> [exact absurd h ha_nT; exact absurd h hb_nT; exact absurd h ha_nT]
               · rcases h2 with ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩ <;> [exact absurd h hb_nT; exact absurd h ha_nT; exact absurd h hb_nT]
           have hu_nA : u ∉ A cL := fun h => by rw [if_pos h, if_pos huT] at hfu_deg; omega
           obtain ⟨c_ua, hcua_in⟩ := hua_ne
           have hcua_u := (minp hcua_in).1; have hcua_a := (minp hcua_in).2
           have hcua_nb : c_ua ∉ Cb := h012_ab c_ua hcua_u hcua_a
           by_cases huSL : u ∈ e.S cL
           ·
             have ha_nSL : a ∉ e.S cL := fun h => branchB_no_edge_in_ScL e hcLw (by rcases h_eq with ⟨rfl, _, _, _⟩ | ⟨rfl, _, _, _⟩; exact hup; exact huq) huSL h hLua
             have hb_nSL : b ∉ e.S cL := fun h => branchB_no_edge_in_ScL e hcLw (by rcases h_eq with ⟨_, rfl, _, _⟩ | ⟨_, rfl, _, _⟩; exact huq; exact hup) huSL h hLub
             obtain ⟨fu, fa, fb, iu, mu, ia, ma, ib, mb, d01, d02, d12⟩ :=
               hall_three_seq3 (Cu.erase c_ua) (Ca.erase c_ua) Cb
                 (fun c h0 h1 h2 => h012_ab c (mme h0) (mme h1) h2)
                 (fun c => U u c \ {a, b}) (fun c => U a c \ {u}) (U b)
                 (fun c hc => hUu_1 c (mme hc))
                 (fun ca ha cb hb hne => by have := hUu_pair ca (mme ha) cb (mme hb) hne; rw [ceom hcua_u]; omega)
                 (fun c hc => by
                   have hsup := hfa_sup ha_nSL ha_nA c (mme hc)
                   have hcard : (U a c).card = e.avail a c := card_N2_sdiff_eq_avail e.L e.hlin a (e.S c) (haS c (mme hc))
                   have := csdi (U a c) {u}
                   have := clc (inter_subset_right : U a c ∩ {u} ⊆ {u}); rw [csing] at this
                   rw [ceom hcua_a]; split_ifs at hfa_deg <;> omega)
                 (fun c hc => by
                   have hsup := hfb_sup hb_nSL hb_nA c hc
                   have hcard : (U b c).card = e.avail b c := card_N2_sdiff_eq_avail e.L e.hlin b (e.S c)
                     (not_mem_S_of_avail_pos e.L (e.S c) b (show 1 <= e.avail b c by have := hb_av2 c hc; omega))
                   split_ifs at hfb_deg <;> omega)
             exact mk_1 a b Ca Cb h_eq c_ua hcua_u hcua_nb (haS c_ua hcua_a) fu fa fb
               iu (fun c => (msdp (mu c)).1) (fun c h => (msdp (mu c)).2 (h ▸ mis _ _))
               ia (fun c => (msdp (ma c)).1) (fun c h => (msdp (ma c)).2 (h ▸ mss _))
               ib mb d01
               (fun c h0 h2 => absurd (minr ⟨mme h0, h2⟩) (by rw [hub_emp]; exact nme _))
               d12 (fun c0 _ ⟨h, _⟩ => (msdp (mu c0)).2 (h ▸ mim (mss _)))
           ·
             obtain ⟨fa, fb, ia, ma, ib, mb, d12⟩ :=
               hall_two_general (Ca.erase c_ua) Cb (fun c => U a c \ {u}) (U b)
                 (fun c hc => hcard_sub1 ha_av2 u c (mme hc))
                 (fun ca ha cb hb hne => by have := hpair_sub1 a u ca cb (hCaR (mme ha)) (hCaR (mme hb)) hne; rw [ceom hcua_a]; omega)
                 (fun c hc => by have := hU_card2 hb_av2 c hc; omega)
                 (fun ca ha cb hb hne => by have := hU_pair b ca cb (hCbR ha) (hCbR hb) hne; omega)
                 (fun c hc ⟨hEq, h1⟩ => by have := hU_card2 hb_av2 c (minp hc).2; rw [hEq] at h1; omega)
             obtain ⟨fu, iu, mu, d01, _⟩ :=
               hall_three_seq_last (Ca.erase c_ua) Cb (Cu.erase c_ua)
                 (fun c h1 h2 h0 => h012_ab c (mme h0) (mme h1) h2)
                 fa fb (fun c => U u c \ {a, b})
                 (fun c hc => by
                   have hsup := hfu_sup huSL hu_nA c (mme hc)
                   have hcard : (U u c).card = e.avail u c := card_N2_sdiff_eq_avail e.L e.hlin u (e.S c) (huS c (mme hc))
                   have := csdi (U u c) ({a, b} : (Finset (Fin 13)))
                   have := clc (inter_subset_right : U u c ∩ ({a, b} : (Finset (Fin 13))) ⊆ ({a, b} : (Finset (Fin 13)))); rw [cpair hab_ne'] at this
                   rw [ceom hcua_u]; rw [if_neg hu_nA, if_pos huT] at hfu_deg; omega)
             exact mk_1 a b Ca Cb h_eq c_ua hcua_u hcua_nb (haS c_ua hcua_a) fu fa fb
               iu (fun c => (msdp (mu c)).1) (fun c h => (msdp (mu c)).2 (h ▸ mis _ _))
               ia (fun c => (msdp (ma c)).1) (fun c h => (msdp (ma c)).2 (h ▸ mss _))
               ib mb (fun c h0 h1 => (d01 c h1 h0).symm)
               (fun c h0 h2 => absurd (minr ⟨mme h0, h2⟩) (by rw [hub_emp]; exact nme _))
               d12 (fun c0 _ ⟨h, _⟩ => (msdp (mu c0)).2 (h ▸ mim (mss _)))
         ·
           have hsl_or : Cu.card + 3 <= e.d2 u - 4 \/ Ca.card + 2 <= e.d2 a - 4 \/ Cb.card + 2 <= e.d2 b - 4 := by omega
           have hpick : ∃ c_ua ∈ Cu ∩ Ca, ∀ c ∈ (Cu.erase c_ua) ∩ (Ca.erase c_ua),
               2 <= (U u c \ {a, b}).card \/ 2 <= (U a c \ {u}).card := by
             by_cases h8a : 8 <= e.d2 a
             · by_cases hs : ∃ c0 ∈ Cu ∩ Ca, (U a c0 \ {u}).card <= 1
               · obtain ⟨c0, hc0, hlt⟩ := hs
                 refine ⟨c0, hc0, fun c hc => Or.inr ?_⟩
                 have hne : c0 ≠ c := (memp (minp hc).1).1.symm
                 have hu := hpair_sub1 a u c0 c (hCaR (minp hc0).2) (hCaR (mme (minp hc).2)) hne
                 have := cul (U a c0 \ {u}) (U a c \ {u}); omega
               · push Not at hs; obtain ⟨c0, hc0⟩ := hua_ne
                 exact ⟨c0, hc0, fun c hc => Or.inr (hs c (minr ⟨mme (minp hc).1, mme (minp hc).2⟩))⟩
             ·
               have hda7' : e.d2 a = 7 := by omega
               have hCa_eq2 : Ca.card = 2 := by split_ifs at hfa_deg <;> omega
               have hlt2 : (Cu ∩ Ca).card <= 1 := by
                 by_contra hge2
                 have hsub : Ca ⊆ Cu := by
                   have hEq : Cu ∩ Ca = Ca := eoscl inter_subset_right (by omega)
                   rw [← hEq]; exact inter_subset_left
                 obtain ⟨x, hx⟩ := hab_ne
                 exact nme x (hub_emp ▸ minr ⟨hsub (minp hx).1, (minp hx).2⟩)
               obtain ⟨c0, hc0⟩ := hua_ne
               refine ⟨c0, hc0, fun c hc => False.elim ?_⟩
               have hsub : ({c0, c} : Finset (Fin 7)) ⊆ Cu ∩ Ca :=
                 isub hc0 (ssir (minr ⟨mme (minp hc).1, mme (minp hc).2⟩))
               have hne : c0 ≠ c := (memp (minp hc).1).1.symm
               have := clc hsub; rw [cpair hne] at this; omega
           obtain ⟨c_ua, hcua_in, hno_sh1⟩ := hpick
           have hcua_u := (minp hcua_in).1; have hcua_a := (minp hcua_in).2
           have hcua_nb : c_ua ∉ Cb := h012_ab c_ua hcua_u hcua_a
           have htri : ∃ (fu : ↑(Cu.erase c_ua) -> Fin 13) (fa : ↑(Ca.erase c_ua) -> Fin 13) (fb : ↑Cb -> Fin 13),
               Function.Injective fu /\ (∀ c, fu c ∈ U u c.1 \ {a, b}) /\
               Function.Injective fa /\ (∀ c, fa c ∈ U a c.1 \ {u}) /\
               Function.Injective fb /\ (∀ c, fb c ∈ U b c.1) /\
               (∀ (c : Fin 7) (h0 : c ∈ Cu.erase c_ua) (h1 : c ∈ Ca.erase c_ua), fu ⟨c, h0⟩ ≠ fa ⟨c, h1⟩) /\
               (∀ (c : Fin 7) (h1 : c ∈ Ca.erase c_ua) (h2 : c ∈ Cb), fa ⟨c, h1⟩ ≠ fb ⟨c, h2⟩) := by
             rcases hsl_or with hsu3 | hsa2 | hsb2
             · obtain ⟨fa, fb, fu, i1, m1, i2, m2, i3, m3, d12, d13, _⟩ :=
                 hall_three_general (Ca.erase c_ua) Cb (Cu.erase c_ua)
                   (fun c h1 h2 h0 => h012_ab c (mme h0) (mme h1) h2)
                   (fun c => U a c \ {u}) (U b) (fun c => U u c \ {a, b})
                   (fun c hc => hcard_sub1 ha_av2 u c (mme hc))
                   (fun ca ha cb hb hne => by have := hpair_sub1 a u ca cb (hCaR (mme ha)) (hCaR (mme hb)) hne; rw [ceom hcua_a]; omega)
                   (fun c hc => by have := hU_card2 hb_av2 c hc; omega)
                   (fun ca ha cb hb hne => by have := hU_pair b ca cb (hCbR ha) (hCbR hb) hne; omega)
                   (fun c hc => hUu_1 c (mme hc))
                   (fun ca ha cb hb hne => by have := hUu_pair ca (mme ha) cb (mme hb) hne; rw [ceom hcua_u]; omega)
                   (fun c hc ⟨hEq, h1⟩ => by have := hU_card2 hb_av2 c (minp hc).2; rw [hEq] at h1; omega)
                   (fun c hc ⟨hEq, h1⟩ => by rcases hno_sh1 c (minr ⟨(minp hc).2, (minp hc).1⟩) with h | h; rw [hEq] at h1; omega; omega)
                   (fun c hc _ => absurd (minr ⟨mme (minp hc).2, (minp hc).1⟩) (by rw [hub_emp]; exact nme _))
                   (fun c hc _ => ⟨fun h => absurd (minr ⟨mme hc, h⟩) (by rw [hub_emp]; exact nme _),
                     fun _ => Or.inr fun k hk => hU_card2 hb_av2 k (minp hk).2⟩)
               exact ⟨fu, fa, fb, i3, m3, i1, m1, i2, m2, fun c h0 h1 => (d13 c h1 h0).symm, d12⟩
             · obtain ⟨fu, fb, fa, i1, m1, i2, m2, i3, m3, _, d13, d23⟩ :=
                 hall_three_general (Cu.erase c_ua) Cb (Ca.erase c_ua)
                   (fun c h0 h2 h1 => h012_ab c (mme h0) (mme h1) h2)
                   (fun c => U u c \ {a, b}) (U b) (fun c => U a c \ {u})
                   (fun c hc => hUu_1 c (mme hc))
                   (fun ca ha cb hb hne => by have := hUu_pair ca (mme ha) cb (mme hb) hne; rw [ceom hcua_u]; omega)
                   (fun c hc => by have := hU_card2 hb_av2 c hc; omega)
                   (fun ca ha cb hb hne => by have := hU_pair b ca cb (hCbR ha) (hCbR hb) hne; omega)
                   (fun c hc => hcard_sub1 ha_av2 u c (mme hc))
                   (fun ca ha cb hb hne => by have := hpair_sub1 a u ca cb (hCaR (mme ha)) (hCaR (mme hb)) hne; rw [ceom hcua_a]; omega)
                   (fun c hc _ => absurd (minr ⟨mme (minp hc).1, (minp hc).2⟩) (by rw [hub_emp]; exact nme _))
                   (fun c hc ⟨hEq, h1⟩ => by rcases hno_sh1 c hc with h | h; omega; rw [hEq] at h1; omega)
                   (fun c hc ⟨_, h1⟩ => by have := hU_card2 hb_av2 c (minp hc).1; omega)
                   (fun _ _ _ => ⟨fun _ => Or.inr fun k hk => absurd (minr ⟨mme (minp hk).1, (minp hk).2⟩) (by rw [hub_emp]; exact nme _),
                     fun _ => Or.inr fun k hk => hU_card2 hb_av2 k (minp hk).2⟩)
               exact ⟨fu, fa, fb, i1, m1, i3, m3, i2, m2, d13, fun c h1 h2 => (d23 c h2 h1).symm⟩
             · obtain ⟨fu, fa, fb, i1, m1, i2, m2, i3, m3, d12, _, d23⟩ :=
                 hall_three_general (Cu.erase c_ua) (Ca.erase c_ua) Cb
                   (fun c h0 h1 h2 => h012_ab c (mme h0) (mme h1) h2)
                   (fun c => U u c \ {a, b}) (fun c => U a c \ {u}) (U b)
                   (fun c hc => hUu_1 c (mme hc))
                   (fun ca ha cb hb hne => by have := hUu_pair ca (mme ha) cb (mme hb) hne; rw [ceom hcua_u]; omega)
                   (fun c hc => hcard_sub1 ha_av2 u c (mme hc))
                   (fun ca ha cb hb hne => by have := hpair_sub1 a u ca cb (hCaR (mme ha)) (hCaR (mme hb)) hne; rw [ceom hcua_a]; omega)
                   (fun c hc => by have := hU_card2 hb_av2 c hc; omega)
                   (fun ca ha cb hb hne => by have := hU_pair b ca cb (hCbR ha) (hCbR hb) hne; omega)
                   (fun c hc ⟨hEq, h1⟩ => by rcases hno_sh1 c hc with h | h; omega; rw [hEq] at h1; omega)
                   (fun c hc _ => absurd (minr ⟨mme (minp hc).1, (minp hc).2⟩) (by rw [hub_emp]; exact nme _))
                   (fun c hc ⟨hEq, h1⟩ => by have := hU_card2 hb_av2 c (minp hc).2; rw [hEq] at h1; omega)
                   (fun c hc h1 => by have := hU_card2 hb_av2 c hc; omega)
               exact ⟨fu, fa, fb, i1, m1, i2, m2, i3, m3, d12, d23⟩
           obtain ⟨fu, fa, fb, iu, mu, ia, ma, ib, mb, d01, d12⟩ := htri
           exact mk_1 a b Ca Cb h_eq c_ua hcua_u hcua_nb (haS c_ua hcua_a) fu fa fb
             iu (fun c => (msdp (mu c)).1) (fun c h => (msdp (mu c)).2 (h ▸ mis _ _))
             ia (fun c => (msdp (ma c)).1) (fun c h => (msdp (ma c)).2 (h ▸ mss _))
             ib mb d01
             (fun c h0 h2 => absurd (minr ⟨mme h0, h2⟩) (by rw [hub_emp]; exact nme _))
             d12 (fun c0 _ ⟨h, _⟩ => (msdp (mu c0)).2 (h ▸ mim (mss _)))
     ·
       have hu_nT : u ∉ T := fun h => hsu2 (by split_ifs at hfu_deg <;> omega)
       have hu_nA : u ∉ A cL := fun h => hsu2 (by split_ifs at hfu_deg <;> omega)
       have hsb2_and : Cb.card + 2 <= e.d2 b - 4 /\ (Ca.card + 2 <= e.d2 a - 4 \/ (Cb.card + 3 <= e.d2 b - 4 /\ e.d2 u = 9)) := by
         rcases hT_ge2_or_9 with ⟨hdu9, hdp9, hdq9, hT_or⟩ | h2
         · have hdb9 : e.d2 b = 9 := by rcases h_eq with ⟨_, rfl, _, _⟩ | ⟨_, rfl, _, _⟩; exact hdq9; exact hdp9
           have hbT : b ∈ T := by
             by_contra hbnT
             have hCu4 : Cu.card = 4 := by rw [if_neg hu_nA, if_neg hu_nT, hdu9] at hfu_deg; omega
             have hCb3 : 3 <= Cb.card := by rw [if_neg hbnT, hdb9] at hfb_deg; split_ifs at hfb_deg <;> omega
             have hR6 : R.card = 6 := by rw [ceom (mem_univ cL), cuniv, cfin]
             have hle6 : (Cu ∪ Cb).card <= 6 := (clc (usub (fsub _ _) hCbR)).trans hR6.le
             rw [cuod (disjoint_iff_inter_eq_empty.mpr hub_emp)] at hle6; omega
           have hsb2 : Cb.card + 2 <= e.d2 b - 4 := by rw [if_pos hbT] at hfb_deg; split_ifs at hfb_deg <;> omega
           refine ⟨hsb2, ?_⟩
           by_cases hsa2 : Ca.card + 2 <= e.d2 a - 4; exact Or.inl hsa2
           right; refine ⟨?_, hdu9⟩
           have hCu4 : Cu.card = 4 := by rw [if_neg hu_nA, if_neg hu_nT, hdu9] at hfu_deg; omega
           have hR6 : R.card = 6 := by rw [ceom (mem_univ cL), cuniv, cfin]
           have hle6 : (Cu ∪ Cb).card <= 6 := (clc (usub (fsub _ _) hCbR)).trans hR6.le
           rw [cuod (disjoint_iff_inter_eq_empty.mpr hub_emp)] at hle6; omega
         · have habT : a ∈ T /\ b ∈ T := by
             rcases h_eq with ⟨rfl, rfl, _, _⟩ | ⟨rfl, rfl, _, _⟩
             · rcases h2 with ⟨h, _⟩ | ⟨h, _⟩ | h; exact absurd h hu_nT; exact absurd h hu_nT; exact h
             · rcases h2 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h1, h2⟩; exact absurd h hu_nT; exact absurd h hu_nT; exact ⟨h2, h1⟩
           refine ⟨by rw [if_pos habT.2] at hfb_deg; split_ifs at hfb_deg <;> omega,
             Or.inl (by rw [if_pos habT.1] at hfa_deg; split_ifs at hfa_deg <;> omega)⟩
       by_cases hsh1 : ∃ c0 ∈ Ca ∩ Cb, U a c0 \ {u} = U b c0 \ {u} /\ (U a c0 \ {u}).card = 1
       · obtain ⟨c0, hc0_in, hEq1, hcard1⟩ := hsh1
         obtain ⟨w0, hw0_a⟩ := ce1p hcard1
         have hw0_b : U b c0 \ {u} = {w0} := hEq1.symm.trans hw0_a
         have hc0a := (minp hc0_in).1; have hc0b := (minp hc0_in).2
         have hu_Ua0 : u ∈ U a c0 := by
           by_contra hnu; have h2 := hU_card2 ha_av2 c0 hc0a
           rw [sdiff_singleton_eq_erase, eenm hnu] at hw0_a; rw [hw0_a, csing] at h2; omega
         have hu_Ub0 : u ∈ U b c0 := by
           by_contra hnu; have h2 := hU_card2 hb_av2 c0 hc0b
           rw [sdiff_singleton_eq_erase, eenm hnu] at hw0_b; rw [hw0_b, csing] at h2; omega
         have hUa0 : U a c0 = {u, w0} := by
           ext x; simp only [mem_insert, mem_singleton]
           by_cases hxu : x = u; rw [hxu]; exact ⟨fun _ => Or.inl rfl, fun _ => hu_Ua0⟩
           constructor
           · intro hx; exact Or.inr (msmp (hw0_a ▸ msdr ⟨hx, fun h => hxu (msmp h)⟩))
           · rintro (hx1 | hx2); rw [hx1]; exact hu_Ua0; rw [hx2]; exact (msdp (hw0_a ▸ mss w0)).1
         have hUb0 : U b c0 = {u, w0} := by
           ext x; simp only [mem_insert, mem_singleton]
           by_cases hxu : x = u; rw [hxu]; exact ⟨fun _ => Or.inl rfl, fun _ => hu_Ub0⟩
           constructor
           · intro hx; exact Or.inr (msmp (hw0_b ▸ msdr ⟨hx, fun h => hxu (msmp h)⟩))
           · rintro (hx1 | hx2); rw [hx1]; exact hu_Ub0; rw [hx2]; exact (msdp (hw0_b ▸ mss w0)).1
         rcases h_eq with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
         · exact deg2_main_E2_shared_sing e hcLw hrest T hTP hsT hT_spec A hAsub hAcap hAdeg hAphi hup huq hpq hPeq
             hu_ge2 hp_ge2 hq_ge2 hu_av2 hp_av2 hq_av2 hLup hLuq hnpq hc0a hc0b hUa0 hUb0 hua_ne (Or.inl hsb2_and.1)
         · exact deg2_main_E2_shared_sing e hcLw hrest T hTP hsT hT_spec A hAsub hAcap hAdeg hAphi huq hup hpq.symm
             (by rw [hPeq]; ext x; simp only [mem_insert, mem_singleton]; exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl | rfl <;> simp⟩)
             hu_ge2 hq_ge2 hp_ge2 hu_av2 hq_av2 hp_av2 hLuq hLup (by rw [pair_comm]; exact hnpq) hc0a hc0b hUa0 hUb0 hua_ne (Or.inl hsb2_and.1)
       ·
         push Not at hsh1
         rcases hsb2_and.2 with hsa2 | ⟨hsb3, hdu9⟩
         ·
           have h8a : 8 <= e.d2 a := by omega
           have hpick : ∃ c_ua ∈ Cu ∩ Ca, ∀ c ∈ (Cu.erase c_ua) ∩ (Ca.erase c_ua), 2 <= (U a c \ {u}).card := by
             by_cases hs : ∃ c0 ∈ Cu ∩ Ca, (U a c0 \ {u}).card <= 1
             · obtain ⟨c0, hc0, hlt⟩ := hs
               refine ⟨c0, hc0, fun c hc => ?_⟩
               have hne : c0 ≠ c := (memp (minp hc).1).1.symm
               have hu := hpair_sub1 a u c0 c (hCaR (minp hc0).2) (hCaR (mme (minp hc).2)) hne
               have := cul (U a c0 \ {u}) (U a c \ {u}); omega
             · push Not at hs; obtain ⟨c0, hc0⟩ := hua_ne
               exact ⟨c0, hc0, fun c hc => hs c (minr ⟨mme (minp hc).1, mme (minp hc).2⟩)⟩
           obtain ⟨c_ua, hcua_in, hUa_ge2⟩ := hpick
           have hcua_u := (minp hcua_in).1; have hcua_a := (minp hcua_in).2
           have hcua_nb : c_ua ∉ Cb := h012_ab c_ua hcua_u hcua_a
           obtain ⟨fu, fb, fa, iu, mu, ib, mb, ia, ma, _, d02, d12⟩ :=
             hall_three_general (Cu.erase c_ua) Cb (Ca.erase c_ua)
               (fun c h0 h2 h1 => h012_ab c (mme h0) (mme h1) h2)
               (fun c => U u c \ {a}) (fun c => U b c \ {u}) (fun c => U a c \ {u})
               (fun c hc => hcard_sub1 hu_av2 a c (mme hc))
               (fun ca ha cb hb hne => by have := hpair_sub1 u a ca cb (mfp (mme ha)).1 (mfp (mme hb)).1 hne; rw [ceom hcua_u]; omega)
               (fun c hc => hcard_sub1 hb_av2 u c hc)
               (fun ca ha cb hb hne => by have := hpair_sub1 b u ca cb (hCbR ha) (hCbR hb) hne; have := hsb2_and.1; omega)
               (fun c hc => hcard_sub1 ha_av2 u c (mme hc))
               (fun ca ha cb hb hne => by have := hpair_sub1 a u ca cb (hCaR (mme ha)) (hCaR (mme hb)) hne; rw [ceom hcua_a]; omega)
               (fun c hc _ => absurd (minr ⟨mme (minp hc).1, (minp hc).2⟩) (by rw [hub_emp]; exact nme _))
               (fun c hc ⟨hEq, h1⟩ => by have := hUa_ge2 c hc; rw [hEq] at h1; omega)
               (fun c hc ⟨hEq, h1⟩ => hsh1 c (minr ⟨mme (minp hc).2, (minp hc).1⟩) hEq.symm (by rw [← hEq]; exact h1))
               (fun _ _ _ => ⟨fun _ => Or.inr fun k hk => absurd (minr ⟨mme (minp hk).1, (minp hk).2⟩) (by rw [hub_emp]; exact nme _),
                 fun _ => Or.inr fun k hk => absurd (minr ⟨mme (minp hk).1, (minp hk).2⟩) (by rw [hub_emp]; exact nme _)⟩)
           exact mk_1 a b Ca Cb h_eq c_ua hcua_u hcua_nb (haS c_ua hcua_a) fu fa fb
             iu (fun c => (msdp (mu c)).1) (fun c h => (msdp (mu c)).2 (h ▸ mss _))
             ia (fun c => (msdp (ma c)).1) (fun c h => (msdp (ma c)).2 (h ▸ mss _))
             ib (fun c => (msdp (mb c)).1)
             d02
             (fun c h0 h2 => absurd (minr ⟨mme h0, h2⟩) (by rw [hub_emp]; exact nme _))
             (fun c h1 h2 => (d12 c h2 h1).symm)
             (fun _ c2 ⟨_, h⟩ => (msdp (mb c2)).2 (h ▸ mss _))
         ·
           have hpick : ∃ c_ua ∈ Cu ∩ Ca, ∀ c ∈ (Cu.erase c_ua) ∩ (Ca.erase c_ua), 2 <= (U u c \ {a}).card := by
             by_cases hs : ∃ c0 ∈ Cu ∩ Ca, (U u c0 \ {a}).card <= 1
             · obtain ⟨c0, hc0, hlt⟩ := hs
               refine ⟨c0, hc0, fun c hc => ?_⟩
               have hne : c0 ≠ c := (memp (minp hc).1).1.symm
               have hu := hpair_sub1 u a c0 c (mfp (minp hc0).1).1 (mfp (mme (minp hc).1)).1 hne
               have := cul (U u c0 \ {a}) (U u c \ {a}); omega
             · push Not at hs; obtain ⟨c0, hc0⟩ := hua_ne
               exact ⟨c0, hc0, fun c hc => hs c (minr ⟨mme (minp hc).1, mme (minp hc).2⟩)⟩
           obtain ⟨c_ua, hcua_in, hUu_ge2⟩ := hpick
           have hcua_u := (minp hcua_in).1; have hcua_a := (minp hcua_in).2
           have hcua_nb : c_ua ∉ Cb := h012_ab c_ua hcua_u hcua_a
           obtain ⟨fu, fa, fb, iu, mu, ia, ma, ib, mb, d01, _, d12⟩ :=
             hall_three_general (Cu.erase c_ua) (Ca.erase c_ua) Cb
               (fun c h0 h1 h2 => h012_ab c (mme h0) (mme h1) h2)
               (fun c => U u c \ {a}) (fun c => U a c \ {u}) (fun c => U b c \ {u})
               (fun c hc => hcard_sub1 hu_av2 a c (mme hc))
               (fun ca ha cb hb hne => by have := hpair_sub1 u a ca cb (mfp (mme ha)).1 (mfp (mme hb)).1 hne; rw [ceom hcua_u]; omega)
               (fun c hc => hcard_sub1 ha_av2 u c (mme hc))
               (fun ca ha cb hb hne => by have := hpair_sub1 a u ca cb (hCaR (mme ha)) (hCaR (mme hb)) hne; rw [ceom hcua_a]; omega)
               (fun c hc => hcard_sub1 hb_av2 u c hc)
               (fun ca ha cb hb hne => by have := hpair_sub1 b u ca cb (hCbR ha) (hCbR hb) hne; omega)
               (fun c hc ⟨_, h1⟩ => by have := hUu_ge2 c hc; omega)
               (fun c hc _ => absurd (minr ⟨mme (minp hc).1, (minp hc).2⟩) (by rw [hub_emp]; exact nme _))
               (fun c hc ⟨hEq, h1⟩ => hsh1 c (minr ⟨mme (minp hc).1, (minp hc).2⟩) hEq h1)
               (fun c hc _ => ⟨fun _ => Or.inr fun k hk => hUu_ge2 k hk,
                 fun h0 => absurd (minr ⟨mme h0, hc⟩) (by rw [hub_emp]; exact nme _)⟩)
           exact mk_1 a b Ca Cb h_eq c_ua hcua_u hcua_nb (haS c_ua hcua_a) fu fa fb
             iu (fun c => (msdp (mu c)).1) (fun c h => (msdp (mu c)).2 (h ▸ mss _))
             ia (fun c => (msdp (ma c)).1) (fun c h => (msdp (ma c)).2 (h ▸ mss _))
             ib (fun c => (msdp (mb c)).1)
             d01
             (fun c h0 h2 => absurd (minr ⟨mme h0, h2⟩) (by rw [hub_emp]; exact nme _))
             d12
             (fun _ c2 ⟨_, h⟩ => (msdp (mb c2)).2 (h ▸ mss _))
 exact hE2_4 p q Cp Cq (Or.inl ⟨rfl, rfl, rfl, rfl⟩) hup_ne huq_emp hpq_ne
set_option maxHeartbeats 1200000 in
private lemma deg2_main_E2_case5 (e : P3Env)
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
   {u p q : Fin 13} (hup : u ≠ p) (huq : u ≠ q) (hpq : p ≠ q)
   (hPeq : e.P = {u, p, q})
   (hu_ge2 : 2 <= ((univ.erase cL).filter fun c => u ∈ A c).card)
   (hp_ge2 : 2 <= ((univ.erase cL).filter fun c => p ∈ A c).card)
   (hq_ge2 : 2 <= ((univ.erase cL).filter fun c => q ∈ A c).card)
   (hu_av2 : ∀ c ∈ (univ.erase cL).filter fun c => u ∈ A c, 2 <= e.avail u c)
   (hp_av2 : ∀ c ∈ (univ.erase cL).filter fun c => p ∈ A c, 2 <= e.avail p c)
   (hq_av2 : ∀ c ∈ (univ.erase cL).filter fun c => q ∈ A c, 2 <= e.avail q c)
   (hLup : ({u, p} : (Finset (Fin 13))) ∈ e.L) (hLuq : ({u, q} : (Finset (Fin 13))) ∈ e.L) (hnpq : ({p, q} : (Finset (Fin 13))) ∉ e.L)
   (hup_ne : (((univ.erase cL).filter fun c => u ∈ A c) ∩ ((univ.erase cL).filter fun c => p ∈ A c)).Nonempty)
   (huq_ne : (((univ.erase cL).filter fun c => u ∈ A c) ∩ ((univ.erase cL).filter fun c => q ∈ A c)).Nonempty) :
   ∃ N_base : Fin 7 -> Finset (Finset (Fin 13)),
     (∀ c, N_base c ⊆ e.L.filter fun z => z.card = 2) /\
     (∀ c, ∀ e₁ ∈ N_base c, ∀ e₂ ∈ N_base c, e₁ ≠ e₂ -> Disjoint e₁ e₂) /\
     (∀ c, ∀ z ∈ N_base c, Disjoint z (e.S c)) /\
     (∀ c₁ c₂, c₁ ≠ c₂ -> Disjoint (N_base c₁) (N_base c₂)) /\
     (∀ c, c ∉ (univ.erase cL) -> N_base c = ∅) /\
     (∀ c ∈ (univ.erase cL), ∀ x ∈ A c, ∃ z ∈ N_base c, x ∈ z) := by
 let R := (univ : Finset (Fin 7)).erase cL
 let Cu := R.filter fun c => u ∈ A c
 let Cp := R.filter fun c => p ∈ A c
 let Cq := R.filter fun c => q ∈ A c
 let N2 : Fin 13 -> (Finset (Fin 13)) := fun v => (e.L.filter fun z => z.card = 2 /\ v ∈ z).biUnion fun z => z.erase v
 let U : Fin 13 -> Fin 7 -> (Finset (Fin 13)) := fun v c => N2 v \ e.S c
 change 2 <= Cu.card at hu_ge2; change 2 <= Cp.card at hp_ge2; change 2 <= Cq.card at hq_ge2
 have huP : u ∈ e.P := hPeq ▸ mis _ _
 have hpP : p ∈ e.P := hPeq ▸ mim (mis _ _)
 have hqP : q ∈ e.P := hPeq ▸ mim (mim (mss _))
 have hP3 : e.P.card = 3 := by
   rw [hPeq, cinm (by simp only [mem_insert, mem_singleton, hup, huq, or_self, not_false_eq_true]), cpair hpq]
 have hdu7 : 7 <= e.d2 u := (mfp huP).2; have hdp7 : 7 <= e.d2 p := (mfp hpP).2; have hdq7 : 7 <= e.d2 q := (mfp hqP).2
 have ⟨hfu_deg, hfu_sup⟩ := branchB_vertex_facts e hcLw T A hAsub hAdeg hAphi huP
 have ⟨hfp_deg, hfp_sup⟩ := branchB_vertex_facts e hcLw T A hAsub hAdeg hAphi hpP
 have ⟨hfq_deg, hfq_sup⟩ := branchB_vertex_facts e hcLw T A hAsub hAdeg hAphi hqP
 change Cu.card + (if u ∈ A cL then 1 else 0) = (if u ∈ T then e.d2 u - 6 else e.d2 u - 5) at hfu_deg
 change Cp.card + (if p ∈ A cL then 1 else 0) = (if p ∈ T then e.d2 p - 6 else e.d2 p - 5) at hfp_deg
 change Cq.card + (if q ∈ A cL then 1 else 0) = (if q ∈ T then e.d2 q - 6 else e.d2 q - 5) at hfq_deg
 have hsu1 : Cu.card + 1 <= e.d2 u - 4 := by split_ifs at hfu_deg <;> omega
 have hsp1 : Cp.card + 1 <= e.d2 p - 4 := by split_ifs at hfp_deg <;> omega
 have hsq1 : Cq.card + 1 <= e.d2 q - 4 := by split_ifs at hfq_deg <;> omega
 have hRm2 : ∀ c ∈ R, e.m c = 2 := fun c hc => (hrest c (memp hc).1).1
 have hAcap2 : ∀ c ∈ R, (A c).card <= 2 := fun c hc => by have := hAcap c; rw [(hrest c (memp hc).1).2.2.2] at this; exact this
 have h012 : ∀ c, c ∈ Cu -> c ∈ Cp -> c ∉ Cq := fun c h0 h1 h2 => by
   have hsub : ({u, p, q} : (Finset (Fin 13))) ⊆ A c := isub (mfp h0).2 (isub (mfp h1).2 (ssir (mfp h2).2))
   have hc3 : ({u, p, q} : (Finset (Fin 13))).card = 3 := by
     rw [cinm (by simp only [mem_insert, mem_singleton, hup, huq, or_self, not_false_eq_true]), cpair hpq]
   have := clc hsub; have := hAcap2 c (mfp h0).1; omega
 have hU_card2 : ∀ {v : Fin 13} {Cv : Finset (Fin 7)}, (∀ c ∈ Cv, 2 <= e.avail v c) -> ∀ c ∈ Cv, 2 <= (U v c).card :=
   fun {v Cv} hv2 c hc => by
     rw [card_N2_sdiff_eq_avail e.L e.hlin v (e.S c) (not_mem_S_of_avail_pos e.L (e.S c) v (show 1 <= e.avail v c by have := hv2 c hc; omega))]
     exact hv2 c hc
 have hU_pair : ∀ v ca cb, ca ∈ R -> cb ∈ R -> ca ≠ cb -> e.d2 v - 4 <= (U v ca ∪ U v cb).card := fun v ca cb h1 h2 hne => by
   have h := p3_union_pair e v ca cb hne; rw [hRm2 ca h1, hRm2 cb h2] at h; exact h
 have hnotU : ∀ {a b : Fin 13}, ({a, b} : (Finset (Fin 13))) ∉ e.L -> ∀ c, b ∉ U a c :=
   fun hnL c hb => hnL (edge_of_N2 e.L e.hlin (msdp hb).1).1
 have huS : ∀ c ∈ Cu, u ∉ e.S c := fun c hc => not_mem_S_of_avail_pos e.L (e.S c) u (show 1 <= e.avail u c by have := hu_av2 c hc; omega)
 have hpS : ∀ c ∈ Cp, p ∉ e.S c := fun c hc => not_mem_S_of_avail_pos e.L (e.S c) p (show 1 <= e.avail p c by have := hp_av2 c hc; omega)
 have hqS : ∀ c ∈ Cq, q ∉ e.S c := fun c hc => not_mem_S_of_avail_pos e.L (e.S c) q (show 1 <= e.avail q c by have := hq_av2 c hc; omega)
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
 have hT_ge2_or_9 : (e.d2 u = 9 /\ e.d2 p = 9 /\ e.d2 q = 9 /\ (u ∈ T \/ p ∈ T \/ q ∈ T)) \/
     ((u ∈ T /\ p ∈ T) \/ (u ∈ T /\ q ∈ T) \/ (p ∈ T /\ q ∈ T)) := by
   rcases hT_spec with ⟨_, _, hall9⟩ | ⟨y2, hy2P, hsy2, hTeq, _, _⟩
   · left; refine ⟨hall9 hP3 u huP, hall9 hP3 p hpP, hall9 hP3 q hqP, ?_⟩
     have hsP : e.s ∈ ({u, p, q} : (Finset (Fin 13))) := hPeq ▸ hTP hsT
     rcases mimp hsP with h | h; exact Or.inl (h ▸ hsT)
     rcases mimp h with h' | h'; exact Or.inr (Or.inl (h' ▸ hsT)); exact Or.inr (Or.inr (msmp h' ▸ hsT))
   · right
     have hsP : e.s ∈ ({u, p, q} : (Finset (Fin 13))) := hPeq ▸ hTP hsT
     have hyP : y2 ∈ ({u, p, q} : (Finset (Fin 13))) := hPeq ▸ hy2P
     have hyT : y2 ∈ T := hTeq ▸ mim (mss _)
     rcases mimp hsP with h1 | h1 <;> rcases mimp hyP with h2 | h2
     · exact absurd (h1.trans h2.symm) hsy2
     · rcases mimp h2 with h2' | h2'
       · exact Or.inl ⟨h1 ▸ hsT, h2' ▸ hyT⟩
       · exact Or.inr (Or.inl ⟨h1 ▸ hsT, msmp h2' ▸ hyT⟩)
     · rcases mimp h1 with h1' | h1'
       · exact Or.inl ⟨h2 ▸ hyT, h1' ▸ hsT⟩
       · exact Or.inr (Or.inl ⟨h2 ▸ hyT, msmp h1' ▸ hsT⟩)
     · rcases mimp h1 with h1' | h1' <;> rcases mimp h2 with h2' | h2'
       · exact absurd (h1'.trans h2'.symm) hsy2
       · exact Or.inr (Or.inr ⟨h1' ▸ hsT, msmp h2' ▸ hyT⟩)
       · exact Or.inr (Or.inr ⟨h2' ▸ hyT, msmp h1' ▸ hsT⟩)
       · exact absurd ((msmp h1').trans (msmp h2').symm) hsy2
 have h8_of_T : ∀ v, v ∈ ({u, p, q} : (Finset (Fin 13))) -> v ∈ T -> 8 <= e.d2 v := fun v hv hvT => by
   rcases mimp hv with rfl | hv'
   · rw [if_pos hvT] at hfu_deg; split_ifs at hfu_deg <;> omega
   · rcases mimp hv' with rfl | hv''
     · rw [if_pos hvT] at hfp_deg; split_ifs at hfp_deg <;> omega
     · rw [msmp hv''] at hvT ⊢; rw [if_pos hvT] at hfq_deg; split_ifs at hfq_deg <;> omega
 change (Cu ∩ Cp).Nonempty at hup_ne; change (Cu ∩ Cq).Nonempty at huq_ne
 have mk_2 : ∀ (c_up c_uq : Fin 7) (hcup_u : c_up ∈ Cu) (hcup_nq : c_up ∉ Cq) (hp_nScup : p ∉ e.S c_up)
     (hcuq_u : c_uq ∈ Cu) (hcuq_np : c_uq ∉ Cp) (hq_nScuq : q ∉ e.S c_uq) (hne_pq : c_up ≠ c_uq)
     (fu : ↑((Cu.erase c_up).erase c_uq) -> Fin 13) (fp : ↑(Cp.erase c_up) -> Fin 13) (fq : ↑(Cq.erase c_uq) -> Fin 13),
     Function.Injective fu -> (∀ c, fu c ∈ U u c.1 \ {p, q}) ->
     Function.Injective fp -> (∀ c, fp c ∈ U p c.1 \ {u}) ->
     Function.Injective fq -> (∀ c, fq c ∈ U q c.1 \ {u}) ->
     (∀ (c : Fin 7) (h0 : c ∈ (Cu.erase c_up).erase c_uq) (h1 : c ∈ Cp.erase c_up), fu ⟨c, h0⟩ ≠ fp ⟨c, h1⟩) ->
     (∀ (c : Fin 7) (h0 : c ∈ (Cu.erase c_up).erase c_uq) (h2 : c ∈ Cq.erase c_uq), fu ⟨c, h0⟩ ≠ fq ⟨c, h2⟩) ->
     (∀ (c : Fin 7) (h1 : c ∈ Cp.erase c_up) (h2 : c ∈ Cq.erase c_uq), fp ⟨c, h1⟩ ≠ fq ⟨c, h2⟩) ->
     ∃ N_base : Fin 7 -> Finset (Finset (Fin 13)),
       (∀ c, N_base c ⊆ e.L.filter fun z => z.card = 2) /\
       (∀ c, ∀ e₁ ∈ N_base c, ∀ e₂ ∈ N_base c, e₁ ≠ e₂ -> Disjoint e₁ e₂) /\
       (∀ c, ∀ z ∈ N_base c, Disjoint z (e.S c)) /\
       (∀ c₁ c₂, c₁ ≠ c₂ -> Disjoint (N_base c₁) (N_base c₂)) /\
       (∀ c, c ∉ R -> N_base c = ∅) /\
       (∀ c ∈ R, ∀ x ∈ A c, ∃ z ∈ N_base c, x ∈ z) :=
   fun c_up c_uq hcup_u hcup_nq hp_nScup hcuq_u hcuq_np hq_nScuq hne_pq fu fp fq iu mu ip mp iq mq d01 d02 d12 => by
     have funp : ∀ c, fu c ≠ p := fun c h => (msdp (mu c)).2 (h ▸ mis _ _)
     have funq : ∀ c, fu c ≠ q := fun c h => (msdp (mu c)).2 (h ▸ mim (mss _))
     have fpnu : ∀ c, fp c ≠ u := fun c h => (msdp (mp c)).2 (h ▸ mss _)
     have fqnu : ∀ c, fq c ≠ u := fun c h => (msdp (mq c)).2 (h ▸ mss _)
     obtain ⟨Nb0, a1, a2, a3, a4, a5, hcu0, hcp0, hcq0, hemp0, hmem0⟩ :=
       mk_nb_three e R hup huq hpq ((Cu.erase c_up).erase c_uq) (Cp.erase c_up) (Cq.erase c_uq)
         (((esub _ _).trans (esub _ _)).trans (fsub _ _))
         ((esub _ _).trans (fsub _ _)) ((esub _ _).trans (fsub _ _))
         (fun c h0 h1 h2 => h012 c (mme (mme h0)) (mme h1) (mme h2))
         (fun c hc => huS c (mme (mme hc)))
         (fun c hc => hpS c (mme hc)) (fun c hc => hqS c (mme hc))
         fu iu (fun c => (msdp (mu c)).1)
         fp ip (fun c => (msdp (mp c)).1)
         fq iq (fun c => (msdp (mq c)).1)
         (fun c h0 h1 => ⟨d01 c h0 h1, funp ⟨c, h0⟩, fpnu ⟨c, h1⟩⟩)
         (fun c h0 h2 => ⟨d02 c h0 h2, funq ⟨c, h0⟩, fqnu ⟨c, h2⟩⟩)
         (fun c h1 h2 => ⟨d12 c h1 h2, fun h => hnotU hnpq c (h ▸ (msdp (mp ⟨c, h1⟩)).1),
           fun h => hnotU (by rw [pair_comm]; exact hnpq) c (h ▸ (msdp (mq ⟨c, h2⟩)).1)⟩)
         (fun c0 _ ⟨h, _⟩ => funp c0 h) (fun c0 _ ⟨h, _⟩ => funq c0 h)
         (fun c1 _ ⟨h, _⟩ => hnotU hnpq c1.1 (h ▸ (msdp (mp c1)).1))
     have hNb0_up : Nb0 c_up = ∅ := hemp0 c_up (fun h => (memp (mme h)).1 rfl) (nmer _ _) (fun h => hcup_nq (mme h))
     have hNb0_uq : Nb0 c_uq = ∅ := hemp0 c_uq (nmer _ _) (fun h => hcuq_np (mme h)) (nmer _ _)
     have hnu_up : ∀ c, ({u, p} : (Finset (Fin 13))) ∉ Nb0 c := fun c hm => by
       rcases hmem0 c {u, p} hm with ⟨hu', hEq⟩ | ⟨hp', hEq⟩ | ⟨hq', hEq⟩
       · have hp_in : p ∈ ({u, fu ⟨c, hu'⟩} : (Finset (Fin 13))) := hEq.symm ▸ mim (mss _)
         rcases mimp hp_in with h | h; exact hup h.symm; exact funp ⟨c, hu'⟩ (msmp h).symm
       · have hu_in : u ∈ ({p, fp ⟨c, hp'⟩} : (Finset (Fin 13))) := hEq.symm ▸ mis _ _
         rcases mimp hu_in with h | h; exact hup h; exact fpnu ⟨c, hp'⟩ (msmp h).symm
       · have hp_in : p ∈ ({q, fq ⟨c, hq'⟩} : (Finset (Fin 13))) := hEq.symm ▸ mim (mss _)
         rcases mimp hp_in with h | h; exact hpq h
         exact hnotU (by rw [pair_comm]; exact hnpq) c ((msmp h).symm ▸ (msdp (mq ⟨c, hq'⟩)).1)
     have hdj_up : Disjoint ({u, p} : (Finset (Fin 13))) (e.S c_up) := dlp fun x hx hxS => by
       rcases mimp hx with rfl | hx'; exact huS c_up hcup_u hxS; rw [msmp hx'] at hxS; exact hp_nScup hxS
     obtain ⟨Nb1, b1, b2, b3, b4, b5, hsub1, hm_up, hdef1⟩ :=
       add_edge_to_color e R Nb0 a1 a2 a3 a4 a5 (mfp hcup_u).1 hup hLup hdj_up
         (fun z hz => by rw [hNb0_up] at hz; exact absurd hz (nme _)) hnu_up
     have hnu_uq : ∀ c, ({u, q} : (Finset (Fin 13))) ∉ Nb1 c := fun c hm => by
       rw [hdef1 c] at hm
       have hm0 : ({u, q} : (Finset (Fin 13))) ∈ Nb0 c := by
         split_ifs at hm with hc
         · rcases mimp hm with hEq | h'
           · have hq_in : q ∈ ({u, p} : (Finset (Fin 13))) := hEq ▸ mim (mss _)
             rcases mimp hq_in with h | h; exact (huq h.symm).elim; exact (hpq (msmp h).symm).elim
           · exact h'
         · exact hm
       rcases hmem0 c {u, q} hm0 with ⟨hu', hEq⟩ | ⟨hp', hEq⟩ | ⟨hq', hEq⟩
       · have hq_in : q ∈ ({u, fu ⟨c, hu'⟩} : (Finset (Fin 13))) := hEq.symm ▸ mim (mss _)
         rcases mimp hq_in with h | h; exact huq h.symm; exact funq ⟨c, hu'⟩ (msmp h).symm
       · have hq_in : q ∈ ({p, fp ⟨c, hp'⟩} : (Finset (Fin 13))) := hEq.symm ▸ mim (mss _)
         rcases mimp hq_in with h | h; exact hpq h.symm
         exact hnotU hnpq c ((msmp h).symm ▸ (msdp (mp ⟨c, hp'⟩)).1)
       · have hu_in : u ∈ ({q, fq ⟨c, hq'⟩} : (Finset (Fin 13))) := hEq.symm ▸ mis _ _
         rcases mimp hu_in with h | h; exact huq h; exact fqnu ⟨c, hq'⟩ (msmp h).symm
     have hdj_uq : Disjoint ({u, q} : (Finset (Fin 13))) (e.S c_uq) := dlp fun x hx hxS => by
       rcases mimp hx with rfl | hx'; exact huS c_uq hcuq_u hxS; rw [msmp hx'] at hxS; exact hq_nScuq hxS
     obtain ⟨Nb2, c1', c2', c3', c4', c5', hsub2, hm_uq, _⟩ :=
       add_edge_to_color e R Nb1 b1 b2 b3 b4 b5 (mfp hcuq_u).1 huq hLuq hdj_uq
         (fun z hz => by rw [hdef1 c_uq, if_neg hne_pq.symm, hNb0_uq] at hz; exact absurd hz (nme _)) hnu_uq
     refine ⟨Nb2, c1', c2', c3', c4', c5', fun c hcR x hxA => ?_⟩
     have hxP : x ∈ ({u, p, q} : (Finset (Fin 13))) := hPeq ▸ hAsub c hxA
     rcases mimp hxP with hxu | hx'
     · rw [hxu] at hxA ⊢
       by_cases h1 : c = c_up; exact ⟨({u, p} : (Finset (Fin 13))), h1 ▸ hsub2 c_up hm_up, mis _ _⟩
       by_cases h2 : c = c_uq; exact ⟨({u, q} : (Finset (Fin 13))), h2 ▸ hm_uq, mis _ _⟩
       obtain ⟨z, hz, hxz⟩ := hcu0 c (memr ⟨h2, memr ⟨h1, mfr ⟨hcR, hxA⟩⟩⟩)
       exact ⟨z, hsub2 c (hsub1 c hz), hxz⟩
     · rcases mimp hx' with hxp | hx''
       · rw [hxp] at hxA ⊢
         by_cases h1 : c = c_up; exact ⟨({u, p} : (Finset (Fin 13))), h1 ▸ hsub2 c_up hm_up, mim (mss _)⟩
         obtain ⟨z, hz, hxz⟩ := hcp0 c (memr ⟨h1, mfr ⟨hcR, hxA⟩⟩)
         exact ⟨z, hsub2 c (hsub1 c hz), hxz⟩
       · rw [msmp hx''] at hxA ⊢
         by_cases h2 : c = c_uq; exact ⟨({u, q} : (Finset (Fin 13))), h2 ▸ hm_uq, mim (mss _)⟩
         obtain ⟨z, hz, hxz⟩ := hcq0 c (memr ⟨h2, mfr ⟨hcR, hxA⟩⟩)
         exact ⟨z, hsub2 c (hsub1 c hz), hxz⟩
 by_cases hsh1 : ∃ c0 ∈ Cp ∩ Cq, U p c0 \ {u} = U q c0 \ {u} /\ (U p c0 \ {u}).card = 1
 · obtain ⟨c0, hc0_in, hEq1, hcard1⟩ := hsh1
   obtain ⟨w0, hw0_p⟩ := ce1p hcard1
   have hw0_q : U q c0 \ {u} = {w0} := hEq1.symm.trans hw0_p
   have hc0p := (minp hc0_in).1; have hc0q := (minp hc0_in).2
   have hu_Up0 : u ∈ U p c0 := by
     by_contra hnu; have h2 := hU_card2 hp_av2 c0 hc0p
     rw [sdiff_singleton_eq_erase, eenm hnu] at hw0_p; rw [hw0_p, csing] at h2; omega
   have hu_Uq0 : u ∈ U q c0 := by
     by_contra hnu; have h2 := hU_card2 hq_av2 c0 hc0q
     rw [sdiff_singleton_eq_erase, eenm hnu] at hw0_q; rw [hw0_q, csing] at h2; omega
   have hUp0 : U p c0 = {u, w0} := by
     ext x; simp only [mem_insert, mem_singleton]
     by_cases hxu : x = u; rw [hxu]; exact ⟨fun _ => Or.inl rfl, fun _ => hu_Up0⟩
     constructor
     · intro hx; exact Or.inr (msmp (hw0_p ▸ msdr ⟨hx, fun h => hxu (msmp h)⟩))
     · rintro (hx1 | hx2); rw [hx1]; exact hu_Up0; rw [hx2]; exact (msdp (hw0_p ▸ mss w0)).1
   have hUq0 : U q c0 = {u, w0} := by
     ext x; simp only [mem_insert, mem_singleton]
     by_cases hxu : x = u; rw [hxu]; exact ⟨fun _ => Or.inl rfl, fun _ => hu_Uq0⟩
     constructor
     · intro hx; exact Or.inr (msmp (hw0_q ▸ msdr ⟨hx, fun h => hxu (msmp h)⟩))
     · rintro (hx1 | hx2); rw [hx1]; exact hu_Uq0; rw [hx2]; exact (msdp (hw0_q ▸ mss w0)).1
   exact deg2_main_E2_shared_sing e hcLw hrest T hTP hsT hT_spec A hAsub hAcap hAdeg hAphi hup huq hpq hPeq
     hu_ge2 hp_ge2 hq_ge2 hu_av2 hp_av2 hq_av2 hLup hLuq hnpq hc0p hc0q hUp0 hUq0 hup_ne (Or.inr huq_ne)
 · push Not at hsh1
   by_cases hbad : ∃ c_bad ∈ Cu, U u c_bad = {p, q}
   · obtain ⟨c_bad, hcb_u, hcb_eq⟩ := hbad
     have hp_nScb : p ∉ e.S c_bad := (msdp (hcb_eq ▸ mis p {q})).2
     have hq_nScb : q ∉ e.S c_bad := (msdp (hcb_eq ▸ mim (mss q))).2
     have hUu_big : ∀ c ∈ Cu.erase c_bad, e.d2 u - 6 <= (U u c \ {p, q}).card := fun c hc => by
       have hne : c_bad ≠ c := (memp hc).1.symm
       have hu := hU_pair u c_bad c (mfp hcb_u).1 (mfp (mme hc)).1 hne
       have hsub : U u c_bad ∪ U u c ⊆ (U u c \ {p, q}) ∪ ({p, q} : (Finset (Fin 13))) := fun x hx => by
         by_cases hx2 : x ∈ ({p, q} : (Finset (Fin 13))); exact mur_ _ hx2
         rcases mump hx with h | h; rw [hcb_eq] at h; exact absurd h hx2; exact mul_ _ (msdr ⟨h, hx2⟩)
       have := clc hsub; have := cul (U u c \ {p, q}) ({p, q} : (Finset (Fin 13))); rw [cpair hpq] at this; omega
     have hdo_cb_2 : ∀ (c_up c_uq : Fin 7) (hcup_u : c_up ∈ Cu) (hcup_nq : c_up ∉ Cq) (hp_n : p ∉ e.S c_up)
         (hcuq_u : c_uq ∈ Cu) (hcuq_np : c_uq ∉ Cp) (hq_n : q ∉ e.S c_uq) (hne : c_up ≠ c_uq)
         (hcb_is : c_bad = c_up \/ c_bad = c_uq)
         (hp_sl : (Cp.erase c_up).card + 1 <= e.d2 p - 5) (hq_sl : (Cq.erase c_uq).card + 1 <= e.d2 q - 5),
         ∃ N_base : Fin 7 -> Finset (Finset (Fin 13)),
           (∀ c, N_base c ⊆ e.L.filter fun z => z.card = 2) /\
           (∀ c, ∀ e₁ ∈ N_base c, ∀ e₂ ∈ N_base c, e₁ ≠ e₂ -> Disjoint e₁ e₂) /\
           (∀ c, ∀ z ∈ N_base c, Disjoint z (e.S c)) /\
           (∀ c₁ c₂, c₁ ≠ c₂ -> Disjoint (N_base c₁) (N_base c₂)) /\
           (∀ c, c ∉ R -> N_base c = ∅) /\
           (∀ c ∈ R, ∀ x ∈ A c, ∃ z ∈ N_base c, x ∈ z) :=
       fun c_up c_uq hcup_u hcup_nq hp_n hcuq_u hcuq_np hq_n hne hcb_is hp_sl hq_sl => by
         obtain ⟨fp, fq, ip, mp, iq, mq, d12⟩ :=
           hall_two_general (Cp.erase c_up) (Cq.erase c_uq) (fun c => U p c \ {u}) (fun c => U q c \ {u})
             (fun c hc => hcard_sub1 hp_av2 u c (mme hc))
             (fun ca ha cb hb hne' => by have := hpair_sub1 p u ca cb (mfp (mme ha)).1 (mfp (mme hb)).1 hne'; omega)
             (fun c hc => hcard_sub1 hq_av2 u c (mme hc))
             (fun ca ha cb hb hne' => by have := hpair_sub1 q u ca cb (mfp (mme ha)).1 (mfp (mme hb)).1 hne'; omega)
             (fun c hc ⟨hEq, h1⟩ => hsh1 c (minr ⟨mme (minp hc).1, mme (minp hc).2⟩) hEq h1)
         obtain ⟨fu, iu, mu, d01, d02⟩ :=
           hall_three_seq_last (Cp.erase c_up) (Cq.erase c_uq) ((Cu.erase c_up).erase c_uq)
             (fun c h1 h2 h0 => h012 c (mme (mme h0)) (mme h1) (mme h2))
             fp fq (fun c => U u c \ {p, q})
             (fun c hc => by
               have hcb_mem : c ∈ Cu.erase c_bad := by
                 rcases hcb_is with rfl | rfl
                 · exact mme hc
                 · exact memr ⟨(memp hc).1, mme (mme hc)⟩
               have hb := hUu_big c hcb_mem
               rw [ceom (memr ⟨hne.symm, hcuq_u⟩), ceom hcup_u]; omega)
         exact mk_2 c_up c_uq hcup_u hcup_nq hp_n hcuq_u hcuq_np hq_n hne fu fp fq
           iu mu ip mp iq mq (fun c h0 h1 => (d01 c h1 h0).symm) (fun c h0 h2 => (d02 c h2 h0).symm) d12
     by_cases hcb_p : c_bad ∈ Cp
     · obtain ⟨c_uq, hcuq_in⟩ := huq_ne
       have hcuq_u := (minp hcuq_in).1; have hcuq_q := (minp hcuq_in).2
       have hcb_nq : c_bad ∉ Cq := h012 c_bad hcb_u hcb_p
       have hcuq_np : c_uq ∉ Cp := fun h => h012 c_uq hcuq_u h hcuq_q
       exact hdo_cb_2 c_bad c_uq hcb_u hcb_nq hp_nScb hcuq_u hcuq_np (hqS c_uq hcuq_q) (fun h => hcb_nq (h ▸ hcuq_q)) (Or.inl rfl)
         (by rw [ceom hcb_p]; omega) (by rw [ceom hcuq_q]; omega)
     · by_cases hcb_q : c_bad ∈ Cq
       · obtain ⟨c_up, hcup_in⟩ := hup_ne
         have hcup_u := (minp hcup_in).1; have hcup_p := (minp hcup_in).2
         have hcup_nq : c_up ∉ Cq := h012 c_up hcup_u hcup_p
         exact hdo_cb_2 c_up c_bad hcup_u hcup_nq (hpS c_up hcup_p) hcb_u hcb_p hq_nScb (fun h => hcup_nq (h ▸ hcb_q)) (Or.inr rfl)
           (by rw [ceom hcup_p]; omega) (by rw [ceom hcb_q]; omega)
       ·
         by_cases hsp2 : Cp.card + 2 <= e.d2 p - 4
         · obtain ⟨c_uq, hcuq_in⟩ := huq_ne
           have hcuq_u := (minp hcuq_in).1; have hcuq_q := (minp hcuq_in).2
           have hcuq_np : c_uq ∉ Cp := fun h => h012 c_uq hcuq_u h hcuq_q
           exact hdo_cb_2 c_bad c_uq hcb_u hcb_q hp_nScb hcuq_u hcuq_np (hqS c_uq hcuq_q) (fun h => hcb_q (h ▸ hcuq_q)) (Or.inl rfl)
             (by rw [eenm hcb_p]; omega) (by rw [ceom hcuq_q]; omega)
         · by_cases hsq2 : Cq.card + 2 <= e.d2 q - 4
           · obtain ⟨c_up, hcup_in⟩ := hup_ne
             have hcup_u := (minp hcup_in).1; have hcup_p := (minp hcup_in).2
             have hcup_nq : c_up ∉ Cq := h012 c_up hcup_u hcup_p
             exact hdo_cb_2 c_up c_bad hcup_u hcup_nq (hpS c_up hcup_p) hcb_u hcb_p hq_nScb (fun h => hcb_p (h ▸ hcup_p)) (Or.inr rfl)
               (by rw [ceom hcup_p]; omega) (by rw [eenm hcb_q]; omega)
           ·
             have hp_nT : p ∉ T := fun h => hsp2 (by split_ifs at hfp_deg <;> omega)
             have hq_nT : q ∉ T := fun h => hsq2 (by split_ifs at hfq_deg <;> omega)
             have hp_nA : p ∉ A cL := fun h => hsp2 (by split_ifs at hfp_deg <;> omega)
             have hq_nA : q ∉ A cL := fun h => hsq2 (by split_ifs at hfq_deg <;> omega)
             have ⟨hdu9, hdp9, hdq9, huT⟩ : e.d2 u = 9 /\ e.d2 p = 9 /\ e.d2 q = 9 /\ u ∈ T := by
               rcases hT_ge2_or_9 with ⟨h1, h2, h3, h4⟩ | h2
               · refine ⟨h1, h2, h3, ?_⟩
                 rcases h4 with h | h | h; exact h; exact absurd h hp_nT; exact absurd h hq_nT
               · rcases h2 with ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩ <;> [exact absurd h hp_nT; exact absurd h hq_nT; exact absurd h hp_nT]
             have hu_nsup : u ∈ e.S cL \/ u ∈ A cL := by
               by_contra h; push Not at h
               have h1 := hfu_sup h.1 h.2 c_bad hcb_u
               have h2 : (U u c_bad).card = e.avail u c_bad := card_N2_sdiff_eq_avail e.L e.hlin u (e.S c_bad) (huS c_bad hcb_u)
               rw [hcb_eq, cpair hpq] at h2; omega
             obtain ⟨c_up, hcup_in⟩ := hup_ne; obtain ⟨c_uq, hcuq_in⟩ := huq_ne
             have hcup_u := (minp hcup_in).1; have hcup_p := (minp hcup_in).2
             have hcuq_u := (minp hcuq_in).1; have hcuq_q := (minp hcuq_in).2
             have hcuq_np : c_uq ∉ Cp := fun h => h012 c_uq hcuq_u h hcuq_q
             have hne_up_uq : c_up ≠ c_uq := fun h => hcuq_np (h ▸ hcup_p)
             have hCu_ge3 : 3 <= Cu.card := by
               have hsub : ({c_bad, c_up, c_uq} : Finset (Fin 7)) ⊆ Cu := isub hcb_u (isub hcup_u (ssir hcuq_u))
               have hne1 : c_bad ≠ c_up := fun h => hcb_p (h ▸ hcup_p)
               have hne2 : c_bad ≠ c_uq := fun h => hcb_q (h ▸ hcuq_q)
               have h3 : ({c_bad, c_up, c_uq} : Finset (Fin 7)).card = 3 := by
                 rw [cinm (by simp only [mem_insert, mem_singleton, hne1, hne2, or_self, not_false_eq_true]), cpair hne_up_uq]
               have := clc hsub; omega
             have hu_nA : u ∉ A cL := fun h => by rw [if_pos h, if_pos huT, hdu9] at hfu_deg; omega
             have huSL : u ∈ e.S cL := hu_nsup.resolve_right hu_nA
             have hp_nSL : p ∉ e.S cL := fun h => branchB_no_edge_in_ScL e hcLw hup huSL h hLup
             have hq_nSL : q ∉ e.S cL := fun h => branchB_no_edge_in_ScL e hcLw huq huSL h hLuq
             obtain ⟨fp, fu, fq, ip, mp, iu, mu, iq, mq, d01, d02, d12⟩ :=
               hall_three_seq3 (Cp.erase c_bad) ((Cu.erase c_bad).erase c_uq) (Cq.erase c_uq)
                 (fun c h1 h0 h2 => h012 c (mme (mme h0)) (mme h1) (mme h2))
                 (fun c => U p c \ {u}) (fun c => U u c \ {p, q}) (fun c => U q c \ {u})
                 (fun c hc => hcard_sub1 hp_av2 u c (mme hc))
                 (fun ca ha cb hb hne' => by have := hpair_sub1 p u ca cb (mfp (mme ha)).1 (mfp (mme hb)).1 hne'; rw [eenm hcb_p]; omega)
                 (fun c hc => by
                   have hb := hUu_big c (mme hc)
                   have hne_bq : c_bad ≠ c_uq := fun h => hcb_q (h ▸ hcuq_q)
                   rw [if_neg hu_nA, if_pos huT, hdu9] at hfu_deg
                   rw [ceom (memr ⟨hne_bq.symm, hcuq_u⟩), ceom hcb_u]; omega)
                 (fun c hc => by
                   have hsup := hfq_sup hq_nSL hq_nA c (mme hc)
                   have hcard : (U q c).card = e.avail q c := card_N2_sdiff_eq_avail e.L e.hlin q (e.S c) (hqS c (mme hc))
                   have := csdi (U q c) {u}
                   have := clc (inter_subset_right : U q c ∩ {u} ⊆ {u}); rw [csing] at this
                   rw [ceom hcuq_q]; split_ifs at hfq_deg <;> omega)
             exact mk_2 c_bad c_uq hcb_u hcb_q hp_nScb hcuq_u hcuq_np (hqS c_uq hcuq_q) (fun h => hcb_q (h ▸ hcuq_q))
               fu fp fq iu mu ip mp iq mq (fun c h0 h1 => (d01 c h1 h0).symm) d12 d02
   ·
     push Not at hbad
     have hUu_1 : ∀ c ∈ Cu, 1 <= (U u c \ {p, q}).card := fun c hc => by
       have h2 := hU_card2 hu_av2 c hc
       by_contra hlt
       have hemp : U u c \ {p, q} = ∅ := card_eq_zero.mp (by omega)
       exact hbad c hc (eoscl (sdiff_eq_empty_iff_subset.mp hemp) (by rw [cpair hpq]; exact h2))
     by_cases hsu2 : Cu.card + 2 <= e.d2 u - 4
     ·
       obtain ⟨c_up, hcup_in, c_uq, hcuq_in, hUu_ge2⟩ :
           ∃ c_up ∈ Cu ∩ Cp, ∃ c_uq ∈ Cu ∩ Cq,
             ∀ c ∈ (Cu.erase c_up).erase c_uq, c ∈ Cp \/ c ∈ Cq -> 2 <= (U u c \ {p, q}).card := by
         by_cases h9u : 9 <= e.d2 u
         · by_cases hs : ∃ c0 ∈ Cu ∩ Cp, (U u c0 \ {p, q}).card <= 1
           · obtain ⟨c0, hc0, hlt⟩ := hs; obtain ⟨c1, hc1⟩ := huq_ne
             refine ⟨c0, hc0, c1, hc1, fun c hc _ => ?_⟩
             have hne : c0 ≠ c := (memp (mme hc)).1.symm
             have hu := hpair_sub2 u p q c0 c (mfp (minp hc0).1).1 (mfp (mme (mme hc))).1 hne
             have := cul (U u c0 \ {p, q}) (U u c \ {p, q}); omega
           · push Not at hs
             by_cases hs2 : ∃ c1 ∈ Cu ∩ Cq, (U u c1 \ {p, q}).card <= 1
             · obtain ⟨c1, hc1, hlt⟩ := hs2; obtain ⟨c0, hc0⟩ := hup_ne
               refine ⟨c0, hc0, c1, hc1, fun c hc _ => ?_⟩
               have hne : c1 ≠ c := (memp hc).1.symm
               have hu := hpair_sub2 u p q c1 c (mfp (minp hc1).1).1 (mfp (mme (mme hc))).1 hne
               have := cul (U u c1 \ {p, q}) (U u c \ {p, q}); omega
             · push Not at hs2; obtain ⟨c0, hc0⟩ := hup_ne; obtain ⟨c1, hc1⟩ := huq_ne
               refine ⟨c0, hc0, c1, hc1, fun c hc hmem => ?_⟩
               have hcu := mme (mme hc)
               rcases hmem with hp' | hq'; exact hs c (minr ⟨hcu, hp'⟩); exact hs2 c (minr ⟨hcu, hq'⟩)
         · obtain ⟨c0, hc0⟩ := hup_ne; obtain ⟨c1, hc1⟩ := huq_ne
           have hne : c0 ≠ c1 := fun h => h012 c0 (minp hc0).1 (minp hc0).2 (h ▸ (minp hc1).2)
           refine ⟨c0, hc0, c1, hc1, fun c hc _ => False.elim ?_⟩
           have hpos : 1 <= ((Cu.erase c0).erase c1).card := cp_r ⟨c, hc⟩
           rw [ceom (memr ⟨hne.symm, (minp hc1).1⟩), ceom (minp hc0).1] at hpos; omega
       have hcup_u := (minp hcup_in).1; have hcup_p := (minp hcup_in).2
       have hcuq_u := (minp hcuq_in).1; have hcuq_q := (minp hcuq_in).2
       have hcup_nq : c_up ∉ Cq := h012 c_up hcup_u hcup_p
       have hcuq_np : c_uq ∉ Cp := fun h => h012 c_uq hcuq_u h hcuq_q
       have hne_pq : c_up ≠ c_uq := fun h => hcup_nq (h ▸ hcuq_q)
       obtain ⟨fp, fq, fu, ip, mp, iq, mq, iu, mu, d12, d10, d20⟩ :=
         hall_three_general (Cp.erase c_up) (Cq.erase c_uq) ((Cu.erase c_up).erase c_uq)
           (fun c h1 h2 h0 => h012 c (mme (mme h0)) (mme h1) (mme h2))
           (fun c => U p c \ {u}) (fun c => U q c \ {u}) (fun c => U u c \ {p, q})
           (fun c hc => hcard_sub1 hp_av2 u c (mme hc))
           (fun ca ha cb hb hne' => by have := hpair_sub1 p u ca cb (mfp (mme ha)).1 (mfp (mme hb)).1 hne'; rw [ceom hcup_p]; omega)
           (fun c hc => hcard_sub1 hq_av2 u c (mme hc))
           (fun ca ha cb hb hne' => by have := hpair_sub1 q u ca cb (mfp (mme ha)).1 (mfp (mme hb)).1 hne'; rw [ceom hcuq_q]; omega)
           (fun c hc => hUu_1 c (mme (mme hc)))
           (fun ca ha cb hb hne' => by have := hpair_sub2 u p q ca cb (mfp (mme (mme ha))).1 (mfp (mme (mme hb))).1 hne'; rw [ceom (memr ⟨hne_pq.symm, hcuq_u⟩), ceom hcup_u]; omega)
           (fun c hc ⟨hEq, h1⟩ => hsh1 c (minr ⟨mme (minp hc).1, mme (minp hc).2⟩) hEq h1)
           (fun c hc ⟨hEq, h1⟩ => by have := hUu_ge2 c (minp hc).2 (Or.inl (mme (minp hc).1)); rw [hEq] at h1; omega)
           (fun c hc ⟨hEq, h1⟩ => by have := hUu_ge2 c (minp hc).2 (Or.inr (mme (minp hc).1)); rw [hEq] at h1; omega)
           (fun c hc h1 => ⟨fun hq' => by have := hUu_ge2 c hc (Or.inr (mme hq')); omega,
             fun hp' => by have := hUu_ge2 c hc (Or.inl (mme hp')); omega⟩)
       exact mk_2 c_up c_uq hcup_u hcup_nq (hpS c_up hcup_p) hcuq_u hcuq_np (hqS c_uq hcuq_q) hne_pq
         fu fp fq iu mu ip mp iq mq (fun c h0 h1 => (d10 c h1 h0).symm) (fun c h0 h2 => (d20 c h2 h0).symm) d12
     ·
       have hu_nT : u ∉ T := fun h => hsu2 (by split_ifs at hfu_deg <;> omega)
       have hu_nA : u ∉ A cL := fun h => hsu2 (by split_ifs at hfu_deg <;> omega)
       have hpq_s2 : Cp.card + 2 <= e.d2 p - 4 \/ Cq.card + 2 <= e.d2 q - 4 := by
         rcases hT_ge2_or_9 with ⟨_, _, _, h4⟩ | h2
         · rcases h4 with h | h | h; exact absurd h hu_nT
           · left; rw [if_pos h] at hfp_deg; split_ifs at hfp_deg <;> omega
           · right; rw [if_pos h] at hfq_deg; split_ifs at hfq_deg <;> omega
         · rcases h2 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨hpT, _⟩; exact absurd h hu_nT; exact absurd h hu_nT
           left; rw [if_pos hpT] at hfp_deg; split_ifs at hfp_deg <;> omega
       by_cases hd7 : e.d2 u = 7
       ·
         obtain ⟨c_up, hcup_in⟩ := hup_ne; obtain ⟨c_uq, hcuq_in⟩ := huq_ne
         have hcup_u := (minp hcup_in).1; have hcup_p := (minp hcup_in).2
         have hcuq_u := (minp hcuq_in).1; have hcuq_q := (minp hcuq_in).2
         have hcup_nq : c_up ∉ Cq := h012 c_up hcup_u hcup_p
         have hcuq_np : c_uq ∉ Cp := fun h => h012 c_uq hcuq_u h hcuq_q
         have hne_pq : c_up ≠ c_uq := fun h => hcup_nq (h ▸ hcuq_q)
         have hemp : (Cu.erase c_up).erase c_uq = ∅ := card_eq_zero.mp (by rw [ceom (memr ⟨hne_pq.symm, hcuq_u⟩), ceom hcup_u]; rw [if_neg hu_nA, if_neg hu_nT, hd7] at hfu_deg; omega)
         obtain ⟨fp, fq, ip, mp, iq, mq, d12⟩ :=
           hall_two_general (Cp.erase c_up) (Cq.erase c_uq) (fun c => U p c \ {u}) (fun c => U q c \ {u})
             (fun c hc => hcard_sub1 hp_av2 u c (mme hc))
             (fun ca ha cb hb hne' => by have := hpair_sub1 p u ca cb (mfp (mme ha)).1 (mfp (mme hb)).1 hne'; rw [ceom hcup_p]; omega)
             (fun c hc => hcard_sub1 hq_av2 u c (mme hc))
             (fun ca ha cb hb hne' => by have := hpair_sub1 q u ca cb (mfp (mme ha)).1 (mfp (mme hb)).1 hne'; rw [ceom hcuq_q]; omega)
             (fun c hc ⟨hEq, h1⟩ => hsh1 c (minr ⟨mme (minp hc).1, mme (minp hc).2⟩) hEq h1)
         have hc_emp : ∀ c : ↑((Cu.erase c_up).erase c_uq), False := fun ⟨x, hx⟩ => nme x (by rw [hemp] at hx; exact hx)
         exact mk_2 c_up c_uq hcup_u hcup_nq (hpS c_up hcup_p) hcuq_u hcuq_np (hqS c_uq hcuq_q) hne_pq
           (fun c => (hc_emp c).elim) fp fq (fun c => (hc_emp c).elim) (fun c => (hc_emp c).elim)
           ip mp iq mq (fun c h0 _ => (hc_emp ⟨c, h0⟩).elim) (fun c h0 _ => (hc_emp ⟨c, h0⟩).elim) d12
       · by_cases hd8 : e.d2 u = 8
         ·
           have hCu3 : Cu.card = 3 := by rw [if_neg hu_nA, if_neg hu_nT, hd8] at hfu_deg; omega
           have hdisj_int : Disjoint (Cu ∩ Cp) (Cu ∩ Cq) := dlp fun c h1 h2 => h012 c (minp h1).1 (minp h1).2 (minp h2).2
           have hsum_le3 : (Cu ∩ Cp).card + (Cu ∩ Cq).card <= 3 := by
             rw [← cuod hdisj_int]; exact (clc (usub inter_subset_left inter_subset_left)).trans hCu3.le
           have hp_ge1 : 1 <= (Cu ∩ Cp).card := cp_r hup_ne
           have hq_ge1 : 1 <= (Cu ∩ Cq).card := cp_r huq_ne
           have hpqT : p ∈ T /\ q ∈ T := by
             rcases hT_ge2_or_9 with ⟨hdu9, _, _, _⟩ | h2; omega
             rcases h2 with ⟨h, _⟩ | ⟨h, _⟩ | h; exact absurd h hu_nT; exact absurd h hu_nT; exact h
           have hsp2 : Cp.card + 2 <= e.d2 p - 4 := by rw [if_pos hpqT.1] at hfp_deg; split_ifs at hfp_deg <;> omega
           have hsq2 : Cq.card + 2 <= e.d2 q - 4 := by rw [if_pos hpqT.2] at hfq_deg; split_ifs at hfq_deg <;> omega
           have h8p : 8 <= e.d2 p := h8_of_T p (mim (mis _ _)) hpqT.1
           have h8q : 8 <= e.d2 q := h8_of_T q (mim (mim (mss _))) hpqT.2
           have hpick_p : ∃ c_up ∈ Cu ∩ Cp, ∀ c ∈ (Cu.erase c_up) ∩ (Cp.erase c_up), 2 <= (U p c \ {u}).card := by
             by_cases hs : ∃ c0 ∈ Cu ∩ Cp, (U p c0 \ {u}).card <= 1
             · obtain ⟨c0, hc0, hlt⟩ := hs; refine ⟨c0, hc0, fun c hc => ?_⟩
               have hne : c0 ≠ c := (memp (minp hc).1).1.symm
               have hu := hpair_sub1 p u c0 c (mfp (minp hc0).2).1 (mfp (mme (minp hc).2)).1 hne
               have := cul (U p c0 \ {u}) (U p c \ {u}); omega
             · push Not at hs; obtain ⟨c0, hc0⟩ := hup_ne
               exact ⟨c0, hc0, fun c hc => hs c (minr ⟨mme (minp hc).1, mme (minp hc).2⟩)⟩
           have hpick_q : ∃ c_uq ∈ Cu ∩ Cq, ∀ c ∈ (Cu.erase c_uq) ∩ (Cq.erase c_uq), 2 <= (U q c \ {u}).card := by
             by_cases hs : ∃ c0 ∈ Cu ∩ Cq, (U q c0 \ {u}).card <= 1
             · obtain ⟨c0, hc0, hlt⟩ := hs; refine ⟨c0, hc0, fun c hc => ?_⟩
               have hne : c0 ≠ c := (memp (minp hc).1).1.symm
               have hu := hpair_sub1 q u c0 c (mfp (minp hc0).2).1 (mfp (mme (minp hc).2)).1 hne
               have := cul (U q c0 \ {u}) (U q c \ {u}); omega
             · push Not at hs; obtain ⟨c0, hc0⟩ := huq_ne
               exact ⟨c0, hc0, fun c hc => hs c (minr ⟨mme (minp hc).1, mme (minp hc).2⟩)⟩
           obtain ⟨c_up, hcup_in, hUp_ge2⟩ := hpick_p
           obtain ⟨c_uq, hcuq_in, hUq_ge2⟩ := hpick_q
           have hcup_u := (minp hcup_in).1; have hcup_p := (minp hcup_in).2
           have hcuq_u := (minp hcuq_in).1; have hcuq_q := (minp hcuq_in).2
           have hcup_nq : c_up ∉ Cq := h012 c_up hcup_u hcup_p
           have hcuq_np : c_uq ∉ Cp := fun h => h012 c_uq hcuq_u h hcuq_q
           have hne_pq : c_up ≠ c_uq := fun h => hcup_nq (h ▸ hcuq_q)
           by_cases h1p : (Cu ∩ Cp).card = 1
           ·
             have hemp_up : ((Cu.erase c_up).erase c_uq) ∩ (Cp.erase c_up) = ∅ := eq_empty_iff_forall_notMem.mpr fun c hc => by
               have hsub : ({c_up, c} : Finset (Fin 7)) ⊆ Cu ∩ Cp :=
                 isub hcup_in (ssir (minr ⟨mme (mme (minp hc).1), mme (minp hc).2⟩))
               have hne : c_up ≠ c := (memp (minp hc).2).1.symm
               have := clc hsub; rw [cpair hne] at this; omega
             obtain ⟨fu, fp, fq, iu, mu, ip, mp, iq, mq, d01, d02, d12⟩ :=
               hall_three_general ((Cu.erase c_up).erase c_uq) (Cp.erase c_up) (Cq.erase c_uq)
                 (fun c h0 h1 h2 => h012 c (mme (mme h0)) (mme h1) (mme h2))
                 (fun c => U u c \ {p, q}) (fun c => U p c \ {u}) (fun c => U q c \ {u})
                 (fun c hc => hUu_1 c (mme (mme hc)))
                 (fun ca ha cb hb hne' => by have := hpair_sub2 u p q ca cb (mfp (mme (mme ha))).1 (mfp (mme (mme hb))).1 hne'; rw [ceom (memr ⟨hne_pq.symm, hcuq_u⟩), ceom hcup_u]; omega)
                 (fun c hc => hcard_sub1 hp_av2 u c (mme hc))
                 (fun ca ha cb hb hne' => by have := hpair_sub1 p u ca cb (mfp (mme ha)).1 (mfp (mme hb)).1 hne'; rw [ceom hcup_p]; omega)
                 (fun c hc => hcard_sub1 hq_av2 u c (mme hc))
                 (fun ca ha cb hb hne' => by have := hpair_sub1 q u ca cb (mfp (mme ha)).1 (mfp (mme hb)).1 hne'; rw [ceom hcuq_q]; omega)
                 (fun c hc _ => absurd hc (by rw [hemp_up]; exact nme _))
                 (fun c hc ⟨hEq, h1⟩ => by have := hUq_ge2 c (minr ⟨memr ⟨(memp (minp hc).1).1, mme (mme (minp hc).1)⟩, (minp hc).2⟩); rw [hEq] at h1; omega)
                 (fun c hc ⟨hEq, h1⟩ => hsh1 c (minr ⟨mme (minp hc).1, mme (minp hc).2⟩) hEq h1)
                 (fun _ _ _ => ⟨fun _ => Or.inr fun k hk => absurd hk (by rw [hemp_up]; exact nme _),
                   fun _ => Or.inr fun k hk => absurd hk (by rw [hemp_up]; exact nme _)⟩)
             exact mk_2 c_up c_uq hcup_u hcup_nq (hpS c_up hcup_p) hcuq_u hcuq_np (hqS c_uq hcuq_q) hne_pq fu fp fq iu mu ip mp iq mq d01 d02 d12
           ·
             have h1q : (Cu ∩ Cq).card = 1 := by omega
             have hemp_uq : ((Cu.erase c_up).erase c_uq) ∩ (Cq.erase c_uq) = ∅ := eq_empty_iff_forall_notMem.mpr fun c hc => by
               have hsub : ({c_uq, c} : Finset (Fin 7)) ⊆ Cu ∩ Cq :=
                 isub hcuq_in (ssir (minr ⟨mme (mme (minp hc).1), mme (minp hc).2⟩))
               have hne : c_uq ≠ c := (memp (minp hc).2).1.symm
               have := clc hsub; rw [cpair hne] at this; omega
             obtain ⟨fu, fq, fp, iu, mu, iq, mq, ip, mp, d02, d01, d21⟩ :=
               hall_three_general ((Cu.erase c_up).erase c_uq) (Cq.erase c_uq) (Cp.erase c_up)
                 (fun c h0 h2 h1 => h012 c (mme (mme h0)) (mme h1) (mme h2))
                 (fun c => U u c \ {p, q}) (fun c => U q c \ {u}) (fun c => U p c \ {u})
                 (fun c hc => hUu_1 c (mme (mme hc)))
                 (fun ca ha cb hb hne' => by have := hpair_sub2 u p q ca cb (mfp (mme (mme ha))).1 (mfp (mme (mme hb))).1 hne'; rw [ceom (memr ⟨hne_pq.symm, hcuq_u⟩), ceom hcup_u]; omega)
                 (fun c hc => hcard_sub1 hq_av2 u c (mme hc))
                 (fun ca ha cb hb hne' => by have := hpair_sub1 q u ca cb (mfp (mme ha)).1 (mfp (mme hb)).1 hne'; rw [ceom hcuq_q]; omega)
                 (fun c hc => hcard_sub1 hp_av2 u c (mme hc))
                 (fun ca ha cb hb hne' => by have := hpair_sub1 p u ca cb (mfp (mme ha)).1 (mfp (mme hb)).1 hne'; rw [ceom hcup_p]; omega)
                 (fun c hc _ => absurd hc (by rw [hemp_uq]; exact nme _))
                 (fun c hc ⟨hEq, h1⟩ => by have := hUp_ge2 c (minr ⟨mme (minp hc).1, (minp hc).2⟩); rw [hEq] at h1; omega)
                 (fun c hc ⟨hEq, h1⟩ => hsh1 c (minr ⟨mme (minp hc).2, mme (minp hc).1⟩) hEq.symm (by rw [← hEq]; exact h1))
                 (fun _ _ _ => ⟨fun _ => Or.inr fun k hk => absurd hk (by rw [hemp_uq]; exact nme _),
                   fun _ => Or.inr fun k hk => absurd hk (by rw [hemp_uq]; exact nme _)⟩)
             exact mk_2 c_up c_uq hcup_u hcup_nq (hpS c_up hcup_p) hcuq_u hcuq_np (hqS c_uq hcuq_q) hne_pq fu fp fq iu mu ip mp iq mq d01 d02 (fun c h1 h2 => (d21 c h2 h1).symm)
         ·
           have h9u : 9 <= e.d2 u := by omega
           have hsolve_9u : ∀ (a b : Fin 13) (Ca Cb : Finset (Fin 7))
               (h_eq : (a = p /\ b = q /\ Ca = Cp /\ Cb = Cq) \/ (a = q /\ b = p /\ Ca = Cq /\ Cb = Cp)),
               Ca.card + 2 <= e.d2 a - 4 ->
               ∃ N_base : Fin 7 -> Finset (Finset (Fin 13)),
                 (∀ c, N_base c ⊆ e.L.filter fun z => z.card = 2) /\
                 (∀ c, ∀ e₁ ∈ N_base c, ∀ e₂ ∈ N_base c, e₁ ≠ e₂ -> Disjoint e₁ e₂) /\
                 (∀ c, ∀ z ∈ N_base c, Disjoint z (e.S c)) /\
                 (∀ c₁ c₂, c₁ ≠ c₂ -> Disjoint (N_base c₁) (N_base c₂)) /\
                 (∀ c, c ∉ R -> N_base c = ∅) /\
                 (∀ c ∈ R, ∀ x ∈ A c, ∃ z ∈ N_base c, x ∈ z) :=
             fun a b Ca Cb h_eq hsa2 => by
               have hda8 : 8 <= e.d2 a := by
                 have hCa2 : 2 <= Ca.card := by rcases h_eq with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩; exact hp_ge2; exact hq_ge2
                 omega
               have hCaR : Ca ⊆ R := by rcases h_eq with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ <;> exact fsub _ _
               have hCbR : Cb ⊆ R := by rcases h_eq with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> exact fsub _ _
               have ha_av2 : ∀ c ∈ Ca, 2 <= e.avail a c := by rcases h_eq with ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩; exact hp_av2; exact hq_av2
               have hb_av2 : ∀ c ∈ Cb, 2 <= e.avail b c := by rcases h_eq with ⟨_, rfl, _, rfl⟩ | ⟨_, rfl, _, rfl⟩; exact hq_av2; exact hp_av2
               have hsb1 : Cb.card + 1 <= e.d2 b - 4 := by rcases h_eq with ⟨_, rfl, _, rfl⟩ | ⟨_, rfl, _, rfl⟩; exact hsq1; exact hsp1
               have hdb7 : 7 <= e.d2 b := by rcases h_eq with ⟨_, rfl, _, _⟩ | ⟨_, rfl, _, _⟩; exact hdq7; exact hdp7
               have hCb2 : 2 <= Cb.card := by rcases h_eq with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩; exact hq_ge2; exact hp_ge2
               have hua_ne' : (Cu ∩ Ca).Nonempty := by rcases h_eq with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩; exact hup_ne; exact huq_ne
               have hub_ne' : (Cu ∩ Cb).Nonempty := by rcases h_eq with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩; exact huq_ne; exact hup_ne
               have h012_ab : ∀ c, c ∈ Cu -> c ∈ Ca -> c ∉ Cb := fun c h0 h1 h2 => by
                 rcases h_eq with ⟨_, _, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩; exact h012 c h0 h1 h2; exact h012 c h0 h2 h1
               have hpick_a : ∃ c_ua ∈ Cu ∩ Ca, ∀ c ∈ (Cu.erase c_ua) ∩ (Ca.erase c_ua), 2 <= (U a c \ {u}).card := by
                 by_cases hs : ∃ c0 ∈ Cu ∩ Ca, (U a c0 \ {u}).card <= 1
                 · obtain ⟨c0, hc0, hlt⟩ := hs; refine ⟨c0, hc0, fun c hc => ?_⟩
                   have hne : c0 ≠ c := (memp (minp hc).1).1.symm
                   have hu := hpair_sub1 a u c0 c (hCaR (minp hc0).2) (hCaR (mme (minp hc).2)) hne
                   have := cul (U a c0 \ {u}) (U a c \ {u}); omega
                 · push Not at hs; obtain ⟨c0, hc0⟩ := hua_ne'
                   exact ⟨c0, hc0, fun c hc => hs c (minr ⟨mme (minp hc).1, mme (minp hc).2⟩)⟩
               have hpick_u : ∃ c_ub ∈ Cu ∩ Cb, ∀ c ∈ (Cu.erase c_ub) ∩ (Cb.erase c_ub), 2 <= (U u c \ {p, q}).card := by
                 by_cases hs : ∃ c0 ∈ Cu ∩ Cb, (U u c0 \ {p, q}).card <= 1
                 · obtain ⟨c0, hc0, hlt⟩ := hs; refine ⟨c0, hc0, fun c hc => ?_⟩
                   have hne : c0 ≠ c := (memp (minp hc).1).1.symm
                   have hu := hpair_sub2 u p q c0 c (mfp (minp hc0).1).1 (mfp (mme (minp hc).1)).1 hne
                   have := cul (U u c0 \ {p, q}) (U u c \ {p, q}); omega
                 · push Not at hs; obtain ⟨c0, hc0⟩ := hub_ne'
                   exact ⟨c0, hc0, fun c hc => hs c (minr ⟨mme (minp hc).1, mme (minp hc).2⟩)⟩
               obtain ⟨c_ua, hcua_in, hUa_ge2⟩ := hpick_a
               obtain ⟨c_ub, hcub_in, hUu_ge2⟩ := hpick_u
               have hcua_u := (minp hcua_in).1; have hcua_a := (minp hcua_in).2
               have hcub_u := (minp hcub_in).1; have hcub_b := (minp hcub_in).2
               have hcua_nb : c_ua ∉ Cb := h012_ab c_ua hcua_u hcua_a
               have hcub_na : c_ub ∉ Ca := fun h => h012_ab c_ub hcub_u h hcub_b
               have hne_ab : c_ua ≠ c_ub := fun h => hcua_nb (h ▸ hcub_b)
               obtain ⟨fu, fb, fa, iu, mu, ib, mb, ia, ma, d02, d01, d21⟩ :=
                 hall_three_general ((Cu.erase c_ua).erase c_ub) (Cb.erase c_ub) (Ca.erase c_ua)
                   (fun c h0 h2 h1 => h012_ab c (mme (mme h0)) (mme h1) (mme h2))
                   (fun c => U u c \ {p, q}) (fun c => U b c \ {u}) (fun c => U a c \ {u})
                   (fun c hc => hUu_1 c (mme (mme hc)))
                   (fun ca ha cb hb hne' => by have := hpair_sub2 u p q ca cb (mfp (mme (mme ha))).1 (mfp (mme (mme hb))).1 hne'; rw [ceom (memr ⟨hne_ab.symm, hcub_u⟩), ceom hcua_u]; omega)
                   (fun c hc => hcard_sub1 hb_av2 u c (mme hc))
                   (fun ca ha cb hb hne' => by have := hpair_sub1 b u ca cb (hCbR (mme ha)) (hCbR (mme hb)) hne'; rw [ceom hcub_b]; omega)
                   (fun c hc => hcard_sub1 ha_av2 u c (mme hc))
                   (fun ca ha cb hb hne' => by have := hpair_sub1 a u ca cb (hCaR (mme ha)) (hCaR (mme hb)) hne'; rw [ceom hcua_a]; omega)
                   (fun c hc ⟨_, h1⟩ => by have := hUu_ge2 c (minr ⟨memr ⟨(memp (minp hc).1).1, mme (mme (minp hc).1)⟩, (minp hc).2⟩); omega)
                   (fun c hc ⟨hEq, h1⟩ => by have := hUa_ge2 c (minr ⟨mme (minp hc).1, (minp hc).2⟩); rw [hEq] at h1; omega)
                   (fun c hc ⟨hEq, h1⟩ => by
                     rcases h_eq with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
                     · exact hsh1 c (minr ⟨mme (minp hc).2, mme (minp hc).1⟩) hEq.symm (by rw [← hEq]; exact h1)
                     · exact hsh1 c (minr ⟨mme (minp hc).1, mme (minp hc).2⟩) hEq h1)
                   (fun c hc h1 => ⟨fun _ => Or.inr fun k hk => hUu_ge2 k (minr ⟨memr ⟨(memp (minp hk).1).1, mme (mme (minp hk).1)⟩, (minp hk).2⟩),
                     fun h0 => by have := hUa_ge2 c (minr ⟨mme h0, hc⟩); omega⟩)
               rcases h_eq with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
               · exact mk_2 c_ua c_ub hcua_u hcua_nb (hpS c_ua hcua_a) hcub_u hcub_na (hqS c_ub hcub_b) hne_ab fu fa fb iu mu ia ma ib mb d01 d02 (fun c h1 h2 => (d21 c h2 h1).symm)
               · have hswap_er : (Cu.erase c_ub).erase c_ua = (Cu.erase c_ua).erase c_ub := by
                   ext x; simp only [mem_erase]; exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h2, h1, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨h2, h1, h3⟩⟩
                 exact mk_2 c_ub c_ua hcub_u hcub_na (hpS c_ub hcub_b) hcua_u hcua_nb (hqS c_ua hcua_a) hne_ab.symm
                   (fun c => fu ⟨c.1, hswap_er ▸ c.2⟩) fb fa
                   (fun x y h => Subtype.ext (congrArg (fun z : ↑((Cu.erase c_ua).erase c_ub) => z.1) (iu h)))
                   (fun c => mu ⟨c.1, hswap_er ▸ c.2⟩)
                   ib mb ia ma
                   (fun c h0 h1 => d02 c (hswap_er ▸ h0) h1)
                   (fun c h0 h2 => d01 c (hswap_er ▸ h0) h2) d21
           rcases hpq_s2 with hsp2 | hsq2
           · exact hsolve_9u p q Cp Cq (Or.inl ⟨rfl, rfl, rfl, rfl⟩) hsp2
           · exact hsolve_9u q p Cq Cp (Or.inr ⟨rfl, rfl, rfl, rfl⟩) hsq2
set_option maxHeartbeats 1000000 in
lemma deg2_main_E2 (e : P3Env)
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
   {u p q : Fin 13} (hup : u ≠ p) (huq : u ≠ q) (hpq : p ≠ q)
   (hPeq : e.P = {u, p, q})
   (hu_ge2 : 2 <= ((univ.erase cL).filter fun c => u ∈ A c).card)
   (hp_ge2 : 2 <= ((univ.erase cL).filter fun c => p ∈ A c).card)
   (hq_ge2 : 2 <= ((univ.erase cL).filter fun c => q ∈ A c).card)
   (hu_av2 : ∀ c ∈ (univ.erase cL).filter fun c => u ∈ A c, 2 <= e.avail u c)
   (hp_av2 : ∀ c ∈ (univ.erase cL).filter fun c => p ∈ A c, 2 <= e.avail p c)
   (hq_av2 : ∀ c ∈ (univ.erase cL).filter fun c => q ∈ A c, 2 <= e.avail q c)
   (hLup : ({u, p} : (Finset (Fin 13))) ∈ e.L) (hLuq : ({u, q} : (Finset (Fin 13))) ∈ e.L) (hnpq : ({p, q} : (Finset (Fin 13))) ∉ e.L) :
   ∃ N_base : Fin 7 -> Finset (Finset (Fin 13)),
     (∀ c, N_base c ⊆ e.L.filter fun z => z.card = 2) /\
     (∀ c, ∀ e₁ ∈ N_base c, ∀ e₂ ∈ N_base c, e₁ ≠ e₂ -> Disjoint e₁ e₂) /\
     (∀ c, ∀ z ∈ N_base c, Disjoint z (e.S c)) /\
     (∀ c₁ c₂, c₁ ≠ c₂ -> Disjoint (N_base c₁) (N_base c₂)) /\
     (∀ c, c ∉ (univ.erase cL) -> N_base c = ∅) /\
     (∀ c ∈ (univ.erase cL), ∀ x ∈ A c, ∃ z ∈ N_base c, x ∈ z) := by
 let R := (univ : Finset (Fin 7)).erase cL
 let Cu := R.filter fun c => u ∈ A c
 let Cp := R.filter fun c => p ∈ A c
 let Cq := R.filter fun c => q ∈ A c
 let N2 : Fin 13 -> (Finset (Fin 13)) := fun v => (e.L.filter fun z => z.card = 2 /\ v ∈ z).biUnion fun z => z.erase v
 let U : Fin 13 -> Fin 7 -> (Finset (Fin 13)) := fun v c => N2 v \ e.S c
 change 2 <= Cu.card at hu_ge2; change 2 <= Cp.card at hp_ge2; change 2 <= Cq.card at hq_ge2
 have huP : u ∈ e.P := hPeq ▸ mis _ _
 have hpP : p ∈ e.P := hPeq ▸ mim (mis _ _)
 have hqP : q ∈ e.P := hPeq ▸ mim (mim (mss _))
 have hP3 : e.P.card = 3 := by
   rw [hPeq, cinm (by simp only [mem_insert, mem_singleton, hup, huq, or_self, not_false_eq_true]), cpair hpq]
 have hdu7 : 7 <= e.d2 u := (mfp huP).2; have hdp7 : 7 <= e.d2 p := (mfp hpP).2; have hdq7 : 7 <= e.d2 q := (mfp hqP).2
 have ⟨hfu_deg, hfu_sup⟩ := branchB_vertex_facts e hcLw T A hAsub hAdeg hAphi huP
 have ⟨hfp_deg, hfp_sup⟩ := branchB_vertex_facts e hcLw T A hAsub hAdeg hAphi hpP
 have ⟨hfq_deg, hfq_sup⟩ := branchB_vertex_facts e hcLw T A hAsub hAdeg hAphi hqP
 change Cu.card + (if u ∈ A cL then 1 else 0) = (if u ∈ T then e.d2 u - 6 else e.d2 u - 5) at hfu_deg
 change Cp.card + (if p ∈ A cL then 1 else 0) = (if p ∈ T then e.d2 p - 6 else e.d2 p - 5) at hfp_deg
 change Cq.card + (if q ∈ A cL then 1 else 0) = (if q ∈ T then e.d2 q - 6 else e.d2 q - 5) at hfq_deg
 have hsu1 : Cu.card + 1 <= e.d2 u - 4 := by split_ifs at hfu_deg <;> omega
 have hsp1 : Cp.card + 1 <= e.d2 p - 4 := by split_ifs at hfp_deg <;> omega
 have hsq1 : Cq.card + 1 <= e.d2 q - 4 := by split_ifs at hfq_deg <;> omega
 have hRm2 : ∀ c ∈ R, e.m c = 2 := fun c hc => (hrest c (memp hc).1).1
 have hAcap2 : ∀ c ∈ R, (A c).card <= 2 := fun c hc => by have := hAcap c; rw [(hrest c (memp hc).1).2.2.2] at this; exact this
 have h012 : ∀ c, c ∈ Cu -> c ∈ Cp -> c ∉ Cq := fun c h0 h1 h2 => by
   have hsub : ({u, p, q} : (Finset (Fin 13))) ⊆ A c := isub (mfp h0).2 (isub (mfp h1).2 (ssir (mfp h2).2))
   have hc3 : ({u, p, q} : (Finset (Fin 13))).card = 3 := by
     rw [cinm (by simp only [mem_insert, mem_singleton, hup, huq, or_self, not_false_eq_true]), cpair hpq]
   have := clc hsub; have := hAcap2 c (mfp h0).1; omega
 have hU_card2 : ∀ {v : Fin 13} {Cv : Finset (Fin 7)}, (∀ c ∈ Cv, 2 <= e.avail v c) -> ∀ c ∈ Cv, 2 <= (U v c).card :=
   fun {v Cv} hv2 c hc => by
     rw [card_N2_sdiff_eq_avail e.L e.hlin v (e.S c) (not_mem_S_of_avail_pos e.L (e.S c) v (show 1 <= e.avail v c by have := hv2 c hc; omega))]
     exact hv2 c hc
 have hU_pair : ∀ v ca cb, ca ∈ R -> cb ∈ R -> ca ≠ cb -> e.d2 v - 4 <= (U v ca ∪ U v cb).card := fun v ca cb h1 h2 hne => by
   have h := p3_union_pair e v ca cb hne; rw [hRm2 ca h1, hRm2 cb h2] at h; exact h
 have hnotU : ∀ {a b : Fin 13}, ({a, b} : (Finset (Fin 13))) ∉ e.L -> ∀ c, b ∉ U a c :=
   fun hnL c hb => hnL (edge_of_N2 e.L e.hlin (msdp hb).1).1
 have huS : ∀ c ∈ Cu, u ∉ e.S c := fun c hc => not_mem_S_of_avail_pos e.L (e.S c) u (show 1 <= e.avail u c by have := hu_av2 c hc; omega)
 have hpS : ∀ c ∈ Cp, p ∉ e.S c := fun c hc => not_mem_S_of_avail_pos e.L (e.S c) p (show 1 <= e.avail p c by have := hp_av2 c hc; omega)
 have hqS : ∀ c ∈ Cq, q ∉ e.S c := fun c hc => not_mem_S_of_avail_pos e.L (e.S c) q (show 1 <= e.avail q c by have := hq_av2 c hc; omega)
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
 have hT_ge2_or_9 : (e.d2 u = 9 /\ e.d2 p = 9 /\ e.d2 q = 9 /\ (u ∈ T \/ p ∈ T \/ q ∈ T)) \/
     ((u ∈ T /\ p ∈ T) \/ (u ∈ T /\ q ∈ T) \/ (p ∈ T /\ q ∈ T)) := by
   rcases hT_spec with ⟨_, _, hall9⟩ | ⟨y2, hy2P, hsy2, hTeq, _, _⟩
   · left; refine ⟨hall9 hP3 u huP, hall9 hP3 p hpP, hall9 hP3 q hqP, ?_⟩
     have hsP : e.s ∈ ({u, p, q} : (Finset (Fin 13))) := hPeq ▸ hTP hsT
     rcases mimp hsP with h | h; exact Or.inl (h ▸ hsT)
     rcases mimp h with h' | h'; exact Or.inr (Or.inl (h' ▸ hsT)); exact Or.inr (Or.inr (msmp h' ▸ hsT))
   · right
     have hsP : e.s ∈ ({u, p, q} : (Finset (Fin 13))) := hPeq ▸ hTP hsT
     have hyP : y2 ∈ ({u, p, q} : (Finset (Fin 13))) := hPeq ▸ hy2P
     have hyT : y2 ∈ T := hTeq ▸ mim (mss _)
     rcases mimp hsP with h1 | h1 <;> rcases mimp hyP with h2 | h2
     · exact absurd (h1.trans h2.symm) hsy2
     · rcases mimp h2 with h2' | h2'
       · exact Or.inl ⟨h1 ▸ hsT, h2' ▸ hyT⟩
       · exact Or.inr (Or.inl ⟨h1 ▸ hsT, msmp h2' ▸ hyT⟩)
     · rcases mimp h1 with h1' | h1'
       · exact Or.inl ⟨h2 ▸ hyT, h1' ▸ hsT⟩
       · exact Or.inr (Or.inl ⟨h2 ▸ hyT, msmp h1' ▸ hsT⟩)
     · rcases mimp h1 with h1' | h1' <;> rcases mimp h2 with h2' | h2'
       · exact absurd (h1'.trans h2'.symm) hsy2
       · exact Or.inr (Or.inr ⟨h1' ▸ hsT, msmp h2' ▸ hyT⟩)
       · exact Or.inr (Or.inr ⟨h2' ▸ hyT, msmp h1' ▸ hsT⟩)
       · exact absurd ((msmp h1').trans (msmp h2').symm) hsy2
 have h8_of_T : ∀ v, v ∈ ({u, p, q} : (Finset (Fin 13))) -> v ∈ T -> 8 <= e.d2 v := fun v hv hvT => by
   rcases mimp hv with rfl | hv'
   · rw [if_pos hvT] at hfu_deg; split_ifs at hfu_deg <;> omega
   · rcases mimp hv' with rfl | hv''
     · rw [if_pos hvT] at hfp_deg; split_ifs at hfp_deg <;> omega
     · rw [msmp hv''] at hvT ⊢; rw [if_pos hvT] at hfq_deg; split_ifs at hfq_deg <;> omega
 have mk_0 : ∀ (fu : ↑Cu -> Fin 13) (fp : ↑Cp -> Fin 13) (fq : ↑Cq -> Fin 13),
     Function.Injective fu -> (∀ c, fu c ∈ U u c.1) ->
     Function.Injective fp -> (∀ c, fp c ∈ U p c.1) ->
     Function.Injective fq -> (∀ c, fq c ∈ U q c.1) ->
     (∀ (c : Fin 7) (h0 : c ∈ Cu) (h1 : c ∈ Cp), fu ⟨c, h0⟩ ≠ fp ⟨c, h1⟩ /\ fu ⟨c, h0⟩ ≠ p /\ fp ⟨c, h1⟩ ≠ u) ->
     (∀ (c : Fin 7) (h0 : c ∈ Cu) (h2 : c ∈ Cq), fu ⟨c, h0⟩ ≠ fq ⟨c, h2⟩ /\ fu ⟨c, h0⟩ ≠ q /\ fq ⟨c, h2⟩ ≠ u) ->
     (∀ (c : Fin 7) (h1 : c ∈ Cp) (h2 : c ∈ Cq), fp ⟨c, h1⟩ ≠ fq ⟨c, h2⟩) ->
     (∀ (c0 : ↑Cu) (c1 : ↑Cp), ¬ (fu c0 = p /\ fp c1 = u)) ->
     (∀ (c0 : ↑Cu) (c2 : ↑Cq), ¬ (fu c0 = q /\ fq c2 = u)) ->
     ∃ N_base : Fin 7 -> Finset (Finset (Fin 13)),
       (∀ c, N_base c ⊆ e.L.filter fun z => z.card = 2) /\
       (∀ c, ∀ e₁ ∈ N_base c, ∀ e₂ ∈ N_base c, e₁ ≠ e₂ -> Disjoint e₁ e₂) /\
       (∀ c, ∀ z ∈ N_base c, Disjoint z (e.S c)) /\
       (∀ c₁ c₂, c₁ ≠ c₂ -> Disjoint (N_base c₁) (N_base c₂)) /\
       (∀ c, c ∉ R -> N_base c = ∅) /\
       (∀ c ∈ R, ∀ x ∈ A c, ∃ z ∈ N_base c, x ∈ z) :=
   fun fu fp fq iu mu ip mp iq mq d01 d02 d12 nc01 nc02 => by
     obtain ⟨Nb0, a1, a2, a3, a4, a5, hcu0, hcp0, hcq0, _, _⟩ :=
       mk_nb_three e R hup huq hpq Cu Cp Cq (fsub _ _) (fsub _ _) (fsub _ _) h012
         huS hpS hqS fu iu mu fp ip mp fq iq mq d01 d02
         (fun c h1 h2 => ⟨d12 c h1 h2, fun h => hnotU hnpq c (h ▸ mp ⟨c, h1⟩), fun h => hnotU (by rw [pair_comm]; exact hnpq) c (h ▸ mq ⟨c, h2⟩)⟩)
         nc01 nc02 (fun c1 _ ⟨h, _⟩ => hnotU hnpq c1.1 (h ▸ mp c1))
     refine ⟨Nb0, a1, a2, a3, a4, a5, fun c hcR x hxA => ?_⟩
     have hxP : x ∈ ({u, p, q} : (Finset (Fin 13))) := hPeq ▸ hAsub c hxA
     rcases mimp hxP with hxu | hx'
     · rw [hxu] at hxA ⊢; exact hcu0 c (mfr ⟨hcR, hxA⟩)
     · rcases mimp hx' with hxp | hx''
       · rw [hxp] at hxA ⊢; exact hcp0 c (mfr ⟨hcR, hxA⟩)
       · rw [msmp hx''] at hxA ⊢; exact hcq0 c (mfr ⟨hcR, hxA⟩)
 have mk_1 : ∀ (a b : Fin 13) (Ca Cb : Finset (Fin 7))
     (h_eq : (a = p /\ b = q /\ Ca = Cp /\ Cb = Cq) \/ (a = q /\ b = p /\ Ca = Cq /\ Cb = Cp))
     (c_ua : Fin 7) (hcua_u : c_ua ∈ Cu) (hcua_nb : c_ua ∉ Cb) (ha_nScua : a ∉ e.S c_ua)
     (fu : ↑(Cu.erase c_ua) -> Fin 13) (fa : ↑(Ca.erase c_ua) -> Fin 13) (fb : ↑Cb -> Fin 13),
     Function.Injective fu -> (∀ c, fu c ∈ U u c.1) -> (∀ c, fu c ≠ a) ->
     Function.Injective fa -> (∀ c, fa c ∈ U a c.1) -> (∀ c, fa c ≠ u) ->
     Function.Injective fb -> (∀ c, fb c ∈ U b c.1) ->
     (∀ (c : Fin 7) (h0 : c ∈ Cu.erase c_ua) (h1 : c ∈ Ca.erase c_ua), fu ⟨c, h0⟩ ≠ fa ⟨c, h1⟩) ->
     (∀ (c : Fin 7) (h0 : c ∈ Cu.erase c_ua) (h2 : c ∈ Cb), fu ⟨c, h0⟩ ≠ fb ⟨c, h2⟩ /\ fu ⟨c, h0⟩ ≠ b /\ fb ⟨c, h2⟩ ≠ u) ->
     (∀ (c : Fin 7) (h1 : c ∈ Ca.erase c_ua) (h2 : c ∈ Cb), fa ⟨c, h1⟩ ≠ fb ⟨c, h2⟩) ->
     (∀ (c0 : ↑(Cu.erase c_ua)) (c2 : ↑Cb), ¬ (fu c0 = b /\ fb c2 = u)) ->
     ∃ N_base : Fin 7 -> Finset (Finset (Fin 13)),
       (∀ c, N_base c ⊆ e.L.filter fun z => z.card = 2) /\
       (∀ c, ∀ e₁ ∈ N_base c, ∀ e₂ ∈ N_base c, e₁ ≠ e₂ -> Disjoint e₁ e₂) /\
       (∀ c, ∀ z ∈ N_base c, Disjoint z (e.S c)) /\
       (∀ c₁ c₂, c₁ ≠ c₂ -> Disjoint (N_base c₁) (N_base c₂)) /\
       (∀ c, c ∉ R -> N_base c = ∅) /\
       (∀ c ∈ R, ∀ x ∈ A c, ∃ z ∈ N_base c, x ∈ z) :=
   fun a b Ca Cb h_eq c_ua hcua_u hcua_nb ha_nScua fu fa fb iu mu funa ia ma fanu ib mb d01 d02 d12 nc02 => by
     have hua : u ≠ a := by rcases h_eq with ⟨rfl, _, _, _⟩ | ⟨rfl, _, _, _⟩; exact hup; exact huq
     have hub : u ≠ b := by rcases h_eq with ⟨_, rfl, _, _⟩ | ⟨_, rfl, _, _⟩; exact huq; exact hup
     have hab : a ≠ b := by rcases h_eq with ⟨rfl, rfl, _, _⟩ | ⟨rfl, rfl, _, _⟩; exact hpq; exact hpq.symm
     have hLua : ({u, a} : (Finset (Fin 13))) ∈ e.L := by rcases h_eq with ⟨rfl, _, _, _⟩ | ⟨rfl, _, _, _⟩; exact hLup; exact hLuq
     have hnab : ({a, b} : (Finset (Fin 13))) ∉ e.L := by rcases h_eq with ⟨rfl, rfl, _, _⟩ | ⟨rfl, rfl, _, _⟩; exact hnpq; rw [pair_comm]; exact hnpq
     have hCaR : Ca ⊆ R := by rcases h_eq with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ <;> exact fsub _ _
     have hCbR : Cb ⊆ R := by rcases h_eq with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> exact fsub _ _
     have haS : ∀ c ∈ Ca, a ∉ e.S c := by rcases h_eq with ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩; exact hpS; exact hqS
     have hbS : ∀ c ∈ Cb, b ∉ e.S c := by rcases h_eq with ⟨_, rfl, _, rfl⟩ | ⟨_, rfl, _, rfl⟩; exact hqS; exact hpS
     have h012_ab : ∀ c, c ∈ Cu -> c ∈ Ca -> c ∉ Cb := fun c h0 h1 h2 => by
       rcases h_eq with ⟨_, _, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩; exact h012 c h0 h1 h2; exact h012 c h0 h2 h1
     obtain ⟨Nb0, a1, a2, a3, a4, a5, hcu0, hca0, hcb0, hemp0, hmem0⟩ :=
       mk_nb_three e R hua hub hab (Cu.erase c_ua) (Ca.erase c_ua) Cb
         ((esub _ _).trans (fsub _ _)) ((esub _ _).trans hCaR) hCbR
         (fun c h0 h1 h2 => h012_ab c (mme h0) (mme h1) h2)
         (fun c hc => huS c (mme hc)) (fun c hc => haS c (mme hc)) hbS
         fu iu mu fa ia ma fb ib mb
         (fun c h0 h1 => ⟨d01 c h0 h1, funa ⟨c, h0⟩, fanu ⟨c, h1⟩⟩) d02
         (fun c h1 h2 => ⟨d12 c h1 h2, fun h => hnotU hnab c (h ▸ ma ⟨c, h1⟩), fun h => hnotU (by rw [pair_comm]; exact hnab) c (h ▸ mb ⟨c, h2⟩)⟩)
         (fun c0 _ ⟨h, _⟩ => funa c0 h) nc02 (fun c1 _ ⟨h, _⟩ => hnotU hnab c1.1 (h ▸ ma c1))
     have hNb0_cua : Nb0 c_ua = ∅ := hemp0 c_ua (nmer _ _) (nmer _ _) hcua_nb
     have hnu_ua : ∀ c, ({u, a} : (Finset (Fin 13))) ∉ Nb0 c := fun c hm => by
       rcases hmem0 c {u, a} hm with ⟨hu', hEq⟩ | ⟨ha', hEq⟩ | ⟨hb', hEq⟩
       · have ha_in : a ∈ ({u, fu ⟨c, hu'⟩} : (Finset (Fin 13))) := hEq.symm ▸ mim (mss _)
         rcases mimp ha_in with h | h; exact hua h.symm; exact funa ⟨c, hu'⟩ (msmp h).symm
       · have hu_in : u ∈ ({a, fa ⟨c, ha'⟩} : (Finset (Fin 13))) := hEq.symm ▸ mis _ _
         rcases mimp hu_in with h | h; exact hua h; exact fanu ⟨c, ha'⟩ (msmp h).symm
       · have ha_in : a ∈ ({b, fb ⟨c, hb'⟩} : (Finset (Fin 13))) := hEq.symm ▸ mim (mss _)
         rcases mimp ha_in with h | h; exact hab h
         exact hnotU (by rw [pair_comm]; exact hnab) c ((msmp h).symm ▸ mb ⟨c, hb'⟩)
     have hdj_ua : Disjoint ({u, a} : (Finset (Fin 13))) (e.S c_ua) := dlp fun x hx hxS => by
       rcases mimp hx with rfl | hx'; exact huS c_ua hcua_u hxS; rw [msmp hx'] at hxS; exact ha_nScua hxS
     obtain ⟨Nb1, b1, b2, b3, b4, b5, hsub1, hm_ua, _⟩ :=
       add_edge_to_color e R Nb0 a1 a2 a3 a4 a5 (mfp hcua_u).1 hua hLua hdj_ua
         (fun z hz => by rw [hNb0_cua] at hz; exact absurd hz (nme _)) hnu_ua
     refine ⟨Nb1, b1, b2, b3, b4, b5, fun c hcR x hxA => ?_⟩
     have hxP : x ∈ ({u, a, b} : (Finset (Fin 13))) := by
       have h1 : x ∈ ({u, p, q} : (Finset (Fin 13))) := hPeq ▸ hAsub c hxA
       rcases h_eq with ⟨hap, hbq, _, _⟩ | ⟨haq, hbp, _, _⟩
       · rw [hap, hbq]; exact h1
       · rw [haq, hbp]
         rcases mimp h1 with h | h; exact h ▸ mis _ _
         rcases mimp h with h' | h'; exact mim (mim (mem_singleton.mpr h'))
         exact mim (msmp h' ▸ mis _ _)
     rcases mimp hxP with hxu | hx'
     · rw [hxu] at hxA ⊢
       by_cases hc : c = c_ua; exact ⟨({u, a} : (Finset (Fin 13))), hc ▸ hm_ua, mis _ _⟩
       obtain ⟨z, hz, hxz⟩ := hcu0 c (memr ⟨hc, mfr ⟨hcR, hxA⟩⟩); exact ⟨z, hsub1 c hz, hxz⟩
     · rcases mimp hx' with hxa | hx''
       · rw [hxa] at hxA ⊢
         by_cases hc : c = c_ua; exact ⟨({u, a} : (Finset (Fin 13))), hc ▸ hm_ua, mim (mss _)⟩
         have hca : c ∈ Ca := by rcases h_eq with ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩ <;> exact mfr ⟨hcR, hxA⟩
         obtain ⟨z, hz, hxz⟩ := hca0 c (memr ⟨hc, hca⟩); exact ⟨z, hsub1 c hz, hxz⟩
       · rw [msmp hx''] at hxA ⊢
         have hcb : c ∈ Cb := by rcases h_eq with ⟨_, rfl, _, rfl⟩ | ⟨_, rfl, _, rfl⟩ <;> exact mfr ⟨hcR, hxA⟩
         obtain ⟨z, hz, hxz⟩ := hcb0 c hcb; exact ⟨z, hsub1 c hz, hxz⟩
 have hE2_2 : ∀ (a b : Fin 13) (Ca Cb : Finset (Fin 7))
     (h_eq : (a = p /\ b = q /\ Ca = Cp /\ Cb = Cq) \/ (a = q /\ b = p /\ Ca = Cq /\ Cb = Cp)),
     Ca ∩ Cu = ∅ -> Ca ∩ Cb = ∅ -> (Cu ∩ Cb).Nonempty ->
     ∃ N_base : Fin 7 -> Finset (Finset (Fin 13)),
       (∀ c, N_base c ⊆ e.L.filter fun z => z.card = 2) /\
       (∀ c, ∀ e₁ ∈ N_base c, ∀ e₂ ∈ N_base c, e₁ ≠ e₂ -> Disjoint e₁ e₂) /\
       (∀ c, ∀ z ∈ N_base c, Disjoint z (e.S c)) /\
       (∀ c₁ c₂, c₁ ≠ c₂ -> Disjoint (N_base c₁) (N_base c₂)) /\
       (∀ c, c ∉ R -> N_base c = ∅) /\
       (∀ c ∈ R, ∀ x ∈ A c, ∃ z ∈ N_base c, x ∈ z) :=
   fun a b Ca Cb h_eq hda_u hda_b hub_ne => by
     have ha_av2 : ∀ c ∈ Ca, 2 <= e.avail a c := by rcases h_eq with ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩; exact hp_av2; exact hq_av2
     have hb_av2 : ∀ c ∈ Cb, 2 <= e.avail b c := by rcases h_eq with ⟨_, rfl, _, rfl⟩ | ⟨_, rfl, _, rfl⟩; exact hq_av2; exact hp_av2
     have hCaR : Ca ⊆ R := by rcases h_eq with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ <;> exact fsub _ _
     have hCbR : Cb ⊆ R := by rcases h_eq with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> exact fsub _ _
     have hsa1 : Ca.card + 1 <= e.d2 a - 4 := by rcases h_eq with ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩; exact hsp1; exact hsq1
     have hsb1 : Cb.card + 1 <= e.d2 b - 4 := by rcases h_eq with ⟨_, rfl, _, rfl⟩ | ⟨_, rfl, _, rfl⟩; exact hsq1; exact hsp1
     have hda7 : 7 <= e.d2 a := by rcases h_eq with ⟨rfl, _, _, _⟩ | ⟨rfl, _, _, _⟩; exact hdp7; exact hdq7
     have hdb7 : 7 <= e.d2 b := by rcases h_eq with ⟨_, rfl, _, _⟩ | ⟨_, rfl, _, _⟩; exact hdq7; exact hdp7
     have hCb2 : 2 <= Cb.card := by rcases h_eq with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩; exact hq_ge2; exact hp_ge2
     have hbS : ∀ c ∈ Cb, b ∉ e.S c := by rcases h_eq with ⟨_, rfl, _, rfl⟩ | ⟨_, rfl, _, rfl⟩; exact hqS; exact hpS
     have h8ub : 8 <= e.d2 u \/ 8 <= e.d2 b := by
       rcases hT_ge2_or_9 with ⟨hdu9, _, _, _⟩ | h2
       · exact Or.inl (by omega)
       · rcases h_eq with ⟨_, hbq, _, _⟩ | ⟨_, hbp, _, _⟩
         · rw [hbq]
           rcases h2 with ⟨huT, _⟩ | ⟨huT, _⟩ | ⟨_, hqT⟩
           · exact Or.inl (h8_of_T u (mis _ _) huT)
           · exact Or.inl (h8_of_T u (mis _ _) huT)
           · exact Or.inr (h8_of_T q (mim (mim (mss _))) hqT)
         · rw [hbp]
           rcases h2 with ⟨huT, _⟩ | ⟨huT, _⟩ | ⟨hpT, _⟩
           · exact Or.inl (h8_of_T u (mis _ _) huT)
           · exact Or.inl (h8_of_T u (mis _ _) huT)
           · exact Or.inr (h8_of_T p (mim (mis _ _)) hpT)
     have hpick : ∃ c_ub ∈ Cu ∩ Cb, ∀ c ∈ (Cu.erase c_ub) ∩ (Cb.erase c_ub), 2 <= (U u c \ {b}).card \/ 2 <= (U b c \ {u}).card := by
       rcases h8ub with h8u | h8b
       · by_cases hs : ∃ c0 ∈ Cu ∩ Cb, (U u c0 \ {b}).card <= 1
         · obtain ⟨c0, hc0, hlt⟩ := hs
           refine ⟨c0, hc0, fun c hc => Or.inl ?_⟩
           have hne : c0 ≠ c := (memp (minp hc).1).1.symm
           have hu := hpair_sub1 u b c0 c (mfp (minp hc0).1).1 (mfp (mme (minp hc).1)).1 hne
           have := cul (U u c0 \ {b}) (U u c \ {b}); omega
         · push Not at hs; obtain ⟨c0, hc0⟩ := hub_ne
           exact ⟨c0, hc0, fun c hc => Or.inl (hs c (minr ⟨mme (minp hc).1, mme (minp hc).2⟩))⟩
       · by_cases hs : ∃ c0 ∈ Cu ∩ Cb, (U b c0 \ {u}).card <= 1
         · obtain ⟨c0, hc0, hlt⟩ := hs
           refine ⟨c0, hc0, fun c hc => Or.inr ?_⟩
           have hne : c0 ≠ c := (memp (minp hc).1).1.symm
           have hu := hpair_sub1 b u c0 c (hCbR (minp hc0).2) (hCbR (mme (minp hc).2)) hne
           have := cul (U b c0 \ {u}) (U b c \ {u}); omega
         · push Not at hs; obtain ⟨c0, hc0⟩ := hub_ne
           exact ⟨c0, hc0, fun c hc => Or.inr (hs c (minr ⟨mme (minp hc).1, mme (minp hc).2⟩))⟩
     obtain ⟨c_ub, hcub_in, hno_sh1⟩ := hpick
     have hcub_u := (minp hcub_in).1; have hcub_b := (minp hcub_in).2
     have hcub_na : c_ub ∉ Ca := fun h => nme c_ub (hda_u ▸ minr ⟨h, hcub_u⟩)
     obtain ⟨fa, hfa_i, hfa_m⟩ := hall_single Ca (fun c => U a c \ {u})
       (fun c hc => hcard_sub1 ha_av2 u c hc)
       (fun ca ha cb hb hne => by have := hpair_sub1 a u ca cb (hCaR ha) (hCaR hb) hne; omega)
     obtain ⟨fu, fb, hfu_i, hfu_m, hfb_i, hfb_m, hdub⟩ :=
       hall_two_general (Cu.erase c_ub) (Cb.erase c_ub) (fun c => U u c \ {b}) (fun c => U b c \ {u})
         (fun c hc => hcard_sub1 hu_av2 b c (mme hc))
         (fun ca ha cb hb hne => by have := hpair_sub1 u b ca cb (mfp (mme ha)).1 (mfp (mme hb)).1 hne; rw [ceom hcub_u]; omega)
         (fun c hc => hcard_sub1 hb_av2 u c (mme hc))
         (fun ca ha cb hb hne => by have := hpair_sub1 b u ca cb (hCbR (mme ha)) (hCbR (mme hb)) hne; rw [ceom hcub_b]; omega)
         (fun c hc ⟨hEq, h1⟩ => by rcases hno_sh1 c hc with h | h; omega; rw [hEq] at h1; omega)
     exact mk_1 b a Cb Ca (by rcases h_eq with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩; exact Or.inr ⟨rfl, rfl, rfl, rfl⟩; exact Or.inl ⟨rfl, rfl, rfl, rfl⟩)
       c_ub hcub_u hcub_na (hbS c_ub hcub_b) fu fb fa hfu_i (fun c => (msdp (hfu_m c)).1)
       (fun c h => (msdp (hfu_m c)).2 (h ▸ mss _))
       hfb_i (fun c => (msdp (hfb_m c)).1)
       (fun c h => (msdp (hfb_m c)).2 (h ▸ mss _))
       hfa_i (fun c => (msdp (hfa_m c)).1)
       hdub
       (fun c h0 h2 => absurd (minr ⟨h2, mme h0⟩) (by rw [hda_u]; exact nme _))
       (fun c h1 h2 => absurd (minr ⟨h2, mme h1⟩) (by rw [hda_b]; exact nme _))
       (fun _ c2 ⟨_, h⟩ => (msdp (hfa_m c2)).2 (h ▸ mss _))
 by_cases hup_ne : (Cu ∩ Cp).Nonempty
 · by_cases huq_ne : (Cu ∩ Cq).Nonempty
   · exact deg2_main_E2_case5 e hcLw hrest T hTP hsT hT_spec A hAsub hAcap hAdeg hAphi hup huq hpq hPeq
       hu_ge2 hp_ge2 hq_ge2 hu_av2 hp_av2 hq_av2 hLup hLuq hnpq hup_ne huq_ne
   ·
     have huq_emp : Cu ∩ Cq = ∅ := not_nonempty_iff_eq_empty.mp huq_ne
     by_cases hpq_ne : (Cp ∩ Cq).Nonempty
     · exact deg2_main_E2_case4 e hcLw hrest T hTP hsT hT_spec A hAsub hAcap hAdeg hAphi hup huq hpq hPeq
         hu_ge2 hp_ge2 hq_ge2 hu_av2 hp_av2 hq_av2 hLup hLuq hnpq hup_ne huq_emp hpq_ne
     · exact hE2_2 q p Cq Cp (Or.inr ⟨rfl, rfl, rfl, rfl⟩) (by rw [inter_comm]; exact huq_emp)
         (by rw [inter_comm]; exact not_nonempty_iff_eq_empty.mp hpq_ne) hup_ne
 ·
   have hup_emp : Cu ∩ Cp = ∅ := not_nonempty_iff_eq_empty.mp hup_ne
   by_cases huq_ne : (Cu ∩ Cq).Nonempty
   · by_cases hpq_ne : (Cp ∩ Cq).Nonempty
     · exact deg2_main_E2_case4 e hcLw hrest T hTP hsT hT_spec A hAsub hAcap hAdeg hAphi huq hup hpq.symm
         (by rw [hPeq]; ext x; simp only [mem_insert, mem_singleton]; exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl | rfl <;> simp⟩)
         hu_ge2 hq_ge2 hp_ge2 hu_av2 hq_av2 hp_av2 hLuq hLup (by rw [pair_comm]; exact hnpq) huq_ne hup_emp (by rw [inter_comm]; exact hpq_ne)
     · exact hE2_2 p q Cp Cq (Or.inl ⟨rfl, rfl, rfl, rfl⟩) (by rw [inter_comm]; exact hup_emp)
         (not_nonempty_iff_eq_empty.mp hpq_ne) huq_ne
   ·
     have huq_emp : Cu ∩ Cq = ∅ := not_nonempty_iff_eq_empty.mp huq_ne
     by_cases hpq_ne : (Cp ∩ Cq).Nonempty
     ·
       by_cases hsu2 : Cu.card + 2 <= e.d2 u - 4
       · by_cases hbad : ∃ c_bad ∈ Cu, U u c_bad = {p, q}
         · obtain ⟨c_bad, hcb_u, hcb_eq⟩ := hbad
           have hcb_np : c_bad ∉ Cp := fun h => nme c_bad (hup_emp ▸ minr ⟨hcb_u, h⟩)
           have hcb_nq : c_bad ∉ Cq := fun h => nme c_bad (huq_emp ▸ minr ⟨hcb_u, h⟩)
           have hp_nScb : p ∉ e.S c_bad := (msdp (hcb_eq ▸ mis p {q})).2
           have hq_nScb : q ∉ e.S c_bad := (msdp (hcb_eq ▸ mim (mss q))).2
           have hUu_big : ∀ c ∈ Cu.erase c_bad, (Cu.erase c_bad).card + 1 <= (U u c \ {p, q}).card := fun c hc => by
             have hne : c_bad ≠ c := (memp hc).1.symm
             have hu := hU_pair u c_bad c (mfp hcb_u).1 (mfp (mme hc)).1 hne
             have hsub : U u c_bad ∪ U u c ⊆ (U u c \ {p, q}) ∪ ({p, q} : (Finset (Fin 13))) := fun x hx => by
               by_cases hx2 : x ∈ ({p, q} : (Finset (Fin 13))); exact mur_ _ hx2
               rcases mump hx with h | h; rw [hcb_eq] at h; exact absurd h hx2; exact mul_ _ (msdr ⟨h, hx2⟩)
             have := clc hsub; have := cul (U u c \ {p, q}) ({p, q} : (Finset (Fin 13))); rw [cpair hpq] at this; rw [ceom hcb_u]; omega
           obtain ⟨fu, iu, mu⟩ := hall_single (Cu.erase c_bad) (fun c => U u c \ {p, q})
             (fun c hc => by have := hUu_big c hc; omega)
             (fun ca ha _ _ _ => (by have := hUu_big ca ha; omega : (Cu.erase c_bad).card <= (U u ca \ {p, q}).card).trans (clc subset_union_left))
           by_cases hsp2 : Cp.card + 2 <= e.d2 p - 4
           · obtain ⟨fp, fq, ip, mp, iq, mq, d12⟩ :=
               hall_two_general (Cp.erase c_bad) Cq (fun c => U p c \ {u}) (U q)
                 (fun c hc => hcard_sub1 hp_av2 u c (mme hc))
                 (fun ca ha cb hb hne => by have := hpair_sub1 p u ca cb (mfp (mme ha)).1 (mfp (mme hb)).1 hne; rw [eenm hcb_np]; omega)
                 (fun c hc => by have := hU_card2 hq_av2 c hc; omega)
                 (fun ca ha cb hb hne => by have := hU_pair q ca cb (mfp ha).1 (mfp hb).1 hne; omega)
                 (fun c hc ⟨hEq, h1⟩ => by have := hU_card2 hq_av2 c (minp hc).2; rw [hEq] at h1; omega)
             exact mk_1 p q Cp Cq (Or.inl ⟨rfl, rfl, rfl, rfl⟩) c_bad hcb_u hcb_nq hp_nScb fu fp fq
               iu (fun c => (msdp (mu c)).1) (fun c h => (msdp (mu c)).2 (h ▸ mis _ _))
               ip (fun c => (msdp (mp c)).1) (fun c h => (msdp (mp c)).2 (h ▸ mss _))
               iq mq
               (fun c h0 h1 => absurd (minr ⟨mme h0, mme h1⟩) (by rw [hup_emp]; exact nme _))
               (fun c h0 h2 => absurd (minr ⟨mme h0, h2⟩) (by rw [huq_emp]; exact nme _))
               d12 (fun c0 _ ⟨h, _⟩ => (msdp (mu c0)).2 (h ▸ mim (mss _)))
           · by_cases hsq2 : Cq.card + 2 <= e.d2 q - 4
             · obtain ⟨fq, fp, iq, mq, ip, mp, d12⟩ :=
                 hall_two_general (Cq.erase c_bad) Cp (fun c => U q c \ {u}) (U p)
                   (fun c hc => hcard_sub1 hq_av2 u c (mme hc))
                   (fun ca ha cb hb hne => by have := hpair_sub1 q u ca cb (mfp (mme ha)).1 (mfp (mme hb)).1 hne; rw [eenm hcb_nq]; omega)
                   (fun c hc => by have := hU_card2 hp_av2 c hc; omega)
                   (fun ca ha cb hb hne => by have := hU_pair p ca cb (mfp ha).1 (mfp hb).1 hne; omega)
                   (fun c hc ⟨hEq, h1⟩ => by have := hU_card2 hp_av2 c (minp hc).2; rw [hEq] at h1; omega)
               exact mk_1 q p Cq Cp (Or.inr ⟨rfl, rfl, rfl, rfl⟩) c_bad hcb_u hcb_np hq_nScb fu fq fp
                 iu (fun c => (msdp (mu c)).1) (fun c h => (msdp (mu c)).2 (h ▸ mim (mss _)))
                 iq (fun c => (msdp (mq c)).1) (fun c h => (msdp (mq c)).2 (h ▸ mss _))
                 ip mp
                 (fun c h0 h1 => absurd (minr ⟨mme h0, mme h1⟩) (by rw [huq_emp]; exact nme _))
                 (fun c h0 h2 => absurd (minr ⟨mme h0, h2⟩) (by rw [hup_emp]; exact nme _))
                 d12 (fun c0 _ ⟨h, _⟩ => (msdp (mu c0)).2 (h ▸ mis _ _))
             ·
               have ⟨hdp9, hdq9⟩ : e.d2 p = 9 /\ e.d2 q = 9 := by
                 rcases hT_ge2_or_9 with ⟨_, h2, h3, _⟩ | h2; exact ⟨h2, h3⟩
                 have hp_nT : p ∉ T := fun h => hsp2 (by split_ifs at hfp_deg <;> omega)
                 have hq_nT : q ∉ T := fun h => hsq2 (by split_ifs at hfq_deg <;> omega)
                 rcases h2 with ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩ <;> [exact absurd h hp_nT; exact absurd h hq_nT; exact absurd h hp_nT]
               have hCp4 : Cp.card = 4 := by split_ifs at hfp_deg <;> omega
               have hCq4 : Cq.card = 4 := by split_ifs at hfq_deg <;> omega
               have hEqC : Cq = Cp := by
                 have hR6 : R.card = 6 := by rw [ceom (mem_univ cL), cuniv, cfin]
                 have hdj : Disjoint Cu (Cp ∪ Cq) := dlp fun c h0 h1 => by
                   rcases mump h1 with hp' | hq'
                   · exact nme c (hup_emp ▸ minr ⟨h0, hp'⟩)
                   · exact nme c (huq_emp ▸ minr ⟨h0, hq'⟩)
                 have hle6 : (Cu ∪ (Cp ∪ Cq)).card <= 6 := (clc (usub (fsub _ _) (usub (fsub _ _) (fsub _ _)))).trans hR6.le
                 rw [cuod hdj] at hle6
                 have hEq1 : Cp = Cp ∪ Cq := eoscl subset_union_left (by omega)
                 have hEq2 : Cq = Cp ∪ Cq := eoscl subset_union_right (by omega)
                 exact hEq2.trans hEq1.symm
               obtain ⟨fp', fq', ip, mp, iq, mq, d12⟩ :=
                 hall_two_eq4_slack01 Cp hCp4 (fun c => U p c \ {u}) (U q)
                   (fun c hc => hcard_sub1 hp_av2 u c hc)
                   (fun ca ha cb hb hne => by have := hpair_sub1 p u ca cb (mfp ha).1 (mfp hb).1 hne; omega)
                   (fun c hc => hU_card2 hq_av2 c (show c ∈ Cq from hEqC.symm ▸ hc))
                   (fun ca ha cb hb hne => by have := hU_pair q ca cb (mfp (show ca ∈ Cq from hEqC.symm ▸ ha)).1 (mfp (show cb ∈ Cq from hEqC.symm ▸ hb)).1 hne; omega)
               exact mk_1 p q Cp Cq (Or.inl ⟨rfl, rfl, rfl, rfl⟩) c_bad hcb_u hcb_nq hp_nScb
                 fu (fun c => fp' ⟨c.1, mme c.2⟩) (fun c => fq' ⟨c.1, hEqC ▸ c.2⟩)
                 iu (fun c => (msdp (mu c)).1) (fun c h => (msdp (mu c)).2 (h ▸ mis _ _))
                 (fun x y h => Subtype.ext (congrArg (fun z : ↑Cp => z.1) (ip h)))
                 (fun c => (msdp (mp ⟨c.1, mme c.2⟩)).1)
                 (fun c h => (msdp (mp ⟨c.1, mme c.2⟩)).2 (h ▸ mss _))
                 (fun x y h => Subtype.ext (congrArg (fun z : ↑Cp => z.1) (iq h)))
                 (fun c => mq ⟨c.1, hEqC ▸ c.2⟩)
                 (fun c h0 h1 => absurd (minr ⟨mme h0, mme h1⟩) (by rw [hup_emp]; exact nme _))
                 (fun c h0 h2 => absurd (minr ⟨mme h0, h2⟩) (by rw [huq_emp]; exact nme _))
                 (fun c h1 h2 => d12 ⟨c, mme h1⟩)
                 (fun c0 _ ⟨h, _⟩ => (msdp (mu c0)).2 (h ▸ mim (mss _)))
         ·
           push Not at hbad
           have hUu_1 : ∀ c ∈ Cu, 1 <= (U u c \ {p, q}).card := fun c hc => by
             have h2 := hU_card2 hu_av2 c hc; by_contra hlt
             exact hbad c hc (eoscl (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega))) (by rw [cpair hpq]; exact h2))
           obtain ⟨fu, iu, mu⟩ := hall_single Cu (fun c => U u c \ {p, q}) hUu_1
             (fun ca ha cb hb hne => by have := hpair_sub2 u p q ca cb (mfp ha).1 (mfp hb).1 hne; omega)
           obtain ⟨fp, fq, ip, mp, iq, mq, d12⟩ :=
             hall_two_general Cp Cq (U p) (U q)
               (fun c hc => by have := hU_card2 hp_av2 c hc; omega)
               (fun ca ha cb hb hne => by have := hU_pair p ca cb (mfp ha).1 (mfp hb).1 hne; omega)
               (fun c hc => by have := hU_card2 hq_av2 c hc; omega)
               (fun ca ha cb hb hne => by have := hU_pair q ca cb (mfp ha).1 (mfp hb).1 hne; omega)
               (fun c hc ⟨_, h1⟩ => by have := hU_card2 hp_av2 c (minp hc).1; omega)
           exact mk_0 fu fp fq iu (fun c => (msdp (mu c)).1) ip mp iq mq
             (fun c h0 h1 => absurd (minr ⟨h0, h1⟩) (by rw [hup_emp]; exact nme _))
             (fun c h0 h2 => absurd (minr ⟨h0, h2⟩) (by rw [huq_emp]; exact nme _))
             d12
             (fun c0 _ ⟨h, _⟩ => (msdp (mu c0)).2 (h ▸ mis _ _))
             (fun c0 _ ⟨h, _⟩ => (msdp (mu c0)).2 (h ▸ mim (mss _)))
       ·
         have hu_nT : u ∉ T := fun h => hsu2 (by split_ifs at hfu_deg <;> omega)
         have hu_nA : u ∉ A cL := fun h => hsu2 (by split_ifs at hfu_deg <;> omega)
         have ⟨hsp2, hsq2⟩ : Cp.card + 2 <= e.d2 p - 4 /\ Cq.card + 2 <= e.d2 q - 4 := by
           rcases hT_ge2_or_9 with ⟨hdu9, hdp9, hdq9, _⟩ | h2
           ·
             have hCu4 : Cu.card = 4 := by rw [if_neg hu_nA, if_neg hu_nT, hdu9] at hfu_deg; omega
             have hR6 : R.card = 6 := by rw [ceom (mem_univ cL), cuniv, cfin]
             have hdj : Disjoint Cu (Cp ∪ Cq) := dlp fun c h0 h1 => by
               rcases mump h1 with hp' | hq'
               · exact nme c (hup_emp ▸ minr ⟨h0, hp'⟩)
               · exact nme c (huq_emp ▸ minr ⟨h0, hq'⟩)
             have hle6 : (Cu ∪ (Cp ∪ Cq)).card <= 6 := (clc (usub (fsub _ _) (usub (fsub _ _) (fsub _ _)))).trans hR6.le
             rw [cuod hdj] at hle6
             have h1 := clc (subset_union_left : Cp ⊆ Cp ∪ Cq)
             have h2 := clc (subset_union_right : Cq ⊆ Cp ∪ Cq); omega
           · rcases h2 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨hpT, hqT⟩; exact absurd h hu_nT; exact absurd h hu_nT
             exact ⟨by rw [if_pos hpT] at hfp_deg; split_ifs at hfp_deg <;> omega,
               by rw [if_pos hqT] at hfq_deg; split_ifs at hfq_deg <;> omega⟩
         obtain ⟨fu, iu, mu⟩ := hall_single Cu (fun c => U u c \ {q})
           (fun c hc => hcard_sub1 hu_av2 q c hc)
           (fun ca ha cb hb hne => by have := hpair_sub1 u q ca cb (mfp ha).1 (mfp hb).1 hne; omega)
         obtain ⟨fp, fq, ip, mp, iq, mq, d12⟩ :=
           hall_two_vertex_match_slack2 Cp Cq (fun c => U p c \ {u}) (U q)
             (fun c hc => hcard_sub1 hp_av2 u c hc)
             (fun ca ha cb hb hne => by have := hpair_sub1 p u ca cb (mfp ha).1 (mfp hb).1 hne; omega)
             (fun c hc => by have := hU_card2 hq_av2 c hc; omega)
             (fun c hc => hU_card2 hq_av2 c (minp hc).2)
             (fun ca ha cb hb hne => by have := hU_pair q ca cb (mfp ha).1 (mfp hb).1 hne; omega)
         exact mk_0 fu fp fq iu (fun c => (msdp (mu c)).1) ip (fun c => (msdp (mp c)).1) iq mq
           (fun c h0 h1 => absurd (minr ⟨h0, h1⟩) (by rw [hup_emp]; exact nme _))
           (fun c h0 h2 => absurd (minr ⟨h0, h2⟩) (by rw [huq_emp]; exact nme _))
           d12
           (fun _ c1 ⟨_, h⟩ => (msdp (mp c1)).2 (h ▸ mss _))
           (fun c0 _ ⟨h, _⟩ => (msdp (mu c0)).2 (h ▸ mss _))
     ·
       have hpq_emp : Cp ∩ Cq = ∅ := not_nonempty_iff_eq_empty.mp hpq_ne
       obtain ⟨fu, iu, mu⟩ := hall_single Cu (fun c => U u c \ {p})
         (fun c hc => hcard_sub1 hu_av2 p c hc)
         (fun ca ha cb hb hne => by have := hpair_sub1 u p ca cb (mfp ha).1 (mfp hb).1 hne; omega)
       obtain ⟨fp, ip, mp⟩ := hall_single Cp (U p)
         (fun c hc => by have := hU_card2 hp_av2 c hc; omega)
         (fun ca ha cb hb hne => by have := hU_pair p ca cb (mfp ha).1 (mfp hb).1 hne; omega)
       obtain ⟨fq, iq, mq⟩ := hall_single Cq (fun c => U q c \ {u})
         (fun c hc => hcard_sub1 hq_av2 u c hc)
         (fun ca ha cb hb hne => by have := hpair_sub1 q u ca cb (mfp ha).1 (mfp hb).1 hne; omega)
       exact mk_0 fu fp fq iu (fun c => (msdp (mu c)).1) ip mp iq (fun c => (msdp (mq c)).1)
         (fun c h0 h1 => absurd (minr ⟨h0, h1⟩) (by rw [hup_emp]; exact nme _))
         (fun c h0 h2 => absurd (minr ⟨h0, h2⟩) (by rw [huq_emp]; exact nme _))
         (fun c h1 h2 => absurd (minr ⟨h1, h2⟩) (by rw [hpq_emp]; exact nme _))
         (fun c0 _ ⟨h, _⟩ => (msdp (mu c0)).2 (h ▸ mss _))
         (fun _ c2 ⟨_, h⟩ => (msdp (mq c2)).2 (h ▸ mss _))
end E19H2H1P3BranchBMain

open E19H2H1P3 E19H2H1P3Main E19H2H1P3Final E19H2H1P3BranchB E19H2H1P3BranchBMain
private lemma branchB_match_three_deg2_le2 (e : P3Env)
   (T : (Finset (Fin 13))) (hTP : T ⊆ e.P) (hsT : e.s ∈ T)
   (hT_spec :
     (T = {e.s} /\ (∀ v ∈ e.P, v ≠ e.s -> 8 <= e.d2 v) /\ (e.P.card = 3 -> ∀ v ∈ e.P, e.d2 v = 9)) \/
     (∃ y2 ∈ e.P, e.s ≠ y2 /\ T = {e.s, y2} /\
       (e.d2 e.s = 7 \/ e.d2 y2 = 7 \/ (univ.filter fun u : Fin 13 => u ∉ e.P /\ e.d4 u = 0).card <= 1) /\
       True))
   (A : Fin 7 -> (Finset (Fin 13))) (hAsub : ∀ c, A c ⊆ e.P)
   (hAdeg : ∀ v ∈ e.P, (univ.filter fun c : Fin 7 => v ∈ A c).card = (if v ∈ T then e.d2 v - 6 else e.d2 v - 5))
   (hAcap : ∀ c, (A c).card <= cap1 e c)
   (hAphi : ∀ v ∈ e.P, ∀ j1 j2 : Fin 7, j1 ≠ j2 ->
     v ∈ A j1 -> 1 <= e.avail v j2 -> v ∉ A j2 -> (A j2).card + 1 <= cap1 e j2 ->
     (A j1).card + 100 * e.avail v j2 <= ((A j2).card + 1) + 100 * e.avail v j1)
   {cL : Fin 7} (hcLw : e.w cL <= 4)
   (hrest : ∀ c : Fin 7, c ≠ cL -> e.m c = 2 /\ 6 <= e.w c /\ e.w c <= 8 /\ cap1 e c = 2)
   {v0 v1 v2 : Fin 13} (h01 : v0 ≠ v1) (h02 : v0 ≠ v2) (h12 : v1 ≠ v2)
   (hPR : (univ.erase cL).biUnion A = {v0, v1, v2})
   (hdeg2 : ∀ w ∈ ({v0, v1, v2} : (Finset (Fin 13))), 2 <= ((univ.erase cL).filter fun c => w ∈ A c).card)
   (hav2 : ∀ w ∈ ({v0, v1, v2} : (Finset (Fin 13))), ∀ c ∈ (univ.erase cL).filter fun c => w ∈ A c, 2 <= e.avail w c)
  (hntri : ({v0, v1} : Finset (Fin 13)) ∉ e.L \/ ({v0, v2} : Finset (Fin 13)) ∉ e.L \/ ({v1, v2} : Finset (Fin 13)) ∉ e.L) :
   ∃ N_base : Fin 7 -> Finset (Finset (Fin 13)),
     (∀ c, N_base c ⊆ e.L.filter fun z => z.card = 2) /\
     (∀ c, ∀ e₁ ∈ N_base c, ∀ e₂ ∈ N_base c, e₁ ≠ e₂ -> Disjoint e₁ e₂) /\
     (∀ c, ∀ z ∈ N_base c, Disjoint z (e.S c)) /\
     (∀ c₁ c₂, c₁ ≠ c₂ -> Disjoint (N_base c₁) (N_base c₂)) /\
     (∀ c, c ∉ (univ.erase cL) -> N_base c = ∅) /\
     (∀ c ∈ (univ.erase cL), ∀ w ∈ A c, ∃ z ∈ N_base c, w ∈ z) := by
 let R := (univ : Finset (Fin 7)).erase cL
 have hPeq : e.P = {v0, v1, v2} := by
   have hsub : ({v0, v1, v2} : (Finset (Fin 13))) ⊆ e.P := fun w hw => by
     obtain ⟨c, _, hwc⟩ := mbup (hPR.symm ▸ hw); exact hAsub c hwc
   have hcard : ({v0, v1, v2} : (Finset (Fin 13))).card = 3 := by
     rw [cinm (by simp only [mem_insert, mem_singleton, h01, h02, or_self, not_false_eq_true]), cpair h12]
   have hP3 : e.P.card <= 3 := e.hP3
   exact (eoscl hsub (by omega)).symm
 have hP3 : e.P.card = 3 := by
   rw [hPeq, cinm (by simp only [mem_insert, mem_singleton, h01, h02, or_self, not_false_eq_true]), cpair h12]
 have h0_ge2 := hdeg2 v0 (mis _ _)
 have h1_ge2 := hdeg2 v1 (mim (mis _ _))
 have h2_ge2 := hdeg2 v2 (mim (mim (mss _)))
 have h0_av2 := hav2 v0 (mis _ _)
 have h1_av2 := hav2 v1 (mim (mis _ _))
 have h2_av2 := hav2 v2 (mim (mim (mss _)))
 have hs1 : ∀ w ∈ e.P, (R.filter fun c => w ∈ A c).card + 1 <= e.d2 w - 4 := fun w hwP => by
   have ⟨hd, _⟩ := branchB_vertex_facts e hcLw T A hAsub hAdeg hAphi hwP
   change (R.filter fun c => w ∈ A c).card + (if w ∈ A cL then 1 else 0) = (if w ∈ T then e.d2 w - 6 else e.d2 w - 5) at hd
   have h7 : 7 <= e.d2 w := (mfp hwP).2; split_ifs at hd <;> omega
 have h0P : v0 ∈ e.P := hPeq ▸ mis _ _
 have h1P : v1 ∈ e.P := hPeq ▸ mim (mis _ _)
 have h2P : v2 ∈ e.P := hPeq ▸ mim (mim (mss _))
 have hE1_wrap : ∀ (w p q : Fin 13) (hwp : w ≠ p) (hwq : w ≠ q) (hpq : p ≠ q)
     (hP' : e.P = {w, p, q})
     (hw_ge2 : 2 <= (R.filter fun c => w ∈ A c).card) (hp_ge2 : 2 <= (R.filter fun c => p ∈ A c).card) (hq_ge2 : 2 <= (R.filter fun c => q ∈ A c).card)
     (hw_av2 : ∀ c ∈ R.filter fun c => w ∈ A c, 2 <= e.avail w c)
     (hp_av2 : ∀ c ∈ R.filter fun c => p ∈ A c, 2 <= e.avail p c)
     (hq_av2 : ∀ c ∈ R.filter fun c => q ∈ A c, 2 <= e.avail q c)
     (hLpq : ({p, q} : (Finset (Fin 13))) ∈ e.L) (hnwp : ({w, p} : (Finset (Fin 13))) ∉ e.L) (hnwq : ({w, q} : (Finset (Fin 13))) ∉ e.L),
     ∃ N_base : Fin 7 -> Finset (Finset (Fin 13)),
       (∀ c, N_base c ⊆ e.L.filter fun z => z.card = 2) /\
       (∀ c, ∀ e₁ ∈ N_base c, ∀ e₂ ∈ N_base c, e₁ ≠ e₂ -> Disjoint e₁ e₂) /\
       (∀ c, ∀ z ∈ N_base c, Disjoint z (e.S c)) /\
       (∀ c₁ c₂, c₁ ≠ c₂ -> Disjoint (N_base c₁) (N_base c₂)) /\
       (∀ c, c ∉ R -> N_base c = ∅) /\
       (∀ c ∈ R, ∀ x ∈ A c, ∃ z ∈ N_base c, x ∈ z) :=
   fun w p q hwp hwq hpq hP' hw_ge2 hp_ge2 hq_ge2 hw_av2 hp_av2 hq_av2 hLpq hnwp hnwq => by
     have hwP : w ∈ e.P := hP' ▸ mis _ _
     have hpP : p ∈ e.P := hP' ▸ mim (mis _ _)
     have hqP : q ∈ e.P := hP' ▸ mim (mim (mss _))
     have ⟨hfw_d, _⟩ := branchB_vertex_facts e hcLw T A hAsub hAdeg hAphi hwP
     have ⟨hfp_d, _⟩ := branchB_vertex_facts e hcLw T A hAsub hAdeg hAphi hpP
     have ⟨hfq_d, _⟩ := branchB_vertex_facts e hcLw T A hAsub hAdeg hAphi hqP
     change (R.filter fun c => w ∈ A c).card + (if w ∈ A cL then 1 else 0) = (if w ∈ T then e.d2 w - 6 else e.d2 w - 5) at hfw_d
     change (R.filter fun c => p ∈ A c).card + (if p ∈ A cL then 1 else 0) = (if p ∈ T then e.d2 p - 6 else e.d2 p - 5) at hfp_d
     change (R.filter fun c => q ∈ A c).card + (if q ∈ A cL then 1 else 0) = (if q ∈ T then e.d2 q - 6 else e.d2 q - 5) at hfq_d
     have hdw7 : 7 <= e.d2 w := (mfp hwP).2; have hdp7 : 7 <= e.d2 p := (mfp hpP).2; have hdq7 : 7 <= e.d2 q := (mfp hqP).2
     have hsum_sl : (R.filter fun c => w ∈ A c).card + 2 <= e.d2 w - 4 \/
         (R.filter fun c => p ∈ A c).card + 2 <= e.d2 p - 4 \/ (R.filter fun c => q ∈ A c).card + 2 <= e.d2 q - 4 := by
       have hsP : e.s ∈ ({w, p, q} : (Finset (Fin 13))) := hP' ▸ hTP hsT
       rcases mimp hsP with h | h
       · left; have ht : w ∈ T := h ▸ hsT; simp only [ht, ↓reduceIte] at hfw_d; split_ifs at hfw_d <;> omega
       · rcases mimp h with h' | h'
         · right; left; have ht : p ∈ T := h' ▸ hsT; simp only [ht, ↓reduceIte] at hfp_d; split_ifs at hfp_d <;> omega
         · right; right; have ht : q ∈ T := msmp h' ▸ hsT; simp only [ht, ↓reduceIte] at hfq_d; split_ifs at hfq_d <;> omega
     have h8pq : 8 <= e.d2 p \/ 8 <= e.d2 q := by
       rcases hT_spec with ⟨_, _, hall9⟩ | ⟨y2, hy2P, hsy2, hTeq, _, _⟩
       · exact Or.inl (by have := hall9 hP3 p hpP; omega)
       · have hsP : e.s ∈ ({w, p, q} : (Finset (Fin 13))) := hP' ▸ hTP hsT
         have hyP : y2 ∈ ({w, p, q} : (Finset (Fin 13))) := hP' ▸ hy2P
         have hyT : y2 ∈ T := hTeq ▸ mim (mss _)
         have hpqT : p ∈ T \/ q ∈ T := by
           rcases mimp hsP with h1 | h1 <;> rcases mimp hyP with h2 | h2
           · exact absurd (h1.trans h2.symm) hsy2
           · rcases mimp h2 with h2' | h2'; exact Or.inl (h2' ▸ hyT); exact Or.inr (msmp h2' ▸ hyT)
           · rcases mimp h1 with h1' | h1'; exact Or.inl (h1' ▸ hsT); exact Or.inr (msmp h1' ▸ hsT)
           · rcases mimp h1 with h1' | h1'; exact Or.inl (h1' ▸ hsT); exact Or.inr (msmp h1' ▸ hsT)
         rcases hpqT with hpT | hqT
         · left; simp only [hpT, ↓reduceIte] at hfp_d; split_ifs at hfp_d <;> omega
         · right; simp only [hqT, ↓reduceIte] at hfq_d; split_ifs at hfq_d <;> omega
     have hdisj_pq : (R.filter fun c => p ∈ A c) ∩ (R.filter fun c => q ∈ A c) = ∅ ->
         ((R.filter fun c => p ∈ A c).card + 2 <= e.d2 p - 4 /\ (R.filter fun c => q ∈ A c).card + 2 <= e.d2 q - 4) \/
         (R.filter fun c => p ∈ A c).card + 3 <= e.d2 p - 4 \/ (R.filter fun c => q ∈ A c).card + 3 <= e.d2 q - 4 \/
         ((R.filter fun c => w ∈ A c).card + 2 <= e.d2 w - 4 /\
           ((R.filter fun c => p ∈ A c).card + 2 <= e.d2 p - 4 \/ (R.filter fun c => q ∈ A c).card + 2 <= e.d2 q - 4)) :=
       fun hdisj => by
         rcases hT_spec with ⟨_, _, hall9⟩ | ⟨y2, hy2P, hsy2, hTeq, _, _⟩
         · have hdw9 := hall9 hP3 w hwP; have hdp9 := hall9 hP3 p hpP; have hdq9 := hall9 hP3 q hqP
           have hR6 : R.card = 6 := by rw [ceom (mem_univ cL), cuniv, cfin]
           have hle6 : ((R.filter fun c => p ∈ A c) ∪ (R.filter fun c => q ∈ A c)).card <= 6 :=
             (clc (usub (fsub _ _) (fsub _ _))).trans hR6.le
           rw [cuod (disjoint_iff_inter_eq_empty.mpr hdisj)] at hle6
           by_cases hp2 : (R.filter fun c => p ∈ A c).card + 2 <= e.d2 p - 4
           · by_cases hq2 : (R.filter fun c => q ∈ A c).card + 2 <= e.d2 q - 4; exact Or.inl ⟨hp2, hq2⟩
             exact Or.inr (Or.inl (by omega))
           · exact Or.inr (Or.inr (Or.inl (by omega)))
         · have hsP : e.s ∈ ({w, p, q} : (Finset (Fin 13))) := hP' ▸ hTP hsT
           have hyP : y2 ∈ ({w, p, q} : (Finset (Fin 13))) := hP' ▸ hy2P
           have hyT : y2 ∈ T := hTeq ▸ mim (mss _)
           have h2T : (p ∈ T /\ q ∈ T) \/ (w ∈ T /\ p ∈ T) \/ (w ∈ T /\ q ∈ T) := by
             rcases mimp hsP with h1 | h1 <;> rcases mimp hyP with h2 | h2
             · exact absurd (h1.trans h2.symm) hsy2
             · rcases mimp h2 with h2' | h2'
               · exact Or.inr (Or.inl ⟨h1 ▸ hsT, h2' ▸ hyT⟩)
               · exact Or.inr (Or.inr ⟨h1 ▸ hsT, msmp h2' ▸ hyT⟩)
             · rcases mimp h1 with h1' | h1'
               · exact Or.inr (Or.inl ⟨h2 ▸ hyT, h1' ▸ hsT⟩)
               · exact Or.inr (Or.inr ⟨h2 ▸ hyT, msmp h1' ▸ hsT⟩)
             · rcases mimp h1 with h1' | h1' <;> rcases mimp h2 with h2' | h2'
               · exact absurd (h1'.trans h2'.symm) hsy2
               · exact Or.inl ⟨h1' ▸ hsT, msmp h2' ▸ hyT⟩
               · exact Or.inl ⟨h2' ▸ hyT, msmp h1' ▸ hsT⟩
               · exact absurd ((msmp h1').trans (msmp h2').symm) hsy2
           rcases h2T with ⟨hpT, hqT⟩ | ⟨hwT, hpT⟩ | ⟨hwT, hqT⟩
           · exact Or.inl ⟨by simp only [hpT, ↓reduceIte] at hfp_d; split_ifs at hfp_d <;> omega,
               by simp only [hqT, ↓reduceIte] at hfq_d; split_ifs at hfq_d <;> omega⟩
           · exact Or.inr (Or.inr (Or.inr ⟨by simp only [hwT, ↓reduceIte] at hfw_d; split_ifs at hfw_d <;> omega,
               Or.inl (by simp only [hpT, ↓reduceIte] at hfp_d; split_ifs at hfp_d <;> omega)⟩))
           · exact Or.inr (Or.inr (Or.inr ⟨by simp only [hwT, ↓reduceIte] at hfw_d; split_ifs at hfw_d <;> omega,
               Or.inr (by simp only [hqT, ↓reduceIte] at hfq_d; split_ifs at hfq_d <;> omega)⟩))
     exact deg2_main_E1 e hrest A hAsub hAcap hwp hwq hpq hP' hw_ge2 hp_ge2 hq_ge2 hw_av2 hp_av2 hq_av2
       (hs1 w hwP) (hs1 p hpP) (hs1 q hqP) hsum_sl hdisj_pq hLpq hnwp hnwq h8pq
 by_cases hL01 : ({v0, v1} : (Finset (Fin 13))) ∈ e.L
 · by_cases hL02 : ({v0, v2} : (Finset (Fin 13))) ∈ e.L
   · by_cases hL12 : ({v1, v2} : (Finset (Fin 13))) ∈ e.L
     · exact False.elim (by rcases hntri with h | h | h; exact h hL01; exact h hL02; exact h hL12)
     · exact deg2_main_E2 e hcLw hrest T hTP hsT hT_spec A hAsub hAcap hAdeg hAphi h01 h02 h12 hPeq
         h0_ge2 h1_ge2 h2_ge2 h0_av2 h1_av2 h2_av2 hL01 hL02 hL12
   · by_cases hL12 : ({v1, v2} : (Finset (Fin 13))) ∈ e.L
     · exact deg2_main_E2 e hcLw hrest T hTP hsT hT_spec A hAsub hAcap hAdeg hAphi h01.symm h12 h02
         (by rw [hPeq]; ext w; simp only [mem_insert, mem_singleton]; exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl | rfl <;> simp⟩)
         h1_ge2 h0_ge2 h2_ge2 h1_av2 h0_av2 h2_av2 (by rw [pair_comm]; exact hL01) hL12 hL02
     · exact hE1_wrap v2 v0 v1 h02.symm h12.symm h01
         (by rw [hPeq]; ext w; simp only [mem_insert, mem_singleton]; exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl | rfl <;> simp⟩)
         h2_ge2 h0_ge2 h1_ge2 h2_av2 h0_av2 h1_av2 hL01 (by rw [pair_comm]; exact hL02) (by rw [pair_comm]; exact hL12)
 · by_cases hL02 : ({v0, v2} : (Finset (Fin 13))) ∈ e.L
   · by_cases hL12 : ({v1, v2} : (Finset (Fin 13))) ∈ e.L
     · exact deg2_main_E2 e hcLw hrest T hTP hsT hT_spec A hAsub hAcap hAdeg hAphi h02.symm h12.symm h01
         (by rw [hPeq]; ext w; simp only [mem_insert, mem_singleton]; exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl | rfl <;> simp⟩)
         h2_ge2 h0_ge2 h1_ge2 h2_av2 h0_av2 h1_av2 (by rw [pair_comm]; exact hL02) (by rw [pair_comm]; exact hL12) hL01
     · exact hE1_wrap v1 v0 v2 h01.symm h12 h02
         (by rw [hPeq]; ext w; simp only [mem_insert, mem_singleton]; exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl | rfl <;> simp⟩)
         h1_ge2 h0_ge2 h2_ge2 h1_av2 h0_av2 h2_av2 hL02 (by rw [pair_comm]; exact hL01) hL12
   · by_cases hL12 : ({v1, v2} : (Finset (Fin 13))) ∈ e.L
     · exact hE1_wrap v0 v1 v2 h01 h02 h12 hPeq h0_ge2 h1_ge2 h2_ge2 h0_av2 h1_av2 h2_av2 hL12 hL01 hL02
     ·
       have hsP : e.s ∈ ({v0, v1, v2} : (Finset (Fin 13))) := hPeq ▸ hTP hsT
       have hs2_of_T : ∀ w ∈ e.P, w ∈ T -> (R.filter fun c => w ∈ A c).card + 2 <= e.d2 w - 4 := fun w hwP hwT => by
         have ⟨hd, _⟩ := branchB_vertex_facts e hcLw T A hAsub hAdeg hAphi hwP
         change (R.filter fun c => w ∈ A c).card + (if w ∈ A cL then 1 else 0) = (if w ∈ T then e.d2 w - 6 else e.d2 w - 5) at hd
         have h7 : 7 <= e.d2 w := (mfp hwP).2; simp only [hwT, ↓reduceIte] at hd; split_ifs at hd <;> omega
       rcases mimp hsP with h0 | h'
       · exact deg2_main_E0 e hrest A hAsub hAcap h12 h01.symm h02.symm
           (by rw [hPeq]; ext w; simp only [mem_insert, mem_singleton]; exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl | rfl <;> simp⟩)
           h1_av2 h2_av2 h0_av2 (hs1 v1 h1P) (hs1 v2 h2P) (hs2_of_T v0 h0P (h0 ▸ hsT))
           hL12 (by rw [pair_comm]; exact hL01) (by rw [pair_comm]; exact hL02)
       · rcases mimp h' with h1 | h''
         · exact deg2_main_E0 e hrest A hAsub hAcap h02 h01 h12.symm
             (by rw [hPeq]; ext w; simp only [mem_insert, mem_singleton]; exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl | rfl <;> simp⟩)
             h0_av2 h2_av2 h1_av2 (hs1 v0 h0P) (hs1 v2 h2P) (hs2_of_T v1 h1P (h1 ▸ hsT))
             hL02 hL01 (by rw [pair_comm]; exact hL12)
         · exact deg2_main_E0 e hrest A hAsub hAcap h01 h02 h12 hPeq
             h0_av2 h1_av2 h2_av2 (hs1 v0 h0P) (hs1 v1 h1P) (hs2_of_T v2 h2P (msmp h'' ▸ hsT))
             hL01 hL02 hL12

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro L S cL s T A v0 v1 v2 E2 d2 P R av cap N2 hlin hcLw hrestS hpair hTP hsT hT_pure hAsub hAav hAdeg hAcap hAphi h01 h02 h12 hPeq hPR hdeg2 hnoScL hav2 hntri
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

  exact branchB_match_three_deg2_le2 e T hTP_e hsT hT_spec A hAsub_e hAdeg_e hAcap_e hAphi_e hcLw hrest_e
    h01 h02 h12 hPR hdeg2 (fun w hw c hc => by have := hav2 w hw c hc; rw [hav_eq] at this; exact this) hntri

end
