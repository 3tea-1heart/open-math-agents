import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
/-!
# Proof of `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H4.R1.H3.R1.H3.R1.H2.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1` (Branch B Case 3B-av1)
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
  A0 : Fin 7 -> Finset (Fin 13)
  hcLw_eq : ∀ c, w c <= 4 -> c = cL
  hpair : ∀ v ca cb, ca ≠ cb ->
    (L.filter fun e => e.card = 2 /\ v ∈ e).card - ((if ca = cL then 1 else 2) * (if cb = cL then 1 else 2)) <=
      ((((L.filter fun e => e.card = 2 /\ v ∈ e).biUnion fun e => e.erase v) \ S ca) ∪
       (((L.filter fun e => e.card = 2 /\ v ∈ e).biUnion fun e => e.erase v) \ S cb)).card
  hav1_char : ∀ c, c ≠ cL -> ∀ w ∈ A0 c,
    ((L.filter fun e => e.card = 2 /\ w ∈ e).filter fun e => Disjoint e (S c)).card = 1 ->
    (L.filter fun e => e.card = 2 /\ w ∈ e).card <= 8 /\
    ((univ.erase cL).filter fun k : Fin 7 => w ∈ A0 k).card <= 2 /\
    ((L.filter fun e => e.card = 2 /\ w ∈ e).card = 8 -> w ∉ S cL /\ w ∈ A0 cL) /\
    ((if w ∈ S cL then 5 else 4) - ((univ.erase cL).filter fun k : Fin 7 => w ∈ A0 k).card <=
      ((univ.erase cL).filter fun k : Fin 7 => w ∉ A0 k /\ (A0 k).card = 2).card)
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
lemma branchB_av1_char (e : P3Env) (_hLg1 : (univ.filter fun c : Fin 7 => e.w c <= 4).card = 1)
    (_T : Finset (Fin 13))
    (A : Fin 7 -> Finset (Fin 13)) (_hAsub : ∀ c, A c ⊆ e.P) (_hAav : ∀ c, ∀ v ∈ A c, 1 <= e.avail v c)
    (_hAdeg : ∀ v ∈ e.P, (univ.filter fun c : Fin 7 => v ∈ A c).card = (if v ∈ _T then e.d2 v - 6 else e.d2 v - 5))
    (_hAcap : ∀ c, (A c).card <= cap1 e c)
    (_hAphi : ∀ v ∈ e.P, ∀ j1 j2 : Fin 7, j1 ≠ j2 ->
      v ∈ A j1 -> 1 <= e.avail v j2 -> v ∉ A j2 -> (A j2).card + 1 <= cap1 e j2 ->
      (A j1).card + 100 * e.avail v j2 <= ((A j2).card + 1) + 100 * e.avail v j1)
    {cL : Fin 7} (hcLw : e.w cL <= 4)
    (_hrest : ∀ c : Fin 7, c ≠ cL -> e.m c = 2 /\ 6 <= e.w c /\ e.w c <= 8 /\ cap1 e c = 2)
    {c : Fin 7} (hcneL : c ≠ cL) {v : Fin 13} (hvA : v ∈ A c) (hav1 : e.avail v c = 1)
    (hAeq : A = e.A0 := by assumption) :
    e.d2 v <= 8 /\
    ((univ.erase cL).filter fun k : Fin 7 => v ∈ A k).card <= 2 /\
    (e.d2 v = 8 -> v ∉ e.S cL /\ v ∈ A cL) /\
    ((if v ∈ e.S cL then 5 else 4) - ((univ.erase cL).filter fun k : Fin 7 => v ∈ A k).card <=
      ((univ.erase cL).filter fun k : Fin 7 => v ∉ A k /\ (A k).card = 2).card) := by
  subst hAeq; have heq := e.hcLw_eq cL hcLw; subst heq; exact e.hav1_char c hcneL v hvA hav1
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
private lemma branchB_av1_shared_ge2 (e : P3Env)
   (hLg1 : (univ.filter fun c : Fin 7 => e.w c <= 4).card = 1)
   (T : (Finset (Fin 13))) (A : Fin 7 -> (Finset (Fin 13)))
   (hAsub : ∀ c, A c ⊆ e.P) (hAav : ∀ c, ∀ v ∈ A c, 1 <= e.avail v c)
   (hAdeg : ∀ v ∈ e.P, (univ.filter fun c : Fin 7 => v ∈ A c).card = (if v ∈ T then e.d2 v - 6 else e.d2 v - 5))
   (hAcap : ∀ c, (A c).card <= cap1 e c)
   (hAphi : ∀ v ∈ e.P, ∀ j1 j2 : Fin 7, j1 ≠ j2 ->
     v ∈ A j1 -> 1 <= e.avail v j2 -> v ∉ A j2 -> (A j2).card + 1 <= cap1 e j2 ->
     (A j1).card + 100 * e.avail v j2 <= ((A j2).card + 1) + 100 * e.avail v j1)
   {cL : Fin 7} (hcLw : e.w cL <= 4)
   (hrest : ∀ c : Fin 7, c ≠ cL -> e.m c = 2 /\ 6 <= e.w c /\ e.w c <= 8 /\ cap1 e c = 2)
   {v x y : Fin 13} (hvx : v ≠ x) (hvy : v ≠ y) (hxy : x ≠ y)
   (hPR : (univ.erase cL).biUnion A = {v, x, y})
   {c : Fin 7} (hcne : c ≠ cL) (hvA : v ∈ A c) (hav1 : e.avail v c = 1) (hAeq : A = e.A0 := by assumption) :
   (if v ∈ e.S cL then 5 else 4) - ((univ.erase cL).filter fun k => v ∈ A k).card <=
     ((univ.erase cL).filter fun k => x ∈ A k /\ y ∈ A k).card := by
 have hPeq : e.P = {v, x, y} := by
   have hsub : ({v, x, y} : (Finset (Fin 13))) ⊆ e.P := fun u hu => by
     obtain ⟨k, _, huk⟩ := mbup (hPR.symm ▸ hu); exact hAsub k huk
   have hcard : ({v, x, y} : (Finset (Fin 13))).card = 3 := by
     rw [cinm (by simp [hvx, hvy]), cpair hxy]
   have hP3 : e.P.card <= 3 := e.hP3
   exact (eoscl hsub (by omega)).symm
 have ⟨_, _, _, hfull⟩ := branchB_av1_char e hLg1 T A hAsub hAav hAdeg hAcap hAphi hcLw hrest hcne hvA hav1
 have hsub : ((univ.erase cL).filter fun k : Fin 7 => v ∉ A k /\ (A k).card = 2) ⊆
     (univ.erase cL).filter fun k : Fin 7 => x ∈ A k /\ y ∈ A k := fun k hk => by
   obtain ⟨hker, hvn, hAk2⟩ := mfp hk
   have hAsub_xy : A k ⊆ ({x, y} : (Finset (Fin 13))) := fun u hu => by
     have huP : u ∈ ({v, x, y} : (Finset (Fin 13))) := hPeq ▸ hAsub k hu
     rcases mimp huP with rfl | hxy'
     · exact absurd hu hvn
     · exact hxy'
   have hAeq : A k = {x, y} := eoscl hAsub_xy (by rw [cpair hxy, hAk2])
   exact mfr ⟨hker, hAeq ▸ mis x {y}, hAeq ▸ mim (mss y)⟩
 exact hfull.trans (clc hsub)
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
private lemma branchB_inT_av2 (e : P3Env)
   (hLg1 : (univ.filter fun c : Fin 7 => e.w c <= 4).card = 1)
   (T : (Finset (Fin 13))) (A : Fin 7 -> (Finset (Fin 13)))
   (hAsub : ∀ c, A c ⊆ e.P) (hAav : ∀ c, ∀ v ∈ A c, 1 <= e.avail v c)
   (hAdeg : ∀ v ∈ e.P, (univ.filter fun c : Fin 7 => v ∈ A c).card = (if v ∈ T then e.d2 v - 6 else e.d2 v - 5))
   (hAcap : ∀ c, (A c).card <= cap1 e c)
   (hAphi : ∀ v ∈ e.P, ∀ j1 j2 : Fin 7, j1 ≠ j2 ->
     v ∈ A j1 -> 1 <= e.avail v j2 -> v ∉ A j2 -> (A j2).card + 1 <= cap1 e j2 ->
     (A j1).card + 100 * e.avail v j2 <= ((A j2).card + 1) + 100 * e.avail v j1)
   {cL : Fin 7} (hcLw : e.w cL <= 4)
   (hrest : ∀ c : Fin 7, c ≠ cL -> e.m c = 2 /\ 6 <= e.w c /\ e.w c <= 8 /\ cap1 e c = 2)
   {v : Fin 13} (hvT : v ∈ T) (hdR2 : 2 <= ((univ.erase cL).filter fun k => v ∈ A k).card)
   {c : Fin 7} (hcne : c ≠ cL) (hvc : v ∈ A c) (hAeq : A = e.A0 := by assumption) :
   2 <= e.avail v c := by
 have h1 := hAav c v hvc; by_contra hlt
 have hav1 : e.avail v c = 1 := by omega
 have hvP := hAsub c hvc
 have ⟨hd8, _, h8cL, _⟩ := branchB_av1_char e hLg1 T A hAsub hAav hAdeg hAcap hAphi hcLw hrest hcne hvc hav1
 have hdeg_eq : ((univ.erase cL).filter fun k => v ∈ A k).card + (if v ∈ A cL then 1 else 0) = e.d2 v - 6 := by
   have hd := hAdeg v hvP; rw [if_pos hvT] at hd; rw [← hd]
   have h1' : (univ.erase cL).filter (fun k => v ∈ A k) = (univ.filter fun k => v ∈ A k).erase cL := by
     ext k; simp only [mem_filter, mem_erase, mem_univ, true_and]
     exact ⟨fun ⟨⟨a, _⟩, b⟩ => ⟨a, b⟩, fun ⟨a, b⟩ => ⟨⟨a, trivial⟩, b⟩⟩
   rw [h1']; by_cases hm : v ∈ A cL
   · have hmem : cL ∈ univ.filter fun k => v ∈ A k := mfr ⟨mem_univ cL, hm⟩
     rw [if_pos hm, ceom hmem]; have := cp_r ⟨cL, hmem⟩; omega
   · have hnot : cL ∉ univ.filter fun k => v ∈ A k := fun h => hm (mfp h).2
     rw [if_neg hm, eenm hnot]; omega
 by_cases h8 : e.d2 v = 8
 · have hA := (h8cL h8).2; rw [if_pos hA] at hdeg_eq; omega
 · split_ifs at hdeg_eq <;> omega
private lemma match_xy_T_pair (e : P3Env) (R' : Finset (Fin 7)) (hRm2 : ∀ c ∈ R', e.m c = 2)
   {v x y : Fin 13} (hvx : v ≠ x) (hvy : v ≠ y) (hxy : x ≠ y)
   (hdx8 : 8 <= e.d2 x) (hdy8 : 8 <= e.d2 y)
   (Cx Cy : Finset (Fin 7)) (hCxR : Cx ⊆ R') (hCyR : Cy ⊆ R')
   (hx2 : ∀ c ∈ Cx, 2 <= e.avail x c) (hy2 : ∀ c ∈ Cy, 2 <= e.avail y c)
   (hCx_sl : Cx.card + 2 <= e.d2 x - 4) (hCy_sl : Cy.card + 2 <= e.d2 y - 4)
   (hsh1 : (Cx ∩ Cy).Nonempty)
   (forb_vx : Bool) (forb_vy : Bool)
   (bad_x : Fin 7 -> (Finset (Fin 13))) (bad_y : Fin 7 -> (Finset (Fin 13)))
   (hbx_card : ∀ c ∈ Cx, (bad_x c).card <= 1) (hby_card : ∀ c ∈ Cy, (bad_y c).card <= 1)
   (hx_nb : ∀ c ∈ Cx, x ∉ bad_x c) (hy_nb : ∀ c ∈ Cy, y ∉ bad_y c)
   (hbx_priv : ∀ c ∈ Cx ∩ Cy, bad_x c = ∅) (hby_priv : ∀ c ∈ Cx ∩ Cy, bad_y c = ∅)
   (hbx_ok : ∀ c ∈ Cx, 1 <= ((((e.L.filter fun z => z.card = 2 /\ x ∈ z).biUnion fun z => z.erase x) \ e.S c) \
     ((if forb_vx then {v} else ∅) ∪ (if ({x, y} : (Finset (Fin 13))) ∈ e.L then {y} else ∅) ∪ bad_x c)).card)
   (hby_ok : ∀ c ∈ Cy, 1 <= ((((e.L.filter fun z => z.card = 2 /\ y ∈ z).biUnion fun z => z.erase y) \ e.S c) \
     ((if forb_vy then {v} else ∅) ∪ (if ({x, y} : (Finset (Fin 13))) ∈ e.L then {x} else ∅) ∪ bad_y c)).card)
   (hsum_both :
     ((Cx.filter fun c => (bad_x c).Nonempty).card + (if forb_vx then 1 else 0) <= 1 /\
      (Cy.filter fun c => (bad_y c).Nonempty).card + (if forb_vy then 1 else 0) <= 1) \/
     ((Cx.filter fun c => (bad_x c).Nonempty).card + (if forb_vx then 1 else 0) <= 2 /\
      (Cy.filter fun c => (bad_y c).Nonempty).card + (if forb_vy then 1 else 0) = 0) \/
     ((Cx.filter fun c => (bad_x c).Nonempty).card + (if forb_vx then 1 else 0) = 0 /\
      (Cy.filter fun c => (bad_y c).Nonempty).card + (if forb_vy then 1 else 0) <= 2))
   (hno_both_forb : forb_vx = false \/ forb_vy = false \/
     (({x, y} : (Finset (Fin 13))) ∈ e.L /\ (9 <= e.d2 x \/ 9 <= e.d2 y))) :
   ∃ Nb : Fin 7 -> Finset (Finset (Fin 13)),
     (∀ c, Nb c ⊆ e.L.filter fun z => z.card = 2) /\
     (∀ c, ∀ e₁ ∈ Nb c, ∀ e₂ ∈ Nb c, e₁ ≠ e₂ -> Disjoint e₁ e₂) /\
     (∀ c, ∀ z ∈ Nb c, Disjoint z (e.S c)) /\
     (∀ c₁ c₂, c₁ ≠ c₂ -> Disjoint (Nb c₁) (Nb c₂)) /\
     (∀ c, c ∉ R' -> Nb c = ∅) /\
     (∀ c ∈ Cx, ∃ z ∈ Nb c, x ∈ z) /\
     (∀ c ∈ Cy, ∃ z ∈ Nb c, y ∈ z) /\
     (∀ c, ∀ z ∈ Nb c, x ∈ z \/ y ∈ z) /\
     (forb_vx = true -> ∀ c, ({v, x} : (Finset (Fin 13))) ∉ Nb c) /\
     (forb_vy = true -> ∀ c, ({v, y} : (Finset (Fin 13))) ∉ Nb c) /\
     (∀ c ∈ Cx, ∀ z ∈ Nb c, x ∈ z -> Disjoint z (bad_x c)) /\
     (∀ c ∈ Cy, ∀ z ∈ Nb c, y ∈ z -> Disjoint z (bad_y c)) /\
     (∀ c, ∀ z ∈ Nb c, (x ∈ z -> c ∈ Cx) /\ (y ∈ z -> c ∈ Cy)) := by
 let N2 : Fin 13 -> (Finset (Fin 13)) := fun w => (e.L.filter fun z => z.card = 2 /\ w ∈ z).biUnion fun z => z.erase w
 let U : Fin 13 -> Fin 7 -> (Finset (Fin 13)) := fun w c => N2 w \ e.S c
 have hU_pair : ∀ w c1 c2, c1 ∈ R' -> c2 ∈ R' -> c1 ≠ c2 -> e.d2 w - 4 <= (U w c1 ∪ U w c2).card := fun w c1 c2 h1 h2 hne => by
   have h := p3_union_pair e w c1 c2 hne; rw [hRm2 c1 h1, hRm2 c2 h2] at h; exact h
 have hxS : ∀ c ∈ Cx, x ∉ e.S c := fun c hc => not_mem_S_of_avail_pos e.L (e.S c) x (show 1 <= e.avail x c by have := hx2 c hc; omega)
 have hyS : ∀ c ∈ Cy, y ∉ e.S c := fun c hc => not_mem_S_of_avail_pos e.L (e.S c) y (show 1 <= e.avail y c by have := hy2 c hc; omega)
 let Fx : (Finset (Fin 13)) := (if forb_vx then {v} else ∅) ∪ (if ({x, y} : (Finset (Fin 13))) ∈ e.L then {y} else ∅)
 let Fy : (Finset (Fin 13)) := (if forb_vy then {v} else ∅) ∪ (if ({x, y} : (Finset (Fin 13))) ∈ e.L then {x} else ∅)
 let Ux' : Fin 7 -> (Finset (Fin 13)) := fun c => U x c \ (Fx ∪ bad_x c)
 let Uy' : Fin 7 -> (Finset (Fin 13)) := fun c => U y c \ (Fy ∪ bad_y c)
 have hFx_c : Fx.card <= (if forb_vx then 1 else 0) + (if ({x, y} : (Finset (Fin 13))) ∈ e.L then 1 else 0) := by
   dsimp only [Fx]; have h := cul (if forb_vx then ({v} : (Finset (Fin 13))) else ∅) (if ({x, y} : (Finset (Fin 13))) ∈ e.L then {y} else ∅)
   have h1 : (if forb_vx then ({v} : (Finset (Fin 13))) else ∅).card = if forb_vx then 1 else 0 := by split_ifs <;> simp
   have h2 : (if ({x, y} : (Finset (Fin 13))) ∈ e.L then ({y} : (Finset (Fin 13))) else ∅).card = if ({x, y} : (Finset (Fin 13))) ∈ e.L then 1 else 0 := by split_ifs <;> simp
   omega
 have hFy_c : Fy.card <= (if forb_vy then 1 else 0) + (if ({x, y} : (Finset (Fin 13))) ∈ e.L then 1 else 0) := by
   dsimp only [Fy]; have h := cul (if forb_vy then ({v} : (Finset (Fin 13))) else ∅) (if ({x, y} : (Finset (Fin 13))) ∈ e.L then {x} else ∅)
   have h1 : (if forb_vy then ({v} : (Finset (Fin 13))) else ∅).card = if forb_vy then 1 else 0 := by split_ifs <;> simp
   have h2 : (if ({x, y} : (Finset (Fin 13))) ∈ e.L then ({x} : (Finset (Fin 13))) else ∅).card = if ({x, y} : (Finset (Fin 13))) ∈ e.L then 1 else 0 := by split_ifs <;> simp
   omega
 have hUx'_pair : ∀ c1 ∈ Cx, ∀ c2 ∈ Cx, c1 ≠ c2 ->
     e.d2 x - 4 - Fx.card - ((bad_x c1).card + (bad_x c2).card) <= (Ux' c1 ∪ Ux' c2).card := fun c1 h1 c2 h2 hne => by
   have hsub : U x c1 ∪ U x c2 ⊆ (Ux' c1 ∪ Ux' c2) ∪ (Fx ∪ (bad_x c1 ∪ bad_x c2)) := fun z hz => by
     by_cases hF : z ∈ Fx; exact mur_ _ (mul_ _ hF)
     rcases mump hz with hz1 | hz2
     · by_cases hb : z ∈ bad_x c1; exact mur_ _ (mur_ _ (mul_ _ hb))
       exact mul_ _ (mul_ _ (msdr ⟨hz1, fun hm => by rcases mump hm with h | h; exact hF h; exact hb h⟩))
     · by_cases hb : z ∈ bad_x c2; exact mur_ _ (mur_ _ (mur_ _ hb))
       exact mul_ _ (mur_ _ (msdr ⟨hz2, fun hm => by rcases mump hm with h | h; exact hF h; exact hb h⟩))
   have := hU_pair x c1 c2 (hCxR h1) (hCxR h2) hne; have := clc hsub
   have := cul (Ux' c1 ∪ Ux' c2) (Fx ∪ (bad_x c1 ∪ bad_x c2))
   have := cul Fx (bad_x c1 ∪ bad_x c2); have := cul (bad_x c1) (bad_x c2); omega
 have hUy'_pair : ∀ c1 ∈ Cy, ∀ c2 ∈ Cy, c1 ≠ c2 ->
     e.d2 y - 4 - Fy.card - ((bad_y c1).card + (bad_y c2).card) <= (Uy' c1 ∪ Uy' c2).card := fun c1 h1 c2 h2 hne => by
   have hsub : U y c1 ∪ U y c2 ⊆ (Uy' c1 ∪ Uy' c2) ∪ (Fy ∪ (bad_y c1 ∪ bad_y c2)) := fun z hz => by
     by_cases hF : z ∈ Fy; exact mur_ _ (mul_ _ hF)
     rcases mump hz with hz1 | hz2
     · by_cases hb : z ∈ bad_y c1; exact mur_ _ (mur_ _ (mul_ _ hb))
       exact mul_ _ (mul_ _ (msdr ⟨hz1, fun hm => by rcases mump hm with h | h; exact hF h; exact hb h⟩))
     · by_cases hb : z ∈ bad_y c2; exact mur_ _ (mur_ _ (mur_ _ hb))
       exact mul_ _ (mur_ _ (msdr ⟨hz2, fun hm => by rcases mump hm with h | h; exact hF h; exact hb h⟩))
   have := hU_pair y c1 c2 (hCyR h1) (hCyR h2) hne; have := clc hsub
   have := cul (Uy' c1 ∪ Uy' c2) (Fy ∪ (bad_y c1 ∪ bad_y c2))
   have := cul Fy (bad_y c1 ∪ bad_y c2); have := cul (bad_y c1) (bad_y c2); omega
 have hbad_sum_le : ∀ (C : Finset (Fin 7)) (bad : Fin 7 -> (Finset (Fin 13))),
     (∀ c ∈ C, (bad c).card <= 1) ->
     ∀ c1 ∈ C, ∀ c2 ∈ C, c1 ≠ c2 -> (bad c1).card + (bad c2).card <= (C.filter fun c => (bad c).Nonempty).card :=
   fun C bad hbc c1 h1 c2 h2 hne => by
     by_cases hb1 : (bad c1).Nonempty <;> by_cases hb2 : (bad c2).Nonempty
     · have hsub : ({c1, c2} : Finset (Fin 7)) ⊆ C.filter fun c => (bad c).Nonempty :=
         isub (mfr ⟨h1, hb1⟩) (ssir (mfr ⟨h2, hb2⟩))
       have := clc hsub; rw [cpair hne] at this; have := hbc c1 h1; have := hbc c2 h2; omega
     · have h0 : (bad c2).card = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hb2)
       have hsub : ({c1} : Finset (Fin 7)) ⊆ C.filter fun c => (bad c).Nonempty := ssir (mfr ⟨h1, hb1⟩)
       have := clc hsub; rw [csing] at this; have := hbc c1 h1; omega
     · have h0 : (bad c1).card = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hb1)
       have hsub : ({c2} : Finset (Fin 7)) ⊆ C.filter fun c => (bad c).Nonempty := ssir (mfr ⟨h2, hb2⟩)
       have := clc hsub; rw [csing] at this; have := hbc c2 h2; omega
     · have h01 : (bad c1).card = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hb1)
       have h02 : (bad c2).card = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hb2); omega
 have mk_out : ∀ (c0_opt : Option (Fin 7)) (Cx' Cy' : Finset (Fin 7)),
     Cx' ⊆ Cx -> Cy' ⊆ Cy ->
     (∀ c, c0_opt = some c -> c ∈ Cx ∩ Cy /\ ({x, y} : (Finset (Fin 13))) ∈ e.L /\ Disjoint ({x, y} : (Finset (Fin 13))) (e.S c) /\ c ∉ Cx' /\ c ∉ Cy') ->
     (∀ c ∈ Cx, c ∈ Cx' \/ c0_opt = some c) -> (∀ c ∈ Cy, c ∈ Cy' \/ c0_opt = some c) ->
     ∀ (fx : ↑Cx' -> Fin 13) (fy : ↑Cy' -> Fin 13),
       Function.Injective fx -> (∀ c, fx c ∈ Ux' c.1) ->
       Function.Injective fy -> (∀ c, fy c ∈ Uy' c.1) ->
       (∀ (c : Fin 7) (hx' : c ∈ Cx') (hy' : c ∈ Cy'), fx ⟨c, hx'⟩ ≠ fy ⟨c, hy'⟩) ->
       ∃ Nb : Fin 7 -> Finset (Finset (Fin 13)),
         (∀ c, Nb c ⊆ e.L.filter fun z => z.card = 2) /\
         (∀ c, ∀ e₁ ∈ Nb c, ∀ e₂ ∈ Nb c, e₁ ≠ e₂ -> Disjoint e₁ e₂) /\
         (∀ c, ∀ z ∈ Nb c, Disjoint z (e.S c)) /\
         (∀ c₁ c₂, c₁ ≠ c₂ -> Disjoint (Nb c₁) (Nb c₂)) /\
         (∀ c, c ∉ R' -> Nb c = ∅) /\
         (∀ c ∈ Cx, ∃ z ∈ Nb c, x ∈ z) /\
         (∀ c ∈ Cy, ∃ z ∈ Nb c, y ∈ z) /\
         (∀ c, ∀ z ∈ Nb c, x ∈ z \/ y ∈ z) /\
         (forb_vx = true -> ∀ c, ({v, x} : (Finset (Fin 13))) ∉ Nb c) /\
         (forb_vy = true -> ∀ c, ({v, y} : (Finset (Fin 13))) ∉ Nb c) /\
         (∀ c ∈ Cx, ∀ z ∈ Nb c, x ∈ z -> Disjoint z (bad_x c)) /\
         (∀ c ∈ Cy, ∀ z ∈ Nb c, y ∈ z -> Disjoint z (bad_y c)) /\
         (∀ c, ∀ z ∈ Nb c, (x ∈ z -> c ∈ Cx) /\ (y ∈ z -> c ∈ Cy)) :=
   fun c0_opt Cx' Cy' hCx' hCy' hc0_ok hcx_cov hcy_cov fx fy hfx_inj hfx_mem hfy_inj hfy_mem hdj => by
     have hfx_ny : ∀ c : ↑Cx', fx c ≠ y := fun c hEq => by
       by_cases hL : ({x, y} : (Finset (Fin 13))) ∈ e.L
       · exact (msdp (hfx_mem c)).2 (mul_ _ (mur_ _ (by rw [if_pos hL, hEq]; exact mss _)))
       · exact hL (hEq ▸ (edge_of_N2 e.L e.hlin (msdp (msdp (hfx_mem c)).1).1).1)
     have hfy_nx : ∀ c : ↑Cy', fy c ≠ x := fun c hEq => by
       by_cases hL : ({x, y} : (Finset (Fin 13))) ∈ e.L
       · exact (msdp (hfy_mem c)).2 (mul_ _ (mur_ _ (by rw [if_pos hL, hEq]; exact mss _)))
       · exact hL (by rw [pair_comm]; exact hEq ▸ (edge_of_N2 e.L e.hlin (msdp (msdp (hfy_mem c)).1).1).1)
     obtain ⟨Nb, h1, h2, h3, h4, h5, h6, h7, h8, h9, _, hmem⟩ :=
       mk_nb_two e R' hxy Cx' Cy' (hCx'.trans hCxR) (hCy'.trans hCyR)
         (fun c hc => hxS c (hCx' hc)) (fun c hc => hyS c (hCy' hc)) c0_opt
         (fun c h => let ⟨hin, hL, hd, hnx, hny⟩ := hc0_ok c h; ⟨hCxR (minp hin).1, hL, hd, hnx, hny⟩)
         fx hfx_inj (fun c => (msdp (hfx_mem c)).1) hfx_ny
         fy hfy_inj (fun c => (msdp (hfy_mem c)).1) hfy_nx hdj
     refine ⟨Nb, h1, h2, h3, h4, h5, fun c hc => ?_, fun c hc => ?_, h9, fun hfv c hm => ?_, fun hfv c hm => ?_, fun c hc z hz hxz => ?_, fun c hc z hz hyz => ?_, fun c z hz => ?_⟩
     · rcases hcx_cov c hc with h | h; exact h7 c h; exact ⟨{x, y}, h6 c h, mis _ _⟩
     · rcases hcy_cov c hc with h | h; exact h8 c h; exact ⟨{x, y}, h6 c h, mim (mss _)⟩
     · rcases hmem c {v, x} hm with ⟨_, hEq⟩ | ⟨h, hEq⟩ | ⟨h, hEq⟩
       · have hv_in : v ∈ ({x, y} : (Finset (Fin 13))) := hEq.symm ▸ mis _ _
         rcases mimp hv_in with h' | h'; exact hvx h'; exact hvy (msmp h')
       · have hv_in : v ∈ ({x, fx ⟨c, h⟩} : (Finset (Fin 13))) := hEq.symm ▸ mis _ _
         rcases mimp hv_in with h' | h'; exact hvx h'
         exact (msdp (hfx_mem ⟨c, h⟩)).2 (mul_ _ (mul_ _ (by rw [if_pos hfv, ← msmp h']; exact mss _)))
       · have hx_in : x ∈ ({y, fy ⟨c, h⟩} : (Finset (Fin 13))) := hEq.symm ▸ mim (mss _)
         rcases mimp hx_in with h' | h'; exact hxy h'; exact hfy_nx ⟨c, h⟩ (msmp h').symm
     · rcases hmem c {v, y} hm with ⟨_, hEq⟩ | ⟨h, hEq⟩ | ⟨h, hEq⟩
       · have hv_in : v ∈ ({x, y} : (Finset (Fin 13))) := hEq.symm ▸ mis _ _
         rcases mimp hv_in with h' | h'; exact hvx h'; exact hvy (msmp h')
       · have hy_in : y ∈ ({x, fx ⟨c, h⟩} : (Finset (Fin 13))) := hEq.symm ▸ mim (mss _)
         rcases mimp hy_in with h' | h'; exact hxy h'.symm; exact hfx_ny ⟨c, h⟩ (msmp h').symm
       · have hv_in : v ∈ ({y, fy ⟨c, h⟩} : (Finset (Fin 13))) := hEq.symm ▸ mis _ _
         rcases mimp hv_in with h' | h'; exact hvy h'
         exact (msdp (hfy_mem ⟨c, h⟩)).2 (mul_ _ (mul_ _ (by rw [if_pos hfv, ← msmp h']; exact mss _)))
     · rcases hmem c z hz with ⟨hc0, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩
       · rw [hbx_priv c (hc0_ok c hc0).1]; exact disjoint_empty_right _
       · refine dlp fun w hw1 hw2 => ?_
         rcases mimp hw1 with rfl | hw1'
         · exact hx_nb c hc hw2
         · rw [msmp hw1'] at hw2
           exact (msdp (hfx_mem ⟨c, h⟩)).2 (mur_ _ hw2)
       · rcases mimp hxz with h' | h'; exact absurd h' hxy; exact absurd (msmp h').symm (hfy_nx ⟨c, h⟩)
     · rcases hmem c z hz with ⟨hc0, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩
       · rw [hby_priv c (hc0_ok c hc0).1]; exact disjoint_empty_right _
       · rcases mimp hyz with h' | h'; exact absurd h' hxy.symm; exact absurd (msmp h').symm (hfx_ny ⟨c, h⟩)
       · refine dlp fun w hw1 hw2 => ?_
         rcases mimp hw1 with rfl | hw1'
         · exact hy_nb c hc hw2
         · rw [msmp hw1'] at hw2
           exact (msdp (hfy_mem ⟨c, h⟩)).2 (mur_ _ hw2)
     · rcases hmem c z hz with ⟨hc0, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩
       · exact ⟨fun _ => (minp (hc0_ok c hc0).1).1, fun _ => (minp (hc0_ok c hc0).1).2⟩
       · exact ⟨fun _ => hCx' h, fun hyz => by
           rcases mimp hyz with h' | h'; exact absurd h' hxy.symm; exact absurd (msmp h').symm (hfx_ny ⟨c, h⟩)⟩
       · exact ⟨fun hxz => by
           rcases mimp hxz with h' | h'; exact absurd h' hxy; exact absurd (msmp h').symm (hfy_nx ⟨c, h⟩),
           fun _ => hCy' h⟩
 by_cases hLxy : ({x, y} : (Finset (Fin 13))) ∈ e.L
 ·
   have solve_peel : ∀ (c_xy : Fin 7) (hcxy_in : c_xy ∈ Cx ∩ Cy),
       (∃ (fx : ↑(Cx.erase c_xy) -> Fin 13) (fy : ↑(Cy.erase c_xy) -> Fin 13),
         Function.Injective fx /\ (∀ c, fx c ∈ Ux' c.1) /\
         Function.Injective fy /\ (∀ c, fy c ∈ Uy' c.1) /\
         ∀ (c : Fin 7) (hx' : c ∈ Cx.erase c_xy) (hy' : c ∈ Cy.erase c_xy), fx ⟨c, hx'⟩ ≠ fy ⟨c, hy'⟩) ->
       ∃ Nb : Fin 7 -> Finset (Finset (Fin 13)),
         (∀ c, Nb c ⊆ e.L.filter fun z => z.card = 2) /\
         (∀ c, ∀ e₁ ∈ Nb c, ∀ e₂ ∈ Nb c, e₁ ≠ e₂ -> Disjoint e₁ e₂) /\
         (∀ c, ∀ z ∈ Nb c, Disjoint z (e.S c)) /\
         (∀ c₁ c₂, c₁ ≠ c₂ -> Disjoint (Nb c₁) (Nb c₂)) /\
         (∀ c, c ∉ R' -> Nb c = ∅) /\
         (∀ c ∈ Cx, ∃ z ∈ Nb c, x ∈ z) /\
         (∀ c ∈ Cy, ∃ z ∈ Nb c, y ∈ z) /\
         (∀ c, ∀ z ∈ Nb c, x ∈ z \/ y ∈ z) /\
         (forb_vx = true -> ∀ c, ({v, x} : (Finset (Fin 13))) ∉ Nb c) /\
         (forb_vy = true -> ∀ c, ({v, y} : (Finset (Fin 13))) ∉ Nb c) /\
         (∀ c ∈ Cx, ∀ z ∈ Nb c, x ∈ z -> Disjoint z (bad_x c)) /\
         (∀ c ∈ Cy, ∀ z ∈ Nb c, y ∈ z -> Disjoint z (bad_y c)) /\
         (∀ c, ∀ z ∈ Nb c, (x ∈ z -> c ∈ Cx) /\ (y ∈ z -> c ∈ Cy)) :=
     fun c_xy hcxy_in ⟨fx, fy, h1, h2, h3, h4, h5⟩ => by
       have hcxy_x := (minp hcxy_in).1; have hcxy_y := (minp hcxy_in).2
       have hdj_xy : Disjoint ({x, y} : (Finset (Fin 13))) (e.S c_xy) := dlp fun w hw hwS => by
         rcases mimp hw with rfl | hw'; exact hxS c_xy hcxy_x hwS
         rw [msmp hw'] at hwS; exact hyS c_xy hcxy_y hwS
       exact mk_out (some c_xy) (Cx.erase c_xy) (Cy.erase c_xy) (esub _ _) (esub _ _)
         (fun c h => by have hEq : c = c_xy := Option.some.inj h.symm; subst hEq; exact ⟨hcxy_in, hLxy, hdj_xy, nmer _ _, nmer _ _⟩)
         (fun c hc => by by_cases h : c = c_xy; exact Or.inr (h ▸ rfl); exact Or.inl (memr ⟨h, hc⟩))
         (fun c hc => by by_cases h : c = c_xy; exact Or.inr (h ▸ rfl); exact Or.inl (memr ⟨h, hc⟩))
         fx fy h1 h2 h3 h4 h5
   rcases hsum_both with ⟨hsx, hsy⟩ | ⟨hsx, hsy⟩ | ⟨hsx, hsy⟩
   · have hpick : ∃ c_xy ∈ Cx ∩ Cy, ∀ c ∈ (Cx.erase c_xy) ∩ (Cy.erase c_xy), ¬ (Ux' c = Uy' c /\ (Ux' c).card = 1) := by
       have hcases : (forb_vy = false \/ 9 <= e.d2 y) \/ (forb_vx = false \/ 9 <= e.d2 x) := by
         rcases hno_both_forb with h | h | ⟨_, h | h⟩
         · exact Or.inr (Or.inl h)
         · exact Or.inl (Or.inl h)
         · exact Or.inr (Or.inr h)
         · exact Or.inl (Or.inr h)
       rcases hcases with hy_ok | hx_ok
       · obtain ⟨c_xy, hcxy_in, hcxy_min⟩ := exists_min_image (Cx ∩ Cy) (fun c => (Uy' c).card) hsh1
         refine ⟨c_xy, hcxy_in, fun c hc ⟨hEq, hc1⟩ => ?_⟩
         have hc_in : c ∈ Cx ∩ Cy := minr ⟨mme (minp hc).1, mme (minp hc).2⟩
         have hmin := hcxy_min c hc_in
         have hu := hUy'_pair c_xy (minp hcxy_in).2 c (minp hc_in).2 (memp (minp hc).2).1.symm
         have hbx1 := hby_priv c_xy hcxy_in; have hbx2 := hby_priv c hc_in
         rw [hbx1, hbx2, card_empty] at hu
         have hUyc : (Uy' c).card = 1 := hEq ▸ hc1
         have hle := cul (Uy' c_xy) (Uy' c)
         rw [if_pos hLxy] at hFy_c
         rcases hy_ok with hfvy | hdy9
         · rw [hfvy] at hFy_c; simp only [Bool.false_eq_true, ↓reduceIte] at hFy_c; omega
         · split_ifs at hFy_c <;> omega
       · obtain ⟨c_xy, hcxy_in, hcxy_min⟩ := exists_min_image (Cx ∩ Cy) (fun c => (Ux' c).card) hsh1
         refine ⟨c_xy, hcxy_in, fun c hc ⟨_, hc1⟩ => ?_⟩
         have hc_in : c ∈ Cx ∩ Cy := minr ⟨mme (minp hc).1, mme (minp hc).2⟩
         have hmin := hcxy_min c hc_in
         have hu := hUx'_pair c_xy (minp hcxy_in).1 c (minp hc_in).1 (memp (minp hc).1).1.symm
         have hbx1 := hbx_priv c_xy hcxy_in; have hbx2 := hbx_priv c hc_in
         rw [hbx1, hbx2, card_empty] at hu
         have hle := cul (Ux' c_xy) (Ux' c)
         rw [if_pos hLxy] at hFx_c
         rcases hx_ok with hfvx | hdx9
         · rw [hfvx] at hFx_c; simp only [Bool.false_eq_true, ↓reduceIte] at hFx_c; omega
         · split_ifs at hFx_c <;> omega
     obtain ⟨c_xy, hcxy_in, hno_eq1'⟩ := hpick
     have hcxy_x := (minp hcxy_in).1; have hcxy_y := (minp hcxy_in).2
     refine solve_peel c_xy hcxy_in (hall_two_general (Cx.erase c_xy) (Cy.erase c_xy) Ux' Uy'
       (fun c hc => hbx_ok c (mme hc))
       (fun c1 h1 c2 h2 hne => by
         have h1' := mme h1; have h2' := mme h2
         have := hUx'_pair c1 h1' c2 h2' hne; have := hbad_sum_le Cx bad_x hbx_card c1 h1' c2 h2' hne
         rw [if_pos hLxy] at hFx_c; rw [ceom hcxy_x]; omega)
       (fun c hc => hby_ok c (mme hc))
       (fun c1 h1 c2 h2 hne => by
         have h1' := mme h1; have h2' := mme h2
         have := hUy'_pair c1 h1' c2 h2' hne; have := hbad_sum_le Cy bad_y hby_card c1 h1' c2 h2' hne
         rw [if_pos hLxy] at hFy_c; rw [ceom hcxy_y]; omega)
       hno_eq1')
   · obtain ⟨c_xy, hcxy_in, hcxy_min⟩ := exists_min_image (Cx ∩ Cy) (fun c => (Uy' c).card) hsh1
     have hcxy_x := (minp hcxy_in).1; have hcxy_y := (minp hcxy_in).2
     have hUy'_ge2 : ∀ c ∈ (Cx.erase c_xy) ∩ (Cy.erase c_xy), 2 <= (Uy' c).card := fun c hc => by
       have hc_in : c ∈ Cx ∩ Cy := minr ⟨mme (minp hc).1, mme (minp hc).2⟩
       have hmin := hcxy_min c hc_in
       have hu := hUy'_pair c_xy hcxy_y c (minp hc_in).2 (memp (minp hc).2).1.symm
       have hb := hbad_sum_le Cy bad_y hby_card c_xy hcxy_y c (minp hc_in).2 (memp (minp hc).2).1.symm
       rw [if_pos hLxy] at hFy_c; have := cul (Uy' c_xy) (Uy' c); omega
     refine solve_peel c_xy hcxy_in (hall_two_vertex_match_slack2 (Cx.erase c_xy) (Cy.erase c_xy) Ux' Uy'
       (fun c hc => hbx_ok c (mme hc))
       (fun c1 h1 c2 h2 hne => by
         have h1' := mme h1; have h2' := mme h2
         have := hUx'_pair c1 h1' c2 h2' hne; have := hbad_sum_le Cx bad_x hbx_card c1 h1' c2 h2' hne
         rw [if_pos hLxy] at hFx_c; rw [ceom hcxy_x]; omega)
       (fun c hc => hby_ok c (mme hc)) hUy'_ge2
       (fun c1 h1 c2 h2 hne => by
         have h1' := mme h1; have h2' := mme h2
         have := hUy'_pair c1 h1' c2 h2' hne; have := hbad_sum_le Cy bad_y hby_card c1 h1' c2 h2' hne
         rw [if_pos hLxy] at hFy_c; rw [ceom hcxy_y]; omega))
   · obtain ⟨c_xy, hcxy_in, hcxy_min⟩ := exists_min_image (Cx ∩ Cy) (fun c => (Ux' c).card) hsh1
     have hcxy_x := (minp hcxy_in).1; have hcxy_y := (minp hcxy_in).2
     have hUx'_ge2 : ∀ c ∈ (Cy.erase c_xy) ∩ (Cx.erase c_xy), 2 <= (Ux' c).card := fun c hc => by
       have hc_in : c ∈ Cx ∩ Cy := minr ⟨mme (minp hc).2, mme (minp hc).1⟩
       have hmin := hcxy_min c hc_in
       have hu := hUx'_pair c_xy hcxy_x c (minp hc_in).1 (memp (minp hc).2).1.symm
       have hb := hbad_sum_le Cx bad_x hbx_card c_xy hcxy_x c (minp hc_in).1 (memp (minp hc).2).1.symm
       rw [if_pos hLxy] at hFx_c; have := cul (Ux' c_xy) (Ux' c); omega
     obtain ⟨fy, fx, h1, h2, h3, h4, h5⟩ := hall_two_vertex_match_slack2 (Cy.erase c_xy) (Cx.erase c_xy) Uy' Ux'
       (fun c hc => hby_ok c (mme hc))
       (fun c1 h1 c2 h2 hne => by
         have h1' := mme h1; have h2' := mme h2
         have := hUy'_pair c1 h1' c2 h2' hne; have := hbad_sum_le Cy bad_y hby_card c1 h1' c2 h2' hne
         rw [if_pos hLxy] at hFy_c; rw [ceom hcxy_y]; omega)
       (fun c hc => hbx_ok c (mme hc)) hUx'_ge2
       (fun c1 h1 c2 h2 hne => by
         have h1' := mme h1; have h2' := mme h2
         have := hUx'_pair c1 h1' c2 h2' hne; have := hbad_sum_le Cx bad_x hbx_card c1 h1' c2 h2' hne
         rw [if_pos hLxy] at hFx_c; rw [ceom hcxy_x]; omega)
     exact solve_peel c_xy hcxy_in ⟨fx, fy, h3, h4, h1, h2, fun c hx' hy' => (h5 c hy' hx').symm⟩
 ·
   have hmatch : ∃ (fx : ↑Cx -> Fin 13) (fy : ↑Cy -> Fin 13),
       Function.Injective fx /\ (∀ c, fx c ∈ Ux' c.1) /\
       Function.Injective fy /\ (∀ c, fy c ∈ Uy' c.1) /\
       ∀ (c : Fin 7) (hx' : c ∈ Cx) (hy' : c ∈ Cy), fx ⟨c, hx'⟩ ≠ fy ⟨c, hy'⟩ := by
     rcases hsum_both with ⟨hsx, hsy⟩ | ⟨hsx, hsy⟩ | ⟨hsx, hsy⟩
     · have hno_eq1' : ∀ c ∈ Cx ∩ Cy, ¬ (Ux' c = Uy' c /\ (Ux' c).card = 1) := fun c hc ⟨hEq, hc1⟩ => by
         rcases hno_both_forb with hfvx | hfvy | ⟨hL', _⟩
         · have hFx0 : Fx = ∅ := by dsimp only [Fx]; rw [if_neg (by simp [hfvx]), if_neg hLxy, empty_union]
           have h2 := hx2 c (minp hc).1
           have huc := card_N2_sdiff_eq_avail e.L e.hlin x (e.S c) (hxS c (minp hc).1)
           dsimp only [Ux'] at hc1; rw [hFx0, hbx_priv c hc, empty_union, sdiff_empty] at hc1
           change (U x c).card = e.avail x c at huc; omega
         · have hFy0 : Fy = ∅ := by dsimp only [Fy]; rw [if_neg (by simp [hfvy]), if_neg hLxy, empty_union]
           have h2 := hy2 c (minp hc).2
           have huc := card_N2_sdiff_eq_avail e.L e.hlin y (e.S c) (hyS c (minp hc).2)
           rw [hEq] at hc1; dsimp only [Uy'] at hc1; rw [hFy0, hby_priv c hc, empty_union, sdiff_empty] at hc1
           change (U y c).card = e.avail y c at huc; omega
         · exact hLxy hL'
       exact hall_two_general Cx Cy Ux' Uy' hbx_ok
         (fun c1 h1 c2 h2 hne => by
           have := hUx'_pair c1 h1 c2 h2 hne; have := hbad_sum_le Cx bad_x hbx_card c1 h1 c2 h2 hne
           rw [if_neg hLxy] at hFx_c; omega)
         hby_ok
         (fun c1 h1 c2 h2 hne => by
           have := hUy'_pair c1 h1 c2 h2 hne; have := hbad_sum_le Cy bad_y hby_card c1 h1 c2 h2 hne
           rw [if_neg hLxy] at hFy_c; omega) hno_eq1'
     · have hFy0 : Fy = ∅ := by
         have hfvy : forb_vy = false := by cases forb_vy; rfl; simp at hsy
         dsimp only [Fy]; rw [if_neg (by simp [hfvy]), if_neg hLxy, empty_union]
       exact hall_two_vertex_match_slack2 Cx Cy Ux' Uy' hbx_ok
         (fun c1 h1 c2 h2 hne => by
           have := hUx'_pair c1 h1 c2 h2 hne; have := hbad_sum_le Cx bad_x hbx_card c1 h1 c2 h2 hne
           rw [if_neg hLxy] at hFx_c; omega)
         hby_ok
         (fun c hc => by
           have h2 := hy2 c (minp hc).2
           have huc := card_N2_sdiff_eq_avail e.L e.hlin y (e.S c) (hyS c (minp hc).2)
           dsimp only [Uy']; rw [hFy0, hby_priv c hc, empty_union, sdiff_empty]; change (U y c).card = e.avail y c at huc; omega)
         (fun c1 h1 c2 h2 hne => by
           have := hUy'_pair c1 h1 c2 h2 hne; have := hbad_sum_le Cy bad_y hby_card c1 h1 c2 h2 hne
           rw [if_neg hLxy] at hFy_c; omega)
     · have hFx0 : Fx = ∅ := by
         have hfvx : forb_vx = false := by cases forb_vx; rfl; simp at hsx
         dsimp only [Fx]; rw [if_neg (by simp [hfvx]), if_neg hLxy, empty_union]
       obtain ⟨fy, fx, h1, h2, h3, h4, h5⟩ := hall_two_vertex_match_slack2 Cy Cx Uy' Ux' hby_ok
         (fun c1 h1 c2 h2 hne => by
           have := hUy'_pair c1 h1 c2 h2 hne; have := hbad_sum_le Cy bad_y hby_card c1 h1 c2 h2 hne
           rw [if_neg hLxy] at hFy_c; omega)
         hbx_ok
         (fun c hc => by
           have h2 := hx2 c (minp hc).2
           have huc := card_N2_sdiff_eq_avail e.L e.hlin x (e.S c) (hxS c (minp hc).2)
           dsimp only [Ux']; rw [hFx0, hbx_priv c (inter_comm Cy Cx ▸ hc), empty_union, sdiff_empty]; change (U x c).card = e.avail x c at huc; omega)
         (fun c1 h1 c2 h2 hne => by
           have := hUx'_pair c1 h1 c2 h2 hne; have := hbad_sum_le Cx bad_x hbx_card c1 h1 c2 h2 hne
           rw [if_neg hLxy] at hFx_c; omega)
       exact ⟨fx, fy, h3, h4, h1, h2, fun c hx' hy' => (h5 c hy' hx').symm⟩
   obtain ⟨fx, fy, h1, h2, h3, h4, h5⟩ := hmatch
   exact mk_out none Cx Cy Subset.rfl Subset.rfl (fun _ h => absurd h (by simp))
     (fun _ hc => Or.inl hc) (fun _ hc => Or.inl hc) fx fy h1 h2 h3 h4 h5
set_option maxHeartbeats 1200000 in
private lemma branchB_match_three_deg2_av1_eq (e : P3Env)
   {cL : Fin 7} (hrest : ∀ c : Fin 7, c ≠ cL -> e.m c = 2 /\ 6 <= e.w c /\ e.w c <= 8 /\ cap1 e c = 2)
   (A : Fin 7 -> (Finset (Fin 13))) (hAsub : ∀ c, A c ⊆ e.P) (hAcap : ∀ c, (A c).card <= cap1 e c)
   {v p q : Fin 13} (hvp : v ≠ p) (hvq : v ≠ q) (hpq : p ≠ q)
   (hPeq : e.P = {v, p, q})
   {c1 c2 : Fin 7} (hc12 : c1 ≠ c2) (hc1R : c1 ∈ univ.erase cL) (hc2R : c2 ∈ univ.erase cL)
   (hvA1 : v ∈ A c1) (hvA2 : v ∈ A c2)
   (hCv_pair : ((univ.erase cL).filter fun c => v ∈ A c) = {c1, c2})
   (hvS1 : v ∉ e.S c1) (hvS2 : v ∉ e.S c2)
   (hp2 : ∀ c ∈ (univ.erase cL).filter fun c => p ∈ A c, 2 <= e.avail p c)
   (hq2 : ∀ c ∈ (univ.erase cL).filter fun c => q ∈ A c, 2 <= e.avail q c)
   (hCp_sl : ((univ.erase cL).filter fun c => p ∈ A c).card + 2 <= e.d2 p - 4)
   (hCq_sl : ((univ.erase cL).filter fun c => q ∈ A c).card + 2 <= e.d2 q - 4)
   (hdp8 : 8 <= e.d2 p) (hdq8 : 8 <= e.d2 q)
   (hsh2 : 2 <= (((univ.erase cL).filter fun c => p ∈ A c) ∩ ((univ.erase cL).filter fun c => q ∈ A c)).card)
   (hUv1_eq : (((e.L.filter fun z => z.card = 2 /\ v ∈ z).biUnion fun z => z.erase v) \ e.S c1) = {p})
   (hUv2_er_ge2 : 2 <= ((((e.L.filter fun z => z.card = 2 /\ v ∈ z).biUnion fun z => z.erase v) \ e.S c2).erase p).card) :
   ∃ N_base : Fin 7 -> Finset (Finset (Fin 13)),
     (∀ c, N_base c ⊆ e.L.filter fun z => z.card = 2) /\
     (∀ c, ∀ e₁ ∈ N_base c, ∀ e₂ ∈ N_base c, e₁ ≠ e₂ -> Disjoint e₁ e₂) /\
     (∀ c, ∀ z ∈ N_base c, Disjoint z (e.S c)) /\
     (∀ c₁ c₂, c₁ ≠ c₂ -> Disjoint (N_base c₁) (N_base c₂)) /\
     (∀ c, c ∉ (univ.erase cL) -> N_base c = ∅) /\
     (∀ c ∈ (univ.erase cL), ∀ w ∈ A c, ∃ z ∈ N_base c, w ∈ z) := by
 let R := (univ : Finset (Fin 7)).erase cL
 let Cp := R.filter fun c => p ∈ A c
 let Cq := R.filter fun c => q ∈ A c
 let N2 : Fin 13 -> (Finset (Fin 13)) := fun w => (e.L.filter fun z => z.card = 2 /\ w ∈ z).biUnion fun z => z.erase w
 let U : Fin 13 -> Fin 7 -> (Finset (Fin 13)) := fun w c => N2 w \ e.S c
 change Cp.card + 2 <= e.d2 p - 4 at hCp_sl
 change Cq.card + 2 <= e.d2 q - 4 at hCq_sl
 change 2 <= (Cp ∩ Cq).card at hsh2
 change U v c1 = {p} at hUv1_eq
 change 2 <= ((U v c2).erase p).card at hUv2_er_ge2
 have hRm2 : ∀ c ∈ R, e.m c = 2 := fun c hc => (hrest c (memp hc).1).1
 have hAcap2 : ∀ c ∈ R, (A c).card <= 2 := fun c hc => by have := hAcap c; rw [(hrest c (memp hc).1).2.2.2] at this; exact this
 have hCpR : Cp ⊆ R := fsub _ _
 have hCqR : Cq ⊆ R := fsub _ _
 have hpS : ∀ c ∈ Cp, p ∉ e.S c := fun c hc => not_mem_S_of_avail_pos e.L (e.S c) p (show 1 <= e.avail p c by have := hp2 c hc; omega)
 have hqS : ∀ c ∈ Cq, q ∉ e.S c := fun c hc => not_mem_S_of_avail_pos e.L (e.S c) q (show 1 <= e.avail q c by have := hq2 c hc; omega)
 have hU_card : ∀ w c, 1 <= e.avail w c -> (U w c).card = e.avail w c := fun w c hav =>
   card_N2_sdiff_eq_avail e.L e.hlin w (e.S c) (not_mem_S_of_avail_pos e.L (e.S c) w hav)
 have hU_card2 : ∀ {w : Fin 13} {Cw : Finset (Fin 7)}, (∀ c ∈ Cw, 2 <= e.avail w c) -> ∀ c ∈ Cw, 2 <= (U w c).card :=
   fun {w Cw} hw2 c hc => by rw [hU_card w c (by have := hw2 c hc; omega)]; exact hw2 c hc
 have hU_pair : ∀ w ca cb, ca ∈ R -> cb ∈ R -> ca ≠ cb -> e.d2 w - 4 <= (U w ca ∪ U w cb).card := fun w ca cb h1 h2 hne => by
   have h := p3_union_pair e w ca cb hne; rw [hRm2 ca h1, hRm2 cb h2] at h; exact h
 have hU_of_L : ∀ {w u : Fin 13} {c : Fin 7}, ({w, u} : (Finset (Fin 13))) ∈ e.L -> u ∉ e.S c -> w ≠ u -> u ∈ U w c :=
   fun {w u c} hL huS hne => msdr ⟨mbur ⟨{w, u}, mfr ⟨hL, cpair hne, mis _ _⟩,
     memr ⟨hne.symm, mim (mss _)⟩⟩, huS⟩
 have hnotU_of_notL : ∀ {w u : Fin 13}, ({w, u} : (Finset (Fin 13))) ∉ e.L -> ∀ c, u ∉ U w c :=
   fun {w u} hnL c hu => hnL (edge_of_N2 e.L e.hlin (msdp hu).1).1
 have hnc_sh : ∀ {c : Fin 7}, c ∈ R -> v ∈ A c -> c ∉ Cp ∩ Cq := fun {c} hcR hvA hsh => by
   have hsub : ({v, p, q} : (Finset (Fin 13))) ⊆ A c :=
     isub hvA (isub (mfp (minp hsh).1).2 (ssir (mfp (minp hsh).2).2))
   have hc3 : ({v, p, q} : (Finset (Fin 13))).card = 3 := by
     rw [cinm (by simp only [mem_insert, mem_singleton, hvp, hvq, or_self, not_false_eq_true]), cpair hpq]
   have := clc hsub; have := hAcap2 c hcR; omega
 have hc1_nsh : c1 ∉ Cp ∩ Cq := hnc_sh hc1R hvA1
 have hc2_nsh : c2 ∉ Cp ∩ Cq := hnc_sh hc2R hvA2
 have hpU1 : p ∈ U v c1 := hUv1_eq ▸ mss p
 have hc1q_nLvq : c1 ∈ Cq -> ({v, q} : (Finset (Fin 13))) ∉ e.L := fun hc1q hLvq => by
   have hqU1 : q ∈ U v c1 := hU_of_L hLvq (hqS c1 hc1q) hvq
   rw [hUv1_eq, mem_singleton] at hqU1; exact hpq hqU1.symm
 let Cp' := Cp.erase c1
 have hsh_p'q : Cp' ∩ Cq = Cp ∩ Cq := by
   ext c; simp only [Cp', mem_inter, mem_erase]
   exact ⟨fun ⟨⟨_, h1⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨fun h => hc1_nsh (h ▸ minr ⟨h1, h2⟩), h1⟩, h2⟩⟩
 have hCp'_sl : Cp'.card + 2 <= e.d2 p - 4 := by have := clc (esub c1 Cp); dsimp only [Cp']; omega
 let W2 : (Finset (Fin 13)) := ((U v c2).erase p).erase q
 have hW2_pos : 1 <= W2.card := by
   dsimp only [W2]; by_cases hm : q ∈ (U v c2).erase p; rw [ceom hm]; omega; rw [eenm hm]; omega
 have add_v_pz : ∀ (Nb : Fin 7 -> Finset (Finset (Fin 13))) (z2 : Fin 13),
     z2 ≠ p -> z2 ∈ U v c2 ->
     (∀ c, Nb c ⊆ e.L.filter fun z => z.card = 2) ->
     (∀ c, ∀ e₁ ∈ Nb c, ∀ e₂ ∈ Nb c, e₁ ≠ e₂ -> Disjoint e₁ e₂) ->
     (∀ c, ∀ z ∈ Nb c, Disjoint z (e.S c)) ->
     (∀ c₁ c₂, c₁ ≠ c₂ -> Disjoint (Nb c₁) (Nb c₂)) ->
     (∀ c, c ∉ R -> Nb c = ∅) ->
     (∀ c ∈ Cp', ∃ z ∈ Nb c, p ∈ z) ->
     (∀ c ∈ Cq, (c = c2 /\ z2 = q) \/ ∃ z ∈ Nb c, q ∈ z) ->
     (∀ z ∈ Nb c1, Disjoint ({v, p} : (Finset (Fin 13))) z) ->
     (∀ z ∈ Nb c2, Disjoint ({v, z2} : (Finset (Fin 13))) z) ->
     (∀ c, ({v, p} : (Finset (Fin 13))) ∉ Nb c) -> (∀ c, ({v, z2} : (Finset (Fin 13))) ∉ Nb c) ->
     ∃ N_base : Fin 7 -> Finset (Finset (Fin 13)),
       (∀ c, N_base c ⊆ e.L.filter fun z => z.card = 2) /\
       (∀ c, ∀ e₁ ∈ N_base c, ∀ e₂ ∈ N_base c, e₁ ≠ e₂ -> Disjoint e₁ e₂) /\
       (∀ c, ∀ z ∈ N_base c, Disjoint z (e.S c)) /\
       (∀ c₁ c₂, c₁ ≠ c₂ -> Disjoint (N_base c₁) (N_base c₂)) /\
       (∀ c, c ∉ R -> N_base c = ∅) /\
       (∀ c ∈ R, ∀ w ∈ A c, ∃ z ∈ N_base c, w ∈ z) :=
   fun Nb z2 hz2p hz2U h1 h2 h3 h4 h5 hcp' hcq hdj1 hdj2 hnu1 hnu2 => by
     obtain ⟨hL1, _, _⟩ := edge_of_N2 e.L e.hlin (msdp hpU1).1
     obtain ⟨hL2, _, hz2_nv⟩ := edge_of_N2 e.L e.hlin (msdp hz2U).1
     have hdjS1 : Disjoint ({v, p} : (Finset (Fin 13))) (e.S c1) := dlp fun w hw hwS => by
       rcases mimp hw with rfl | hw'; exact hvS1 hwS; rw [msmp hw'] at hwS; exact (msdp hpU1).2 hwS
     have hdjS2 : Disjoint ({v, z2} : (Finset (Fin 13))) (e.S c2) := dlp fun w hw hwS => by
       rcases mimp hw with rfl | hw'; exact hvS2 hwS; rw [msmp hw'] at hwS; exact (msdp hz2U).2 hwS
     obtain ⟨Nb1, a1, a2, a3, a4, a5, hsub1, hm1, hdef1⟩ :=
       add_edge_to_color e R Nb h1 h2 h3 h4 h5 hc1R hvp hL1 hdjS1 hdj1 hnu1
     have hne_edges : ({v, z2} : (Finset (Fin 13))) ≠ {v, p} := fun hEq => by
       have hm : z2 ∈ ({v, p} : (Finset (Fin 13))) := hEq ▸ mim (mss _)
       rcases mimp hm with h | h; exact hz2_nv h; exact hz2p (msmp h)
     obtain ⟨Nb2, b1, b2, b3, b4, b5, hsub2, hm2, _⟩ :=
       add_edge_to_color e R Nb1 a1 a2 a3 a4 a5 hc2R hz2_nv.symm hL2 hdjS2
         (fun z hz => by rw [hdef1 c2, if_neg hc12.symm] at hz; exact hdj2 z hz)
         (fun c hmem => by
           rw [hdef1 c] at hmem; split_ifs at hmem with hc
           · rcases mimp hmem with h | h; exact hne_edges h; exact hnu2 c h
           · exact hnu2 c hmem)
     refine ⟨Nb2, b1, b2, b3, b4, b5, fun c hcR w hwA => ?_⟩
     have hwP : w ∈ ({v, p, q} : (Finset (Fin 13))) := hPeq ▸ hAsub c hwA
     rcases mimp hwP with hwv | hw'
     · rw [hwv] at hwA ⊢
       have hcv : c ∈ ({c1, c2} : Finset (Fin 7)) := hCv_pair ▸ mfr ⟨hcR, hwA⟩
       rcases mimp hcv with hc1' | hc'
       · rw [hc1']; exact ⟨({v, p} : (Finset (Fin 13))), hsub2 c1 hm1, mis _ _⟩
       · rw [msmp hc']; exact ⟨({v, z2} : (Finset (Fin 13))), hm2, mis _ _⟩
     · rcases mimp hw' with hwp | hw''
       · rw [hwp] at hwA ⊢
         by_cases h1c : c = c1
         · exact ⟨({v, p} : (Finset (Fin 13))), hsub2 c (h1c ▸ hm1), mim (mss _)⟩
         · obtain ⟨z, hz, hpz⟩ := hcp' c (memr ⟨h1c, mfr ⟨hcR, hwA⟩⟩)
           exact ⟨z, hsub2 c (hsub1 c hz), hpz⟩
       · rw [msmp hw''] at hwA ⊢
         rcases hcq c (mfr ⟨hcR, hwA⟩) with ⟨hc2', hz2q'⟩ | ⟨z, hz, hqz⟩
         · rw [hc2']; exact ⟨({v, q} : (Finset (Fin 13))), hz2q' ▸ hm2, mim (mss _)⟩
         · exact ⟨z, hsub2 c (hsub1 c hz), hqz⟩
 by_cases hc2q : c2 ∈ Cq
 ·
   have hc2_np : c2 ∉ Cp := fun h => hc2_nsh (minr ⟨h, hc2q⟩)
   have hCq_ge3 : 3 <= Cq.card := by
     have := clc (isub hc2q (inter_subset_right : Cp ∩ Cq ⊆ Cq)); rw [cinm hc2_nsh] at this; omega
   have hdq9 : 9 <= e.d2 q := by omega
   by_cases hqU2 : q ∈ U v c2
   ·
     have hLvq : ({v, q} : (Finset (Fin 13))) ∈ e.L := (edge_of_N2 e.L e.hlin (msdp hqU2).1).1
     have hc1_nq : c1 ∉ Cq := fun h => hc1q_nLvq h hLvq
     let Cq' := Cq.erase c2
     have hCq'_card : Cq'.card = Cq.card - 1 := ceom hc2q
     have hsh_p'q' : Cp' ∩ Cq' = Cp ∩ Cq := by
       ext c; simp only [Cp', Cq', mem_inter, mem_erase]
       exact ⟨fun ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨fun h => hc1_nsh (h ▸ minr ⟨h1, h2⟩), h1⟩, ⟨fun h => hc2_nsh (h ▸ minr ⟨h1, h2⟩), h2⟩⟩⟩
     by_cases hLpq : ({p, q} : (Finset (Fin 13))) ∈ e.L
     · by_cases hcb1 : ∃ c_bad1 ∈ Cp', U p c_bad1 = {v, q}
       · obtain ⟨c_bad1, hcb1_p', hUp_cb1⟩ := hcb1
         have hcb1_p : c_bad1 ∈ Cp := mme hcb1_p'
         have hcb1_ne1 : c_bad1 ≠ c1 := (memp hcb1_p').1
         have hcb1_ne2 : c_bad1 ≠ c2 := fun h => hc2_np (h ▸ hcb1_p)
         have hcb1_R : c_bad1 ∈ R := hCpR hcb1_p
         have hq_nScb1 : q ∉ e.S c_bad1 := (msdp (hUp_cb1 ▸ mim (mss q) : q ∈ U p c_bad1)).2
         have hdj_pqcb1 : Disjoint ({p, q} : (Finset (Fin 13))) (e.S c_bad1) := dlp fun w hw hwS => by
           rcases mimp hw with rfl | hw'; exact hpS c_bad1 hcb1_p hwS; rw [msmp hw'] at hwS; exact hq_nScb1 hwS
         let Cp'' := Cp'.erase c_bad1
         let Cq'' := Cq'.erase c_bad1
         let Up'' : Fin 7 -> (Finset (Fin 13)) := fun c => U p c \ {v, q}
         have hUp''_ge2 : ∀ c ∈ Cp'', 2 <= (Up'' c).card := fun c hc => by
           have hu := hU_pair p c_bad1 c hcb1_R (hCpR (mme (mme hc))) (memp hc).1.symm
           have hsub : U p c_bad1 ∪ U p c ⊆ ({v, q} : (Finset (Fin 13))) ∪ Up'' c := fun w hw => by
             by_cases hm : w ∈ ({v, q} : (Finset (Fin 13))); exact mul_ _ hm
             rcases mump hw with h | h; exact absurd (hUp_cb1 ▸ h) hm; exact mur_ _ (msdr ⟨h, hm⟩)
           have := clc hsub; have := cul ({v, q} : (Finset (Fin 13))) (Up'' c); have := cpair hvq; omega
         have hCp''_p2 : ∀ ca ∈ Cp'', ∀ cb ∈ Cp'', ca ≠ cb -> Cp''.card + 1 <= (Up'' ca ∪ Up'' cb).card := fun ca ha cb hb hne => by
           have hu := hU_pair p ca cb (hCpR (mme (mme ha))) (hCpR (mme (mme hb))) hne
           have hsub : U p ca ∪ U p cb ⊆ (Up'' ca ∪ Up'' cb) ∪ ({v, q} : (Finset (Fin 13))) := fun w hw => by
             by_cases hm : w ∈ ({v, q} : (Finset (Fin 13))); exact mur_ _ hm
             rcases mump hw with h | h
             · exact mul_ _ (mul_ _ (msdr ⟨h, hm⟩))
             · exact mul_ _ (mur_ _ (msdr ⟨h, hm⟩))
           have := clc hsub; have := cul (Up'' ca ∪ Up'' cb) ({v, q} : (Finset (Fin 13))); have := cpair hvq
           have hc1 : Cp''.card = Cp'.card - 1 := ceom hcb1_p'; omega
         by_cases hcb2 : ∃ c_bad2 ∈ Cq', U q c_bad2 = {v, p}
         ·
           obtain ⟨c_bad2, hcb2_q', hUq_cb2⟩ := hcb2
           have hcb2_q : c_bad2 ∈ Cq := mme hcb2_q'
           have hcb2_ne2 : c_bad2 ≠ c2 := (memp hcb2_q').1
           have hcb2_R : c_bad2 ∈ R := hCqR hcb2_q
           obtain ⟨z2, hz2_W2⟩ := cp_p (by omega : 0 < W2.card)
           have hz2_nq : z2 ≠ q := (memp hz2_W2).1
           have hz2_np : z2 ≠ p := (memp (mme hz2_W2)).1
           have hz2_U2 : z2 ∈ U v c2 := mme (mme hz2_W2)
           have hUq_ge3 : ∀ c ∈ Cq.erase c_bad2, 3 <= (U q c \ {v, p}).card := fun c hc => by
             have hu := hU_pair q c_bad2 c hcb2_R (hCqR (mme hc)) (memp hc).1.symm
             have hsub : U q c_bad2 ∪ U q c ⊆ ({v, p} : (Finset (Fin 13))) ∪ (U q c \ {v, p}) := fun w hw => by
               by_cases hm : w ∈ ({v, p} : (Finset (Fin 13))); exact mul_ _ hm
               rcases mump hw with h | h; exact absurd (hUq_cb2 ▸ h) hm; exact mur_ _ (msdr ⟨h, hm⟩)
             have := clc hsub; have := cul ({v, p} : (Finset (Fin 13))) (U q c \ {v, p}); have := cpair hvp; omega
           obtain ⟨w2, hw2_in⟩ := cp_p (by
             have h3 := hUq_ge3 c2 (memr ⟨hcb2_ne2.symm, hc2q⟩)
             by_cases hm : z2 ∈ U q c2 \ {v, p}; rw [ceom hm]; omega; rw [eenm hm]; omega : 0 < ((U q c2 \ {v, p}).erase z2).card)
           have hw2_nz2 : w2 ≠ z2 := (memp hw2_in).1
           have hw2_U2 : w2 ∈ U q c2 := (msdp (mme hw2_in)).1
           have hw2_nv : w2 ≠ v := fun h => (msdp (mme hw2_in)).2 (h ▸ mis _ _)
           have hw2_np : w2 ≠ p := fun h => (msdp (mme hw2_in)).2 (h ▸ mim (mss _))
           obtain ⟨hLqw2, _, hw2_nq⟩ := edge_of_N2 e.L e.hlin (msdp hw2_U2).1
           let Uq'' : Fin 7 -> (Finset (Fin 13)) := fun c => U q c \ {p, w2}
           obtain ⟨fp, fq, hfp_inj, hfp_mem, hfq_inj, hfq_mem, hdj_pq⟩ :=
             hall_two_general Cp'' Cq'' Up'' Uq''
               (fun c hc => by have := hUp''_ge2 c hc; omega) hCp''_p2
               (fun c hc => by
                 by_cases hcb : c = c_bad2
                 · rw [hcb]; have hv_in : v ∈ Uq'' c_bad2 := msdr ⟨hUq_cb2 ▸ mis _ _, fun hm => by
                     rcases mimp hm with h | h; exact hvp h; exact hw2_nv (msmp h).symm⟩
                   exact cp_r ⟨v, hv_in⟩
                 · have h3 := hUq_ge3 c (memr ⟨hcb, mme (mme hc)⟩)
                   have hsub : U q c \ {v, p} ⊆ insert w2 (Uq'' c) := fun w hw => by
                     by_cases hww : w = w2; exact hww ▸ mis _ _
                     exact mim (msdr ⟨(msdp hw).1, fun hm => by
                       rcases mimp hm with h | h; exact (msdp hw).2 (h ▸ mim (mss _))
                       exact hww (msmp h)⟩)
                   have := clc hsub; have := cil w2 (Uq'' c); omega)
               (fun ca ha cb hb hne => by
                 have hu := hU_pair q ca cb (hCqR (mme (mme ha))) (hCqR (mme (mme hb))) hne
                 have hsub : U q ca ∪ U q cb ⊆ (Uq'' ca ∪ Uq'' cb) ∪ ({p, w2} : (Finset (Fin 13))) := fun w hw => by
                   by_cases hm : w ∈ ({p, w2} : (Finset (Fin 13))); exact mur_ _ hm
                   rcases mump hw with h | h
                   · exact mul_ _ (mul_ _ (msdr ⟨h, hm⟩))
                   · exact mul_ _ (mur_ _ (msdr ⟨h, hm⟩))
                 have := clc hsub; have := cul (Uq'' ca ∪ Uq'' cb) ({p, w2} : (Finset (Fin 13)))
                 have := cpair hw2_np.symm; have := clc (esub c_bad1 Cq'); dsimp only [Cq'']; omega)
               (fun c hc ⟨_, h1⟩ => by have := hUp''_ge2 c (minp hc).1; omega)
           have hfp_U : ∀ c : ↑Cp'', fp c ∈ U p c.1 := fun c => (msdp (hfp_mem c)).1
           have hfp_nq : ∀ c : ↑Cp'', fp c ≠ q := fun c h => (msdp (hfp_mem c)).2 (h ▸ mim (mss _))
           have hfp_nv : ∀ c : ↑Cp'', fp c ≠ v := fun c h => (msdp (hfp_mem c)).2 (h ▸ mis _ _)
           have hfq_U : ∀ c : ↑Cq'', fq c ∈ U q c.1 := fun c => (msdp (hfq_mem c)).1
           have hfq_np : ∀ c : ↑Cq'', fq c ≠ p := fun c h => (msdp (hfq_mem c)).2 (h ▸ mis _ _)
           have hfq_nw2 : ∀ c : ↑Cq'', fq c ≠ w2 := fun c h => (msdp (hfq_mem c)).2 (h ▸ mim (mss _))
           obtain ⟨Nb0, a1, a2, a3, a4, a5, hm_cb1, hcov_p0, hcov_q0, _, _, hmem0⟩ :=
             mk_nb_two e R hpq Cp'' Cq'' (fun c hc => hCpR (mme (mme hc))) (fun c hc => hCqR (mme (mme hc)))
               (fun c hc => hpS c (mme (mme hc))) (fun c hc => hqS c (mme (mme hc)))
               (some c_bad1) (fun c h => by have hEq : c = c_bad1 := Option.some.inj h.symm; subst hEq; exact ⟨hcb1_R, hLpq, hdj_pqcb1, nmer _ _, nmer _ _⟩)
               fp hfp_inj hfp_U hfp_nq fq hfq_inj hfq_U hfq_np hdj_pq
           have hNb0_c2_empty : Nb0 c2 = ∅ := eq_empty_iff_forall_notMem.mpr fun z hz => by
             rcases hmem0 c2 z hz with ⟨hcb', _⟩ | ⟨hp', _⟩ | ⟨hq', _⟩
             · exact hcb1_ne2 (Option.some.inj hcb'.symm).symm
             · exact hc2_np (mme (mme hp'))
             · exact nmer c2 Cq (mme hq')
           have hdj_qw2 : Disjoint ({q, w2} : (Finset (Fin 13))) (e.S c2) := dlp fun w hw hwS => by
             rcases mimp hw with rfl | hw'; exact hqS c2 hc2q hwS; rw [msmp hw'] at hwS; exact (msdp hw2_U2).2 hwS
           have hnu_qw2 : ∀ c, ({q, w2} : (Finset (Fin 13))) ∉ Nb0 c := fun c hm => by
             rcases hmem0 c {q, w2} hm with ⟨_, hEq⟩ | ⟨hp', hEq⟩ | ⟨hq', hEq⟩
             · have hw2_in : w2 ∈ ({p, q} : (Finset (Fin 13))) := hEq.symm ▸ mim (mss _)
               rcases mimp hw2_in with h | h; exact hw2_np h; exact hw2_nq (msmp h)
             · have hq_in : q ∈ ({p, fp ⟨c, hp'⟩} : (Finset (Fin 13))) := hEq.symm ▸ mis _ _
               rcases mimp hq_in with h | h; exact hpq h.symm; exact hfp_nq ⟨c, hp'⟩ (msmp h).symm
             · have hw2_in : w2 ∈ ({q, fq ⟨c, hq'⟩} : (Finset (Fin 13))) := hEq.symm ▸ mim (mss _)
               rcases mimp hw2_in with h | h; exact hw2_nq h; exact hfq_nw2 ⟨c, hq'⟩ (msmp h).symm
           obtain ⟨Nb1, b1, b2, b3, b4, b5, hsub1, hm_c2, hdef1⟩ :=
             add_edge_to_color e R Nb0 a1 a2 a3 a4 a5 hc2R hw2_nq.symm hLqw2 hdj_qw2
               (fun z hz => by rw [hNb0_c2_empty] at hz; exact absurd hz (nme _)) hnu_qw2
           refine add_v_pz Nb1 z2 hz2_np hz2_U2 b1 b2 b3 b4 b5
             (fun c hc => by
               by_cases hb : c = c_bad1; exact ⟨{p, q}, hsub1 c (hb ▸ hm_cb1 c_bad1 rfl), mis _ _⟩
               obtain ⟨z, hz, hpz⟩ := hcov_p0 c (memr ⟨hb, hc⟩); exact ⟨z, hsub1 c hz, hpz⟩)
             (fun c hc => by
               by_cases h2 : c = c2; exact Or.inr ⟨{q, w2}, h2 ▸ hm_c2, mis _ _⟩
               by_cases hb : c = c_bad1; exact Or.inr ⟨{p, q}, hsub1 c (hb ▸ hm_cb1 c_bad1 rfl), mim (mss _)⟩
               obtain ⟨z, hz, hqz⟩ := hcov_q0 c (memr ⟨hb, memr ⟨h2, hc⟩⟩); exact Or.inr ⟨z, hsub1 c hz, hqz⟩)
             (fun z hz => by
               rw [hdef1 c1, if_neg hc12] at hz
               rcases hmem0 c1 z hz with ⟨hcb', _⟩ | ⟨hp', _⟩ | ⟨hq', _⟩
               · exact absurd (Option.some.inj hcb'.symm) hcb1_ne1.symm
               · exact absurd (mme hp') (nmer _ _)
               · exact absurd (mme (mme hq')) hc1_nq)
             (fun z hz => by
               rw [hdef1 c2, if_pos rfl, hNb0_c2_empty] at hz; rw [msmp hz]
               refine dlp fun w hw1 hw2 => ?_
               rcases mimp hw1 with rfl | hw1'
               · rcases mimp hw2 with h | h; exact hvq h; exact hw2_nv.symm (msmp h)
               · rw [msmp hw1'] at hw2; rcases mimp hw2 with h | h; exact hz2_nq h; exact hw2_nz2.symm (msmp h))
             (fun c hm => by
               rw [hdef1 c] at hm
               have hm0 : ({v, p} : (Finset (Fin 13))) ∈ Nb0 c := by
                 split_ifs at hm with h2
                 · rcases mimp hm with hEq | h'
                   · have hv_in : v ∈ ({q, w2} : (Finset (Fin 13))) := hEq ▸ mis _ _
                     rcases mimp hv_in with h | h; exact absurd h hvq; exact absurd (msmp h).symm hw2_nv
                   · exact h'
                 · exact hm
               rcases hmem0 c {v, p} hm0 with ⟨_, hEq⟩ | ⟨hp', hEq⟩ | ⟨hq', hEq⟩
               · have hv_in : v ∈ ({p, q} : (Finset (Fin 13))) := hEq.symm ▸ mis _ _
                 rcases mimp hv_in with h | h; exact hvp h; exact hvq (msmp h)
               · have hv_in : v ∈ ({p, fp ⟨c, hp'⟩} : (Finset (Fin 13))) := hEq.symm ▸ mis _ _
                 rcases mimp hv_in with h | h; exact hvp h; exact hfp_nv ⟨c, hp'⟩ (msmp h).symm
               · have hq_in : q ∈ ({v, p} : (Finset (Fin 13))) := hEq ▸ mis _ _
                 rcases mimp hq_in with h | h; exact hvq h.symm; exact hpq (msmp h).symm)
             (fun c hm => by
               rw [hdef1 c] at hm
               have hm0 : ({v, z2} : (Finset (Fin 13))) ∈ Nb0 c := by
                 split_ifs at hm with h2
                 · rcases mimp hm with hEq | h'
                   · have hv_in : v ∈ ({q, w2} : (Finset (Fin 13))) := hEq ▸ mis _ _
                     rcases mimp hv_in with h | h; exact absurd h hvq; exact absurd (msmp h).symm hw2_nv
                   · exact h'
                 · exact hm
               rcases hmem0 c {v, z2} hm0 with ⟨_, hEq⟩ | ⟨hp', hEq⟩ | ⟨hq', hEq⟩
               · have hv_in : v ∈ ({p, q} : (Finset (Fin 13))) := hEq.symm ▸ mis _ _
                 rcases mimp hv_in with h | h; exact hvp h; exact hvq (msmp h)
               · have hp_in : p ∈ ({v, z2} : (Finset (Fin 13))) := hEq ▸ mis _ _
                 rcases mimp hp_in with h | h; exact hvp h.symm; exact hz2_np (msmp h).symm
               · have hq_in : q ∈ ({v, z2} : (Finset (Fin 13))) := hEq ▸ mis _ _
                 rcases mimp hq_in with h | h; exact hvq h.symm; exact hz2_nq (msmp h).symm)
         ·
           push_neg at hcb2
           let Uq'' : Fin 7 -> (Finset (Fin 13)) := fun c => U q c \ {v, p}
           obtain ⟨fp, fq, hfp_inj, hfp_mem, hfq_inj, hfq_mem, hdj_pq⟩ :=
             hall_two_general Cp'' Cq'' Up'' Uq''
               (fun c hc => by have := hUp''_ge2 c hc; omega) hCp''_p2
               (fun c hc => by
                 have h2 := hU_card2 hq2 c (mme (mme hc))
                 by_contra h0; push_neg at h0; dsimp only [Uq''] at h0
                 have hsub : U q c ⊆ {v, p} := fun w hw => by
                   by_contra hn; have := cp_r ⟨w, msdr ⟨hw, hn⟩⟩; omega
                 exact hcb2 c (mme hc) (eoscl hsub (by rw [cpair hvp]; omega)))
               (fun ca ha cb hb hne => by
                 have hu := hU_pair q ca cb (hCqR (mme (mme ha))) (hCqR (mme (mme hb))) hne
                 have hsub : U q ca ∪ U q cb ⊆ (Uq'' ca ∪ Uq'' cb) ∪ ({v, p} : (Finset (Fin 13))) := fun w hw => by
                   by_cases hm : w ∈ ({v, p} : (Finset (Fin 13))); exact mur_ _ hm
                   rcases mump hw with h | h
                   · exact mul_ _ (mul_ _ (msdr ⟨h, hm⟩))
                   · exact mul_ _ (mur_ _ (msdr ⟨h, hm⟩))
                 have := clc hsub; have := cul (Uq'' ca ∪ Uq'' cb) ({v, p} : (Finset (Fin 13)))
                 have := cpair hvp; have := clc (esub c_bad1 Cq'); dsimp only [Cq'']; omega)
               (fun c hc ⟨_, h1⟩ => by have := hUp''_ge2 c (minp hc).1; omega)
           have hfp_U : ∀ c : ↑Cp'', fp c ∈ U p c.1 := fun c => (msdp (hfp_mem c)).1
           have hfp_nq : ∀ c : ↑Cp'', fp c ≠ q := fun c h => (msdp (hfp_mem c)).2 (h ▸ mim (mss _))
           have hfp_nv : ∀ c : ↑Cp'', fp c ≠ v := fun c h => (msdp (hfp_mem c)).2 (h ▸ mis _ _)
           have hfq_U : ∀ c : ↑Cq'', fq c ∈ U q c.1 := fun c => (msdp (hfq_mem c)).1
           have hfq_np : ∀ c : ↑Cq'', fq c ≠ p := fun c h => (msdp (hfq_mem c)).2 (h ▸ mim (mss _))
           have hfq_nv : ∀ c : ↑Cq'', fq c ≠ v := fun c h => (msdp (hfq_mem c)).2 (h ▸ mis _ _)
           obtain ⟨Nb0, a1, a2, a3, a4, a5, hm_cb1, hcov_p0, hcov_q0, _, _, hmem0⟩ :=
             mk_nb_two e R hpq Cp'' Cq'' (fun c hc => hCpR (mme (mme hc))) (fun c hc => hCqR (mme (mme hc)))
               (fun c hc => hpS c (mme (mme hc))) (fun c hc => hqS c (mme (mme hc)))
               (some c_bad1) (fun c h => by have hEq : c = c_bad1 := Option.some.inj h.symm; subst hEq; exact ⟨hcb1_R, hLpq, hdj_pqcb1, nmer _ _, nmer _ _⟩)
               fp hfp_inj hfp_U hfp_nq fq hfq_inj hfq_U hfq_np hdj_pq
           refine add_v_pz Nb0 q hpq.symm hqU2 a1 a2 a3 a4 a5
             (fun c hc => by
               by_cases hb : c = c_bad1; exact ⟨{p, q}, hb ▸ hm_cb1 c_bad1 rfl, mis _ _⟩
               exact hcov_p0 c (memr ⟨hb, hc⟩))
             (fun c hc => by
               by_cases h2 : c = c2; exact Or.inl ⟨h2, rfl⟩
               by_cases hb : c = c_bad1; exact Or.inr ⟨{p, q}, hb ▸ hm_cb1 c_bad1 rfl, mim (mss _)⟩
               exact Or.inr (hcov_q0 c (memr ⟨hb, memr ⟨h2, hc⟩⟩)))
             (fun z hz => by
               rcases hmem0 c1 z hz with ⟨hcb', _⟩ | ⟨hp', _⟩ | ⟨hq', _⟩
               · exact absurd (Option.some.inj hcb'.symm) hcb1_ne1.symm
               · exact absurd (mme hp') (nmer _ _)
               · exact absurd (mme (mme hq')) hc1_nq)
             (fun z hz => by
               rcases hmem0 c2 z hz with ⟨hcb', _⟩ | ⟨hp', _⟩ | ⟨hq', _⟩
               · exact absurd (Option.some.inj hcb'.symm) hcb1_ne2.symm
               · exact absurd (mme (mme hp')) hc2_np
               · exact absurd (mme hq') (nmer _ _))
             (fun c hm => by
               rcases hmem0 c {v, p} hm with ⟨_, hEq⟩ | ⟨hp', hEq⟩ | ⟨hq', hEq⟩
               · have hv_in : v ∈ ({p, q} : (Finset (Fin 13))) := hEq.symm ▸ mis _ _
                 rcases mimp hv_in with h | h; exact hvp h; exact hvq (msmp h)
               · have hv_in : v ∈ ({p, fp ⟨c, hp'⟩} : (Finset (Fin 13))) := hEq.symm ▸ mis _ _
                 rcases mimp hv_in with h | h; exact hvp h; exact hfp_nv ⟨c, hp'⟩ (msmp h).symm
               · have hv_in : v ∈ ({q, fq ⟨c, hq'⟩} : (Finset (Fin 13))) := hEq.symm ▸ mis _ _
                 rcases mimp hv_in with h | h; exact hvq h; exact hfq_nv ⟨c, hq'⟩ (msmp h).symm)
             (fun c hm => by
               rcases hmem0 c {v, q} hm with ⟨_, hEq⟩ | ⟨hp', hEq⟩ | ⟨hq', hEq⟩
               · have hv_in : v ∈ ({p, q} : (Finset (Fin 13))) := hEq.symm ▸ mis _ _
                 rcases mimp hv_in with h | h; exact hvp h; exact hvq (msmp h)
               · have hv_in : v ∈ ({p, fp ⟨c, hp'⟩} : (Finset (Fin 13))) := hEq.symm ▸ mis _ _
                 rcases mimp hv_in with h | h; exact hvp h; exact hfp_nv ⟨c, hp'⟩ (msmp h).symm
               · have hv_in : v ∈ ({q, fq ⟨c, hq'⟩} : (Finset (Fin 13))) := hEq.symm ▸ mis _ _
                 rcases mimp hv_in with h | h; exact hvq h; exact hfq_nv ⟨c, hq'⟩ (msmp h).symm)
       · push_neg at hcb1
         by_cases hcb2 : ∃ c_bad2 ∈ Cq', U q c_bad2 = {v, p}
         ·
           obtain ⟨c_bad2, hcb2_q', hUq_cb2⟩ := hcb2
           have hcb2_q : c_bad2 ∈ Cq := mme hcb2_q'
           have hcb2_ne2 : c_bad2 ≠ c2 := (memp hcb2_q').1
           have hcb2_ne1 : c_bad2 ≠ c1 := fun h => hc1_nq (h ▸ hcb2_q)
           have hcb2_R : c_bad2 ∈ R := hCqR hcb2_q
           have hp_nScb2 : p ∉ e.S c_bad2 := (msdp (hUq_cb2 ▸ mim (mss p) : p ∈ U q c_bad2)).2
           have hdj_pqcb2 : Disjoint ({p, q} : (Finset (Fin 13))) (e.S c_bad2) := dlp fun w hw hwS => by
             rcases mimp hw with rfl | hw'; exact hp_nScb2 hwS; rw [msmp hw'] at hwS; exact hqS c_bad2 hcb2_q hwS
           let Cp'' := Cp'.erase c_bad2
           let Cq'' := Cq'.erase c_bad2
           let Up'' : Fin 7 -> (Finset (Fin 13)) := fun c => U p c \ {v, q}
           let Uq'' : Fin 7 -> (Finset (Fin 13)) := fun c => U q c \ {v, p}
           have hUq''_ge3 : ∀ c ∈ Cq'', 3 <= (Uq'' c).card := fun c hc => by
             have hu := hU_pair q c_bad2 c hcb2_R (hCqR (mme (mme hc))) (memp hc).1.symm
             have hsub : U q c_bad2 ∪ U q c ⊆ ({v, p} : (Finset (Fin 13))) ∪ Uq'' c := fun w hw => by
               by_cases hm : w ∈ ({v, p} : (Finset (Fin 13))); exact mul_ _ hm
               rcases mump hw with h | h; exact absurd (hUq_cb2 ▸ h) hm; exact mur_ _ (msdr ⟨h, hm⟩)
             have := clc hsub; have := cul ({v, p} : (Finset (Fin 13))) (Uq'' c); have := cpair hvp; omega
           obtain ⟨fp, fq, hfp_inj, hfp_mem, hfq_inj, hfq_mem, hdj_pq⟩ :=
             hall_two_vertex_match_slack2 Cp'' Cq'' Up'' Uq''
               (fun c hc => by
                 have h2 := hU_card2 hp2 c (mme (mme hc))
                 by_contra h0; push_neg at h0; dsimp only [Up''] at h0
                 have hsub : U p c ⊆ {v, q} := fun w hw => by
                   by_contra hn; have := cp_r ⟨w, msdr ⟨hw, hn⟩⟩; omega
                 exact hcb1 c (mme hc) (eoscl hsub (by rw [cpair hvq]; omega)))
               (fun ca ha cb hb hne => by
                 have hu := hU_pair p ca cb (hCpR (mme (mme ha))) (hCpR (mme (mme hb))) hne
                 have hsub : U p ca ∪ U p cb ⊆ (Up'' ca ∪ Up'' cb) ∪ ({v, q} : (Finset (Fin 13))) := fun w hw => by
                   by_cases hm : w ∈ ({v, q} : (Finset (Fin 13))); exact mur_ _ hm
                   rcases mump hw with h | h
                   · exact mul_ _ (mul_ _ (msdr ⟨h, hm⟩))
                   · exact mul_ _ (mur_ _ (msdr ⟨h, hm⟩))
                 have := clc hsub; have := cul (Up'' ca ∪ Up'' cb) ({v, q} : (Finset (Fin 13))); have := cpair hvq
                 have := clc (esub c_bad2 Cp'); dsimp only [Cp'']; omega)
               (fun c hc => by have := hUq''_ge3 c hc; omega)
               (fun c hc => by have := hUq''_ge3 c (minp hc).2; omega)
               (fun ca ha cb hb hne => by
                 have hu := hU_pair q ca cb (hCqR (mme (mme ha))) (hCqR (mme (mme hb))) hne
                 have hsub : U q ca ∪ U q cb ⊆ (Uq'' ca ∪ Uq'' cb) ∪ ({v, p} : (Finset (Fin 13))) := fun w hw => by
                   by_cases hm : w ∈ ({v, p} : (Finset (Fin 13))); exact mur_ _ hm
                   rcases mump hw with h | h
                   · exact mul_ _ (mul_ _ (msdr ⟨h, hm⟩))
                   · exact mul_ _ (mur_ _ (msdr ⟨h, hm⟩))
                 have := clc hsub; have := cul (Uq'' ca ∪ Uq'' cb) ({v, p} : (Finset (Fin 13))); have := cpair hvp
                 have hc_er : Cq''.card = Cq.card - 2 := by rw [ceom hcb2_q', hCq'_card]; omega
                 omega)
           have hfp_U : ∀ c : ↑Cp'', fp c ∈ U p c.1 := fun c => (msdp (hfp_mem c)).1
           have hfp_nq : ∀ c : ↑Cp'', fp c ≠ q := fun c h => (msdp (hfp_mem c)).2 (h ▸ mim (mss _))
           have hfp_nv : ∀ c : ↑Cp'', fp c ≠ v := fun c h => (msdp (hfp_mem c)).2 (h ▸ mis _ _)
           have hfq_U : ∀ c : ↑Cq'', fq c ∈ U q c.1 := fun c => (msdp (hfq_mem c)).1
           have hfq_np : ∀ c : ↑Cq'', fq c ≠ p := fun c h => (msdp (hfq_mem c)).2 (h ▸ mim (mss _))
           have hfq_nv : ∀ c : ↑Cq'', fq c ≠ v := fun c h => (msdp (hfq_mem c)).2 (h ▸ mis _ _)
           obtain ⟨Nb0, a1, a2, a3, a4, a5, hm_cb2, hcov_p0, hcov_q0, _, _, hmem0⟩ :=
             mk_nb_two e R hpq Cp'' Cq'' (fun c hc => hCpR (mme (mme hc))) (fun c hc => hCqR (mme (mme hc)))
               (fun c hc => hpS c (mme (mme hc))) (fun c hc => hqS c (mme (mme hc)))
               (some c_bad2) (fun c h => by have hEq : c = c_bad2 := Option.some.inj h.symm; subst hEq; exact ⟨hcb2_R, hLpq, hdj_pqcb2, nmer _ _, nmer _ _⟩)
               fp hfp_inj hfp_U hfp_nq fq hfq_inj hfq_U hfq_np hdj_pq
           refine add_v_pz Nb0 q hpq.symm hqU2 a1 a2 a3 a4 a5
             (fun c hc => by
               by_cases hb : c = c_bad2; exact ⟨{p, q}, hb ▸ hm_cb2 c_bad2 rfl, mis _ _⟩
               exact hcov_p0 c (memr ⟨hb, hc⟩))
             (fun c hc => by
               by_cases h2 : c = c2; exact Or.inl ⟨h2, rfl⟩
               by_cases hb : c = c_bad2; exact Or.inr ⟨{p, q}, hb ▸ hm_cb2 c_bad2 rfl, mim (mss _)⟩
               exact Or.inr (hcov_q0 c (memr ⟨hb, memr ⟨h2, hc⟩⟩)))
             (fun z hz => by
               rcases hmem0 c1 z hz with ⟨hcb', _⟩ | ⟨hp', _⟩ | ⟨hq', _⟩
               · exact absurd (Option.some.inj hcb'.symm) hcb2_ne1.symm
               · exact absurd (mme hp') (nmer _ _)
               · exact absurd (mme (mme hq')) hc1_nq)
             (fun z hz => by
               rcases hmem0 c2 z hz with ⟨hcb', _⟩ | ⟨hp', _⟩ | ⟨hq', _⟩
               · exact absurd (Option.some.inj hcb'.symm) hcb2_ne2.symm
               · exact absurd (mme (mme hp')) hc2_np
               · exact absurd (mme hq') (nmer _ _))
             (fun c hm => by
               rcases hmem0 c {v, p} hm with ⟨_, hEq⟩ | ⟨hp', hEq⟩ | ⟨hq', hEq⟩
               · have hv_in : v ∈ ({p, q} : (Finset (Fin 13))) := hEq.symm ▸ mis _ _
                 rcases mimp hv_in with h | h; exact hvp h; exact hvq (msmp h)
               · have hv_in : v ∈ ({p, fp ⟨c, hp'⟩} : (Finset (Fin 13))) := hEq.symm ▸ mis _ _
                 rcases mimp hv_in with h | h; exact hvp h; exact hfp_nv ⟨c, hp'⟩ (msmp h).symm
               · have hv_in : v ∈ ({q, fq ⟨c, hq'⟩} : (Finset (Fin 13))) := hEq.symm ▸ mis _ _
                 rcases mimp hv_in with h | h; exact hvq h; exact hfq_nv ⟨c, hq'⟩ (msmp h).symm)
             (fun c hm => by
               rcases hmem0 c {v, q} hm with ⟨_, hEq⟩ | ⟨hp', hEq⟩ | ⟨hq', hEq⟩
               · have hv_in : v ∈ ({p, q} : (Finset (Fin 13))) := hEq.symm ▸ mis _ _
                 rcases mimp hv_in with h | h; exact hvp h; exact hvq (msmp h)
               · have hv_in : v ∈ ({p, fp ⟨c, hp'⟩} : (Finset (Fin 13))) := hEq.symm ▸ mis _ _
                 rcases mimp hv_in with h | h; exact hvp h; exact hfp_nv ⟨c, hp'⟩ (msmp h).symm
               · have hv_in : v ∈ ({q, fq ⟨c, hq'⟩} : (Finset (Fin 13))) := hEq.symm ▸ mis _ _
                 rcases mimp hv_in with h | h; exact hvq h; exact hfq_nv ⟨c, hq'⟩ (msmp h).symm)
         · push_neg at hcb2
           obtain ⟨Nb0, a1, a2, a3, a4, a5, hcov_p0, hcov_q0, hpq_mem, hnvp, hnvq, _, _, hdom⟩ :=
             match_xy_T_pair e R hRm2 hvp hvq hpq hdp8 hdq8 Cp' Cq'
               (fun c hc => hCpR (mme hc)) (fun c hc => hCqR (mme hc))
               (fun c hc => hp2 c (mme hc)) (fun c hc => hq2 c (mme hc))
               hCp'_sl (by omega) (by rw [hsh_p'q']; exact cp_p (by omega))
               true true (fun _ => ∅) (fun _ => ∅)
               (fun _ _ => by simp) (fun _ _ => by simp) (fun _ _ => nme _) (fun _ _ => nme _)
               (fun _ _ => rfl) (fun _ _ => rfl)
               (fun c hc => by
                 have h2 := hU_card2 hp2 c (mme hc)
                 by_contra h0; push_neg at h0
                 have hsub : U p c ⊆ {v, q} := fun w hw => by
                   by_contra hn
                   have hm' : w ∈ (((e.L.filter fun z => z.card = 2 /\ p ∈ z).biUnion fun z => z.erase p) \ e.S c) \
                     ((if true = true then {v} else ∅) ∪ (if ({p, q} : (Finset (Fin 13))) ∈ e.L then {q} else ∅) ∪ ∅) := by
                     rw [if_pos rfl, if_pos hLpq, union_empty]
                     exact msdr ⟨hw, fun h => by
                       rcases mump h with h1 | h1
                       · exact hn (msmp h1 ▸ mis _ _)
                       · exact hn (msmp h1 ▸ mim (mss _))⟩
                   have := cp_r ⟨w, hm'⟩; omega
                 exact hcb1 c hc (eoscl hsub (by rw [cpair hvq]; omega)))
               (fun c hc => by
                 have h2 := hU_card2 hq2 c (mme hc)
                 by_contra h0; push_neg at h0
                 have hsub : U q c ⊆ {v, p} := fun w hw => by
                   by_contra hn
                   have hm' : w ∈ (((e.L.filter fun z => z.card = 2 /\ q ∈ z).biUnion fun z => z.erase q) \ e.S c) \
                     ((if true = true then {v} else ∅) ∪ (if ({p, q} : (Finset (Fin 13))) ∈ e.L then {p} else ∅) ∪ ∅) := by
                     rw [if_pos rfl, if_pos hLpq, union_empty]
                     exact msdr ⟨hw, fun h => by
                       rcases mump h with h1 | h1
                       · exact hn (msmp h1 ▸ mis _ _)
                       · exact hn (msmp h1 ▸ mim (mss _))⟩
                   have := cp_r ⟨w, hm'⟩; omega
                 exact hcb2 c hc (eoscl hsub (by rw [cpair hvp]; omega)))
               (Or.inl ⟨by simp, by simp⟩) (Or.inr (Or.inr ⟨hLpq, Or.inr hdq9⟩))
           refine add_v_pz Nb0 q hpq.symm hqU2 a1 a2 a3 a4 a5 hcov_p0
             (fun c hc => by by_cases h2 : c = c2; exact Or.inl ⟨h2, rfl⟩; exact Or.inr (hcov_q0 c (memr ⟨h2, hc⟩)))
             (fun z hz => by rcases hpq_mem c1 z hz with h | h; exact absurd ((hdom c1 z hz).1 h) (nmer _ _); exact absurd (mme ((hdom c1 z hz).2 h)) hc1_nq)
             (fun z hz => by rcases hpq_mem c2 z hz with h | h; exact absurd (mme ((hdom c2 z hz).1 h)) hc2_np; exact absurd ((hdom c2 z hz).2 h) (nmer _ _))
             (hnvp rfl) (hnvq rfl)
     ·
       have hp_nUq : ∀ c, p ∉ U q c := hnotU_of_notL (by rw [pair_comm]; exact hLpq)
       have hq_nUp : ∀ c, q ∉ U p c := hnotU_of_notL hLpq
       by_cases heq1 : ∃ c0 ∈ Cp' ∩ Cq', U p c0 \ {v} = U q c0 \ {v} /\ (U p c0 \ {v}).card = 1
       · obtain ⟨c0, hc0_sh, hUeq0, hc1_0⟩ := heq1
         have hc0_q' := (minp hc0_sh).2
         have hc0_q : c0 ∈ Cq := mme hc0_q'
         have hc0_ne2 : c0 ≠ c2 := (memp hc0_q').1
         obtain ⟨w0, hw0_eq⟩ := ce1p (hUeq0 ▸ hc1_0 : (U q c0 \ {v}).card = 1)
         have hUq0_sub : U q c0 ⊆ {v, w0} := fun w hw => by
           by_cases hwv : w = v; exact hwv ▸ mis _ _
           have hm : w ∈ U q c0 \ {v} := msdr ⟨hw, fun h => hwv (msmp h)⟩
           rw [hw0_eq, mem_singleton] at hm; exact hm ▸ mim (mss _)
         have hUq_ge3 : ∀ c ∈ Cq.erase c0, 3 <= (U q c \ {v, w0}).card := fun c hc => by
           have hu := hU_pair q c0 c (hCqR hc0_q) (hCqR (mme hc)) (memp hc).1.symm
           have hsub : U q c0 ∪ U q c ⊆ ({v, w0} : (Finset (Fin 13))) ∪ (U q c \ {v, w0}) := fun w hw => by
             by_cases hm : w ∈ ({v, w0} : (Finset (Fin 13))); exact mul_ _ hm
             rcases mump hw with h | h; exact absurd (hUq0_sub h) hm; exact mur_ _ (msdr ⟨h, hm⟩)
           have := clc hsub; have := cul ({v, w0} : (Finset (Fin 13))) (U q c \ {v, w0})
           have hc2le : ({v, w0} : (Finset (Fin 13))).card <= 2 := (cil v {w0}).trans (by rw [csing])
           omega
         obtain ⟨z2, hz2_W2⟩ := cp_p (by omega : 0 < W2.card)
         have hz2_nq : z2 ≠ q := (memp hz2_W2).1
         have hz2_np : z2 ≠ p := (memp (mme hz2_W2)).1
         have hz2_U2 : z2 ∈ U v c2 := mme (mme hz2_W2)
         obtain ⟨w2, hw2_in⟩ := cp_p (by
           have h3 := hUq_ge3 c2 (memr ⟨hc0_ne2.symm, hc2q⟩)
           by_cases hm : z2 ∈ U q c2 \ {v, w0}; rw [ceom hm]; omega; rw [eenm hm]; omega : 0 < ((U q c2 \ {v, w0}).erase z2).card)
         have hw2_nz2 : w2 ≠ z2 := (memp hw2_in).1
         have hw2_U2 : w2 ∈ U q c2 := (msdp (mme hw2_in)).1
         have hw2_nv : w2 ≠ v := fun h => (msdp (mme hw2_in)).2 (h ▸ mis _ _)
         have hw2_nw0 : w2 ≠ w0 := fun h => (msdp (mme hw2_in)).2 (h ▸ mim (mss _))
         obtain ⟨hLqw2, _, hw2_nq⟩ := edge_of_N2 e.L e.hlin (msdp hw2_U2).1
         have hw2_np : w2 ≠ p := fun h => hp_nUq c2 (h ▸ hw2_U2)
         let Up' : Fin 7 -> (Finset (Fin 13)) := fun c => U p c \ {v}
         let Uq' : Fin 7 -> (Finset (Fin 13)) := fun c => U q c \ {w2}
         have hUq'_ge2 : ∀ c ∈ Cq', 2 <= (Uq' c).card := fun c hc => by
           by_cases hc0' : c = c0
           · rw [hc0']
             have hw2_nU0 : w2 ∉ U q c0 := fun h => by
               rcases mimp (hUq0_sub h) with h1 | h1; exact hw2_nv h1; exact hw2_nw0 (msmp h1)
             have heq : Uq' c0 = U q c0 := sdiff_eq_left.mpr (dlp fun w hw1 hw2' => hw2_nU0 (msmp hw2' ▸ hw1))
             rw [heq]; exact hU_card2 hq2 c0 hc0_q
           · have h3 := hUq_ge3 c (memr ⟨hc0', mme hc⟩)
             have hsub : U q c \ {v, w0} ⊆ insert w2 (Uq' c) := fun w hw => by
               by_cases hww : w = w2; exact hww ▸ mis _ _
               exact mim (msdr ⟨(msdp hw).1, fun hm => hww (msmp hm)⟩)
             have := clc hsub; have := cil w2 (Uq' c); omega
         obtain ⟨fp, fq, hfp_inj, hfp_mem, hfq_inj, hfq_mem, hdj_pq⟩ :=
           hall_two_vertex_match_slack2 Cp' Cq' Up' Uq'
             (fun c hc => by
               have h2 := hU_card2 hp2 c (mme hc)
               have := csdi (U p c) {v}
               have := clc (inter_subset_right : U p c ∩ {v} ⊆ {v}); rw [csing] at this; dsimp only [Up']; omega)
             (fun ca ha cb hb hne => by
               have hu := hU_pair p ca cb (hCpR (mme ha)) (hCpR (mme hb)) hne
               have hsub : U p ca ∪ U p cb ⊆ (Up' ca ∪ Up' cb) ∪ ({v} : (Finset (Fin 13))) := fun w hw => by
                 by_cases hwv : w = v; exact mur_ _ (hwv ▸ mss _)
                 rcases mump hw with h | h
                 · exact mul_ _ (mul_ _ (msdr ⟨h, fun hm => hwv (msmp hm)⟩))
                 · exact mul_ _ (mur_ _ (msdr ⟨h, fun hm => hwv (msmp hm)⟩))
               have := clc hsub; have := cul (Up' ca ∪ Up' cb) ({v} : (Finset (Fin 13))); rw [csing] at this; omega)
             (fun c hc => by have := hUq'_ge2 c hc; omega)
             (fun c hc => hUq'_ge2 c (minp hc).2)
             (fun ca ha cb hb hne => by
               have hu := hU_pair q ca cb (hCqR (mme ha)) (hCqR (mme hb)) hne
               have hsub : U q ca ∪ U q cb ⊆ (Uq' ca ∪ Uq' cb) ∪ ({w2} : (Finset (Fin 13))) := fun w hw => by
                 by_cases hww : w = w2; exact mur_ _ (hww ▸ mss _)
                 rcases mump hw with h | h
                 · exact mul_ _ (mul_ _ (msdr ⟨h, fun hm => hww (msmp hm)⟩))
                 · exact mul_ _ (mur_ _ (msdr ⟨h, fun hm => hww (msmp hm)⟩))
               have := clc hsub; have := cul (Uq' ca ∪ Uq' cb) ({w2} : (Finset (Fin 13))); rw [csing] at this; omega)
         have hfp_U : ∀ c : ↑Cp', fp c ∈ U p c.1 := fun c => (msdp (hfp_mem c)).1
         have hfp_nv : ∀ c : ↑Cp', fp c ≠ v := fun c h => (msdp (hfp_mem c)).2 (h ▸ mss _)
         have hfp_nq : ∀ c : ↑Cp', fp c ≠ q := fun c h => hq_nUp c.1 (h ▸ hfp_U c)
         have hfq_U : ∀ c : ↑Cq', fq c ∈ U q c.1 := fun c => (msdp (hfq_mem c)).1
         have hfq_np : ∀ c : ↑Cq', fq c ≠ p := fun c h => hp_nUq c.1 (h ▸ hfq_U c)
         have hfq_nw2 : ∀ c : ↑Cq', fq c ≠ w2 := fun c h => (msdp (hfq_mem c)).2 (h ▸ mss _)
         obtain ⟨Nb0, a1, a2, a3, a4, a5, _, hcov_p0, hcov_q0, _, _, hmem0⟩ :=
           mk_nb_two e R hpq Cp' Cq' (fun c hc => hCpR (mme hc)) (fun c hc => hCqR (mme hc))
             (fun c hc => hpS c (mme hc)) (fun c hc => hqS c (mme hc))
             none (fun _ h => absurd h (by simp)) fp hfp_inj hfp_U hfp_nq fq hfq_inj hfq_U hfq_np hdj_pq
         have hNb0_c2_empty : Nb0 c2 = ∅ := eq_empty_iff_forall_notMem.mpr fun z hz => by
           rcases hmem0 c2 z hz with ⟨h', _⟩ | ⟨hp', _⟩ | ⟨hq', _⟩
           · exact absurd h' (by simp)
           · exact hc2_np (mme hp')
           · exact nmer c2 Cq hq'
         have hdj_qw2 : Disjoint ({q, w2} : (Finset (Fin 13))) (e.S c2) := dlp fun w hw hwS => by
           rcases mimp hw with rfl | hw'; exact hqS c2 hc2q hwS; rw [msmp hw'] at hwS; exact (msdp hw2_U2).2 hwS
         have hnu_qw2 : ∀ c, ({q, w2} : (Finset (Fin 13))) ∉ Nb0 c := fun c hm => by
           rcases hmem0 c {q, w2} hm with ⟨h', _⟩ | ⟨hp', hEq⟩ | ⟨hq', hEq⟩
           · exact absurd h' (by simp)
           · have hq_in : q ∈ ({p, fp ⟨c, hp'⟩} : (Finset (Fin 13))) := hEq.symm ▸ mis _ _
             rcases mimp hq_in with h | h; exact hpq h.symm; exact hfp_nq ⟨c, hp'⟩ (msmp h).symm
           · have hw2_in : w2 ∈ ({q, fq ⟨c, hq'⟩} : (Finset (Fin 13))) := hEq.symm ▸ mim (mss _)
             rcases mimp hw2_in with h | h; exact hw2_nq h; exact hfq_nw2 ⟨c, hq'⟩ (msmp h).symm
         obtain ⟨Nb1, b1, b2, b3, b4, b5, hsub1, hm_c2, hdef1⟩ :=
           add_edge_to_color e R Nb0 a1 a2 a3 a4 a5 hc2R hw2_nq.symm hLqw2 hdj_qw2
             (fun z hz => by rw [hNb0_c2_empty] at hz; exact absurd hz (nme _)) hnu_qw2
         refine add_v_pz Nb1 z2 hz2_np hz2_U2 b1 b2 b3 b4 b5
           (fun c hc => by obtain ⟨z, hz, hpz⟩ := hcov_p0 c hc; exact ⟨z, hsub1 c hz, hpz⟩)
           (fun c hc => by
             by_cases h2 : c = c2; exact Or.inr ⟨{q, w2}, h2 ▸ hm_c2, mis _ _⟩
             obtain ⟨z, hz, hqz⟩ := hcov_q0 c (memr ⟨h2, hc⟩); exact Or.inr ⟨z, hsub1 c hz, hqz⟩)
           (fun z hz => by
             rw [hdef1 c1, if_neg hc12] at hz
             rcases hmem0 c1 z hz with ⟨h', _⟩ | ⟨hp', _⟩ | ⟨hq', _⟩
             · exact absurd h' (by simp)
             · exact absurd hp' (nmer _ _)
             · exact absurd (mme hq') hc1_nq)
           (fun z hz => by
             rw [hdef1 c2, if_pos rfl, hNb0_c2_empty] at hz; rw [msmp hz]
             refine dlp fun w hw1 hw2 => ?_
             rcases mimp hw1 with rfl | hw1'
             · rcases mimp hw2 with h | h; exact hvq h; exact hw2_nv.symm (msmp h)
             · rw [msmp hw1'] at hw2; rcases mimp hw2 with h | h; exact hz2_nq h; exact hw2_nz2.symm (msmp h))
           (fun c hm => by
             rw [hdef1 c] at hm
             have hm0 : ({v, p} : (Finset (Fin 13))) ∈ Nb0 c := by
               split_ifs at hm with h2
               · rcases mimp hm with hEq | h'
                 · have hv_in : v ∈ ({q, w2} : (Finset (Fin 13))) := hEq ▸ mis _ _
                   rcases mimp hv_in with h | h; exact absurd h hvq; exact absurd (msmp h).symm hw2_nv
                 · exact h'
               · exact hm
             rcases hmem0 c {v, p} hm0 with ⟨h', _⟩ | ⟨hp', hEq⟩ | ⟨hq', hEq⟩
             · exact absurd h' (by simp)
             · have hv_in : v ∈ ({p, fp ⟨c, hp'⟩} : (Finset (Fin 13))) := hEq.symm ▸ mis _ _
               rcases mimp hv_in with h | h; exact hvp h; exact hfp_nv ⟨c, hp'⟩ (msmp h).symm
             · have hq_in : q ∈ ({v, p} : (Finset (Fin 13))) := hEq ▸ mis _ _
               rcases mimp hq_in with h | h; exact hvq h.symm; exact hpq (msmp h).symm)
           (fun c hm => by
             rw [hdef1 c] at hm
             have hm0 : ({v, z2} : (Finset (Fin 13))) ∈ Nb0 c := by
               split_ifs at hm with h2
               · rcases mimp hm with hEq | h'
                 · have hv_in : v ∈ ({q, w2} : (Finset (Fin 13))) := hEq ▸ mis _ _
                   rcases mimp hv_in with h | h; exact absurd h hvq; exact absurd (msmp h).symm hw2_nv
                 · exact h'
               · exact hm
             rcases hmem0 c {v, z2} hm0 with ⟨h', _⟩ | ⟨hp', hEq⟩ | ⟨hq', hEq⟩
             · exact absurd h' (by simp)
             · have hp_in : p ∈ ({v, z2} : (Finset (Fin 13))) := hEq ▸ mis _ _
               rcases mimp hp_in with h | h; exact hvp h.symm; exact hz2_np (msmp h).symm
             · have hq_in : q ∈ ({v, z2} : (Finset (Fin 13))) := hEq ▸ mis _ _
               rcases mimp hq_in with h | h; exact hvq h.symm; exact hz2_nq (msmp h).symm)
       · push_neg at heq1
         let Up' : Fin 7 -> (Finset (Fin 13)) := fun c => U p c \ {v}
         let Uq' : Fin 7 -> (Finset (Fin 13)) := fun c => U q c \ {v}
         obtain ⟨fp, fq, hfp_inj, hfp_mem, hfq_inj, hfq_mem, hdj_pq⟩ :=
           hall_two_general Cp' Cq' Up' Uq'
             (fun c hc => by
               have h2 := hU_card2 hp2 c (mme hc)
               have := csdi (U p c) {v}
               have := clc (inter_subset_right : U p c ∩ {v} ⊆ {v}); rw [csing] at this; dsimp only [Up']; omega)
             (fun ca ha cb hb hne => by
               have hu := hU_pair p ca cb (hCpR (mme ha)) (hCpR (mme hb)) hne
               have hsub : U p ca ∪ U p cb ⊆ (Up' ca ∪ Up' cb) ∪ ({v} : (Finset (Fin 13))) := fun w hw => by
                 by_cases hwv : w = v; exact mur_ _ (hwv ▸ mss _)
                 rcases mump hw with h | h
                 · exact mul_ _ (mul_ _ (msdr ⟨h, fun hm => hwv (msmp hm)⟩))
                 · exact mul_ _ (mur_ _ (msdr ⟨h, fun hm => hwv (msmp hm)⟩))
               have := clc hsub; have := cul (Up' ca ∪ Up' cb) ({v} : (Finset (Fin 13))); rw [csing] at this; omega)
             (fun c hc => by
               have h2 := hU_card2 hq2 c (mme hc)
               have := csdi (U q c) {v}
               have := clc (inter_subset_right : U q c ∩ {v} ⊆ {v}); rw [csing] at this; dsimp only [Uq']; omega)
             (fun ca ha cb hb hne => by
               have hu := hU_pair q ca cb (hCqR (mme ha)) (hCqR (mme hb)) hne
               have hsub : U q ca ∪ U q cb ⊆ (Uq' ca ∪ Uq' cb) ∪ ({v} : (Finset (Fin 13))) := fun w hw => by
                 by_cases hwv : w = v; exact mur_ _ (hwv ▸ mss _)
                 rcases mump hw with h | h
                 · exact mul_ _ (mul_ _ (msdr ⟨h, fun hm => hwv (msmp hm)⟩))
                 · exact mul_ _ (mur_ _ (msdr ⟨h, fun hm => hwv (msmp hm)⟩))
               have := clc hsub; have := cul (Uq' ca ∪ Uq' cb) ({v} : (Finset (Fin 13))); rw [csing] at this; omega)
             (fun c hc ⟨h1, h2⟩ => heq1 c hc h1 h2)
         have hfp_U : ∀ c : ↑Cp', fp c ∈ U p c.1 := fun c => (msdp (hfp_mem c)).1
         have hfp_nv : ∀ c : ↑Cp', fp c ≠ v := fun c h => (msdp (hfp_mem c)).2 (h ▸ mss _)
         have hfp_nq : ∀ c : ↑Cp', fp c ≠ q := fun c h => hq_nUp c.1 (h ▸ hfp_U c)
         have hfq_U : ∀ c : ↑Cq', fq c ∈ U q c.1 := fun c => (msdp (hfq_mem c)).1
         have hfq_nv : ∀ c : ↑Cq', fq c ≠ v := fun c h => (msdp (hfq_mem c)).2 (h ▸ mss _)
         have hfq_np : ∀ c : ↑Cq', fq c ≠ p := fun c h => hp_nUq c.1 (h ▸ hfq_U c)
         obtain ⟨Nb0, a1, a2, a3, a4, a5, _, hcov_p0, hcov_q0, _, _, hmem0⟩ :=
           mk_nb_two e R hpq Cp' Cq' (fun c hc => hCpR (mme hc)) (fun c hc => hCqR (mme hc))
             (fun c hc => hpS c (mme hc)) (fun c hc => hqS c (mme hc))
             none (fun _ h => absurd h (by simp)) fp hfp_inj hfp_U hfp_nq fq hfq_inj hfq_U hfq_np hdj_pq
         refine add_v_pz Nb0 q hpq.symm hqU2 a1 a2 a3 a4 a5 hcov_p0
           (fun c hc => by by_cases h2 : c = c2; exact Or.inl ⟨h2, rfl⟩; exact Or.inr (hcov_q0 c (memr ⟨h2, hc⟩)))
           (fun z hz => by
             rcases hmem0 c1 z hz with ⟨h', _⟩ | ⟨hp', _⟩ | ⟨hq', _⟩
             · exact absurd h' (by simp)
             · exact absurd hp' (nmer _ _)
             · exact absurd (mme hq') hc1_nq)
           (fun z hz => by
             rcases hmem0 c2 z hz with ⟨h', _⟩ | ⟨hp', _⟩ | ⟨hq', _⟩
             · exact absurd h' (by simp)
             · exact absurd (mme hp') hc2_np
             · exact absurd hq' (nmer _ _))
           (fun c hm => by
             rcases hmem0 c {v, p} hm with ⟨h', _⟩ | ⟨hp', hEq⟩ | ⟨hq', hEq⟩
             · exact absurd h' (by simp)
             · have hv_in : v ∈ ({p, fp ⟨c, hp'⟩} : (Finset (Fin 13))) := hEq.symm ▸ mis _ _
               rcases mimp hv_in with h | h; exact hvp h; exact hfp_nv ⟨c, hp'⟩ (msmp h).symm
             · have hv_in : v ∈ ({q, fq ⟨c, hq'⟩} : (Finset (Fin 13))) := hEq.symm ▸ mis _ _
               rcases mimp hv_in with h | h; exact hvq h; exact hfq_nv ⟨c, hq'⟩ (msmp h).symm)
           (fun c hm => by
             rcases hmem0 c {v, q} hm with ⟨h', _⟩ | ⟨hp', hEq⟩ | ⟨hq', hEq⟩
             · exact absurd h' (by simp)
             · have hv_in : v ∈ ({p, fp ⟨c, hp'⟩} : (Finset (Fin 13))) := hEq.symm ▸ mis _ _
               rcases mimp hv_in with h | h; exact hvp h; exact hfp_nv ⟨c, hp'⟩ (msmp h).symm
             · have hv_in : v ∈ ({q, fq ⟨c, hq'⟩} : (Finset (Fin 13))) := hEq.symm ▸ mis _ _
               rcases mimp hv_in with h | h; exact hvq h; exact hfq_nv ⟨c, hq'⟩ (msmp h).symm)
   ·
     have hnLvq : ({v, q} : (Finset (Fin 13))) ∉ e.L := fun hL => hqU2 (hU_of_L hL (hqS c2 hc2q) hvq)
     have hv_nUq : ∀ c, v ∉ U q c := hnotU_of_notL (by rw [pair_comm]; exact hnLvq)
     have hW2_ge2 : 2 <= W2.card := by
       dsimp only [W2]; rw [eenm (fun h => hqU2 (mme h))]; exact hUv2_er_ge2
     have hz2_pick : ∃ z2 ∈ W2, ¬ (({p, q} : (Finset (Fin 13))) ∈ e.L /\ U q c2 = {p, z2}) := by
       by_cases hb : ∃ w, ({p, q} : (Finset (Fin 13))) ∈ e.L /\ U q c2 = {p, w}
       · obtain ⟨w, hLpq, hUeq⟩ := hb
         obtain ⟨z2, hz2⟩ := cp_p (by by_cases hm : w ∈ W2; rw [ceom hm]; omega; rw [eenm hm]; omega : 0 < (W2.erase w).card)
         refine ⟨z2, mme hz2, fun ⟨_, hEq⟩ => ?_⟩
         have hm : z2 ∈ ({p, w} : (Finset (Fin 13))) := hUeq ▸ (hEq ▸ mim (mss z2))
         rcases mimp hm with h | h
         · exact (memp (mme (mme hz2))).1 h
         · exact (memp hz2).1 (msmp h)
       · obtain ⟨z2, hz2⟩ := cp_p (by omega : 0 < W2.card)
         exact ⟨z2, hz2, fun h => hb ⟨z2, h⟩⟩
     obtain ⟨z2, hz2_W2, hz2_nbad⟩ := hz2_pick
     have hz2_nq : z2 ≠ q := (memp hz2_W2).1
     have hz2_np : z2 ≠ p := (memp (mme hz2_W2)).1
     have hz2_U2 : z2 ∈ U v c2 := mme (mme hz2_W2)
     let bad_q : Fin 7 -> (Finset (Fin 13)) := fun c => if c = c2 then {z2} else ∅
     have hbq_ok : ∀ c ∈ Cq, 1 <= (U q c \ ((if ({p, q} : (Finset (Fin 13))) ∈ e.L then {p} else ∅) ∪ bad_q c)).card := fun c hc => by
       have h2 := hU_card2 hq2 c hc
       by_cases h2c : c = c2
       · rw [h2c] at h2 ⊢; by_cases hLpq : ({p, q} : (Finset (Fin 13))) ∈ e.L
         · by_contra h0; push_neg at h0
           have hsub : U q c2 ⊆ {p, z2} := fun w hw => by
             by_contra hn
             have hm : w ∈ U q c2 \ ((if ({p, q} : (Finset (Fin 13))) ∈ e.L then {p} else ∅) ∪ bad_q c2) :=
               msdr ⟨hw, fun h => by
                 rw [if_pos hLpq] at h; dsimp only [bad_q] at h; rw [if_pos rfl] at h
                 rcases mump h with h1 | h1
                 · exact hn (msmp h1 ▸ mis _ _)
                 · exact hn (msmp h1 ▸ mim (mss _))⟩
             have := cp_r ⟨w, hm⟩; omega
           exact hz2_nbad ⟨hLpq, eoscl hsub (by rw [cpair hz2_np.symm]; omega)⟩
         · rw [if_neg hLpq, empty_union]; dsimp only [bad_q]; rw [if_pos rfl]
           have := csdi (U q c2) {z2}
           have := clc (inter_subset_right : U q c2 ∩ {z2} ⊆ {z2}); rw [csing] at this; omega
       · dsimp only [bad_q]; rw [if_neg h2c, union_empty]
         have hle : (if ({p, q} : (Finset (Fin 13))) ∈ e.L then ({p} : (Finset (Fin 13))) else ∅).card <= 1 := by split_ifs <;> simp
         have := csdi (U q c) (if ({p, q} : (Finset (Fin 13))) ∈ e.L then {p} else ∅)
         have := clc (inter_subset_right : U q c ∩ (if ({p, q} : (Finset (Fin 13))) ∈ e.L then {p} else ∅) ⊆ _); omega
     by_cases hcb : ∃ c_bad ∈ Cp', ({p, q} : (Finset (Fin 13))) ∈ e.L /\ U p c_bad = {v, q}
     · obtain ⟨c_bad, hcb_p', hLpq, hUp_cb⟩ := hcb
       have hcb_p : c_bad ∈ Cp := mme hcb_p'
       have hcb_ne1 : c_bad ≠ c1 := (memp hcb_p').1
       have hcb_ne2 : c_bad ≠ c2 := fun h => hc2_np (h ▸ hcb_p)
       have hcb_R : c_bad ∈ R := hCpR hcb_p
       have hq_nScb : q ∉ e.S c_bad := (msdp (hUp_cb ▸ mim (mss q) : q ∈ U p c_bad)).2
       have hdj_pqcb : Disjoint ({p, q} : (Finset (Fin 13))) (e.S c_bad) := dlp fun w hw hwS => by
         rcases mimp hw with rfl | hw'; exact hpS c_bad hcb_p hwS; rw [msmp hw'] at hwS; exact hq_nScb hwS
       let Cp'' := Cp'.erase c_bad
       let Cq'' := Cq.erase c_bad
       let Up'' : Fin 7 -> (Finset (Fin 13)) := fun c => U p c \ {v, q}
       let Uq'' : Fin 7 -> (Finset (Fin 13)) := fun c => U q c \ ({p} ∪ bad_q c)
       have hUp''_big : ∀ c ∈ Cp'', Cp''.card + 1 <= (Up'' c).card := fun c hc => by
         have hu := hU_pair p c_bad c hcb_R (hCpR (mme (mme hc))) (memp hc).1.symm
         have hsub : U p c_bad ∪ U p c ⊆ ({v, q} : (Finset (Fin 13))) ∪ Up'' c := fun w hw => by
           by_cases hm : w ∈ ({v, q} : (Finset (Fin 13))); exact mul_ _ hm
           rcases mump hw with h | h; exact absurd (hUp_cb ▸ h) hm; exact mur_ _ (msdr ⟨h, hm⟩)
         have := clc hsub; have := cul ({v, q} : (Finset (Fin 13))) (Up'' c); have := cpair hvq
         have hc1 : Cp''.card = Cp'.card - 1 := ceom hcb_p'; have := clc (esub c1 Cp); omega
       obtain ⟨fq, hfq_inj, hfq_mem⟩ := hall_single Cq'' Uq''
         (fun c hc => by have h := hbq_ok c (mme hc); rw [if_pos hLpq] at h; exact h)
         (fun ca ha cb hb hne => by
           have hu := hU_pair q ca cb (hCqR (mme ha)) (hCqR (mme hb)) hne
           have hsub : U q ca ∪ U q cb ⊆ (Uq'' ca ∪ Uq'' cb) ∪ ({p, z2} : (Finset (Fin 13))) := fun w hw => by
             by_cases hm : w ∈ ({p, z2} : (Finset (Fin 13))); exact mur_ _ hm
             have hnb : ∀ c, w ∉ ({p} : (Finset (Fin 13))) ∪ bad_q c := fun c h => by
               rcases mump h with h1 | h1; exact hm (msmp h1 ▸ mis _ _)
               dsimp only [bad_q] at h1; split_ifs at h1; exact hm (msmp h1 ▸ mim (mss _)); exact nme _ h1
             rcases mump hw with h | h
             · exact mul_ _ (mul_ _ (msdr ⟨h, hnb ca⟩))
             · exact mul_ _ (mur_ _ (msdr ⟨h, hnb cb⟩))
           have := clc hsub; have := cul (Uq'' ca ∪ Uq'' cb) ({p, z2} : (Finset (Fin 13))); have := cpair hz2_np.symm
           have := clc (esub c_bad Cq); dsimp only [Cq'']; omega)
       let Vp : Fin 7 -> (Finset (Fin 13)) := fun c => if hq : c ∈ Cq'' then (Up'' c).erase (fq ⟨c, hq⟩) else Up'' c
       have hVp_big : ∀ c ∈ Cp'', Cp''.card <= (Vp c).card := fun c hc => by
         have hb := hUp''_big c hc; dsimp only [Vp]; split_ifs with hq
         · by_cases hm : fq ⟨c, hq⟩ ∈ Up'' c; rw [ceom hm]; omega; rw [eenm hm]; omega
         · omega
       obtain ⟨fp, hfp_inj, hfp_mem'⟩ := hall_single Cp'' Vp
         (fun c hc => by have := hVp_big c hc; have := cp_r ⟨c, hc⟩; omega)
         (fun ca ha _ _ _ => (hVp_big ca ha).trans (clc subset_union_left))
       have hfp_mem : ∀ c : ↑Cp'', fp c ∈ Up'' c.1 := fun c => by
         have hm := hfp_mem' c; dsimp only [Vp] at hm; split_ifs at hm; exact mme hm; exact hm
       have hdj_pq : ∀ (c : Fin 7) (hp' : c ∈ Cp'') (hq' : c ∈ Cq''), fp ⟨c, hp'⟩ ≠ fq ⟨c, hq'⟩ := fun c hp' hq' hEq => by
         have hm := hfp_mem' ⟨c, hp'⟩; dsimp only [Vp] at hm; rw [dif_pos hq'] at hm; exact (memp hm).1 hEq
       have hfp_U : ∀ c : ↑Cp'', fp c ∈ U p c.1 := fun c => (msdp (hfp_mem c)).1
       have hfp_nq : ∀ c : ↑Cp'', fp c ≠ q := fun c h => (msdp (hfp_mem c)).2 (h ▸ mim (mss _))
       have hfp_nv : ∀ c : ↑Cp'', fp c ≠ v := fun c h => (msdp (hfp_mem c)).2 (h ▸ mis _ _)
       have hfq_U : ∀ c : ↑Cq'', fq c ∈ U q c.1 := fun c => (msdp (hfq_mem c)).1
       have hfq_np : ∀ c : ↑Cq'', fq c ≠ p := fun c h => (msdp (hfq_mem c)).2 (mul_ _ (h ▸ mss _))
       have hfq_nv : ∀ c : ↑Cq'', fq c ≠ v := fun c h => hv_nUq c.1 (h ▸ hfq_U c)
       obtain ⟨Nb0, a1, a2, a3, a4, a5, hm_cb, hcov_p0, hcov_q0, _, _, hmem0⟩ :=
         mk_nb_two e R hpq Cp'' Cq'' (fun c hc => hCpR (mme (mme hc))) (fun c hc => hCqR (mme hc))
           (fun c hc => hpS c (mme (mme hc))) (fun c hc => hqS c (mme hc))
           (some c_bad) (fun c h => by have hEq : c = c_bad := Option.some.inj h.symm; subst hEq; exact ⟨hcb_R, hLpq, hdj_pqcb, nmer _ _, nmer _ _⟩)
           fp hfp_inj hfp_U hfp_nq fq hfq_inj hfq_U hfq_np hdj_pq
       refine add_v_pz Nb0 z2 hz2_np hz2_U2 a1 a2 a3 a4 a5
         (fun c hc => by
           by_cases hb : c = c_bad; exact ⟨{p, q}, hb ▸ hm_cb c_bad rfl, mis _ _⟩
           exact hcov_p0 c (memr ⟨hb, hc⟩))
         (fun c hc => by
           by_cases hb : c = c_bad; exact Or.inr ⟨{p, q}, hb ▸ hm_cb c_bad rfl, mim (mss _)⟩
           exact Or.inr (hcov_q0 c (memr ⟨hb, hc⟩)))
         (fun z hz => by
           rcases hmem0 c1 z hz with ⟨hcb', _⟩ | ⟨hp', _⟩ | ⟨hq', rfl⟩
           · exact absurd (Option.some.inj hcb'.symm) hcb_ne1.symm
           · exact absurd (mme hp') (nmer _ _)
           · refine dlp fun w hw1 hw2 => ?_
             rcases mimp hw1 with rfl | hw1'
             · rcases mimp hw2 with h | h; exact hvq h; exact hfq_nv ⟨c1, hq'⟩ (msmp h).symm
             · rw [msmp hw1'] at hw2; rcases mimp hw2 with h | h; exact hpq h; exact hfq_np ⟨c1, hq'⟩ (msmp h).symm)
         (fun z hz => by
           rcases hmem0 c2 z hz with ⟨hcb', _⟩ | ⟨hp', _⟩ | ⟨hq', rfl⟩
           · exact absurd (Option.some.inj hcb'.symm) hcb_ne2.symm
           · exact absurd (mme (mme hp')) hc2_np
           · have hnz : fq ⟨c2, hq'⟩ ≠ z2 := fun h => (msdp (hfq_mem ⟨c2, hq'⟩)).2 (mur_ _ (by dsimp only [bad_q]; rw [if_pos rfl, h]; exact mss _))
             refine dlp fun w hw1 hw2 => ?_
             rcases mimp hw1 with rfl | hw1'
             · rcases mimp hw2 with h | h; exact hvq h; exact hfq_nv ⟨c2, hq'⟩ (msmp h).symm
             · rw [msmp hw1'] at hw2; rcases mimp hw2 with h | h; exact hz2_nq h; exact hnz (msmp h).symm)
         (fun c hm => by
           rcases hmem0 c {v, p} hm with ⟨_, hEq⟩ | ⟨hp', hEq⟩ | ⟨hq', hEq⟩
           · have hv_in : v ∈ ({p, q} : (Finset (Fin 13))) := hEq.symm ▸ mis _ _
             rcases mimp hv_in with h | h; exact hvp h; exact hvq (msmp h)
           · have hv_in : v ∈ ({p, fp ⟨c, hp'⟩} : (Finset (Fin 13))) := hEq.symm ▸ mis _ _
             rcases mimp hv_in with h | h; exact hvp h; exact hfp_nv ⟨c, hp'⟩ (msmp h).symm
           · have hv_in : v ∈ ({q, fq ⟨c, hq'⟩} : (Finset (Fin 13))) := hEq.symm ▸ mis _ _
             rcases mimp hv_in with h | h; exact hvq h; exact hfq_nv ⟨c, hq'⟩ (msmp h).symm)
         (fun c hm => by
           rcases hmem0 c {v, z2} hm with ⟨_, hEq⟩ | ⟨hp', hEq⟩ | ⟨hq', hEq⟩
           · have hv_in : v ∈ ({p, q} : (Finset (Fin 13))) := hEq.symm ▸ mis _ _
             rcases mimp hv_in with h | h; exact hvp h; exact hvq (msmp h)
           · have hp_in : p ∈ ({v, z2} : (Finset (Fin 13))) := hEq ▸ mis _ _
             rcases mimp hp_in with h | h; exact hvp h.symm; exact hz2_np (msmp h).symm
           · have hq_in : q ∈ ({v, z2} : (Finset (Fin 13))) := hEq ▸ mis _ _
             rcases mimp hq_in with h | h; exact hvq h.symm; exact hz2_nq (msmp h).symm)
     · push_neg at hcb
       obtain ⟨Nb0, a1, a2, a3, a4, a5, hcov_p0, hcov_q0, hpq_mem, hnvp, _, _, hbdq, hdom⟩ :=
         match_xy_T_pair e R hRm2 hvp hvq hpq hdp8 hdq8 Cp' Cq (fun c hc => hCpR (mme hc)) hCqR
           (fun c hc => hp2 c (mme hc)) hq2 hCp'_sl hCq_sl
           (by rw [hsh_p'q]; exact cp_p (by omega)) true false (fun _ => ∅) bad_q
           (fun _ _ => by simp) (fun c _ => by dsimp only [bad_q]; split_ifs <;> simp)
           (fun _ _ => nme _) (fun c _ h => by dsimp only [bad_q] at h; split_ifs at h; exact hz2_nq (msmp h).symm; exact nme _ h)
           (fun _ _ => rfl) (fun c hc => by dsimp only [bad_q]; rw [if_neg (fun h => by rw [hsh_p'q] at hc; exact hc2_nsh (h ▸ hc))])
           (fun c hc => by
             have h2 := hU_card2 hp2 c (mme hc)
             by_cases hLpq : ({p, q} : (Finset (Fin 13))) ∈ e.L
             · by_contra h0; push_neg at h0
               have hsub : U p c ⊆ {v, q} := fun w hw => by
                 by_contra hn
                 have hm' : w ∈ (((e.L.filter fun z => z.card = 2 /\ p ∈ z).biUnion fun z => z.erase p) \ e.S c) \
                   ((if true = true then {v} else ∅) ∪ (if ({p, q} : (Finset (Fin 13))) ∈ e.L then {q} else ∅) ∪ ∅) := by
                   rw [if_pos rfl, if_pos hLpq, union_empty]
                   exact msdr ⟨hw, fun h => by
                     rcases mump h with h1 | h1
                     · exact hn (msmp h1 ▸ mis _ _)
                     · exact hn (msmp h1 ▸ mim (mss _))⟩
                 have := cp_r ⟨w, hm'⟩; omega
               exact hcb c hc hLpq (eoscl hsub (by rw [cpair hvq]; omega))
             · rw [if_pos rfl, if_neg hLpq, union_empty, union_empty]
               have := csdi (U p c) {v}
               have := clc (inter_subset_right : U p c ∩ {v} ⊆ {v}); rw [csing] at this; change 1 <= (U p c \ {v}).card; omega)
           (fun c hc => by
             have h := hbq_ok c hc
             change 1 <= (U q c \ ((if false = true then {v} else ∅) ∪ (if ({p, q} : (Finset (Fin 13))) ∈ e.L then {p} else ∅) ∪ bad_q c)).card
             rw [if_neg (by simp), empty_union]; exact h)
           (Or.inl ⟨by simp, by
             have hsub : (Cq.filter fun c => (bad_q c).Nonempty) ⊆ {c2} := fun c hc => by
               have hne := (mfp hc).2; dsimp only [bad_q] at hne
               by_cases h : c = c2; exact h ▸ mss _; rw [if_neg h] at hne; exact absurd hne (by simp)
             have := clc hsub; rw [csing] at this; simp only [Bool.false_eq_true, ↓reduceIte]; omega⟩)
           (Or.inr (Or.inl rfl))
       refine add_v_pz Nb0 z2 hz2_np hz2_U2 a1 a2 a3 a4 a5 hcov_p0 (fun c hc => Or.inr (hcov_q0 c hc))
         (fun z hz => by
           have hzL := mfp (a1 c1 hz)
           have hq_in : q ∈ z := by
             rcases hpq_mem c1 z hz with hp_in | hq_in; exact absurd ((hdom c1 z hz).1 hp_in) (nmer _ _); exact hq_in
           have hp_nz : p ∉ z := fun hpz => nmer c1 Cp ((hdom c1 z hz).1 hpz)
           have hv_nz : v ∉ z := fun hvz => hnLvq (eoscl (isub hvz (ssir hq_in)) (by rw [cpair hvq, hzL.2]) ▸ hzL.1)
           refine dlp fun w hw1 hw2 => ?_; rcases mimp hw1 with rfl | hw1'; exact hv_nz hw2; exact hp_nz (msmp hw1' ▸ hw2))
         (fun z hz => by
           have hzL := mfp (a1 c2 hz)
           have hq_in : q ∈ z := by
             rcases hpq_mem c2 z hz with hp_in | hq_in; exact absurd (mme ((hdom c2 z hz).1 hp_in)) hc2_np; exact hq_in
           have hdj_z2 : Disjoint z {z2} := by have h := hbdq c2 hc2q z hz hq_in; dsimp only [bad_q] at h; rw [if_pos rfl] at h; exact h
           have hv_nz : v ∉ z := fun hvz => hnLvq (eoscl (isub hvz (ssir hq_in)) (by rw [cpair hvq, hzL.2]) ▸ hzL.1)
           refine dlp fun w hw1 hw2 => ?_; rcases mimp hw1 with rfl | hw1'; exact hv_nz hw2; exact dl_p hdj_z2 hw2 (msmp hw1' ▸ mss _))
         (hnvp rfl)
         (fun c hm => by
           rcases hpq_mem c {v, z2} hm with h | h
           · rcases mimp h with h1 | h1; exact hvp h1.symm; exact hz2_np (msmp h1).symm
           · rcases mimp h with h1 | h1; exact hvq h1.symm; exact hz2_nq (msmp h1).symm)
 ·
   by_cases hc2p : c2 ∈ Cp
   ·
     have hc2_p' : c2 ∈ Cp' := memr ⟨hc12.symm, hc2p⟩
     have hCp_ge3 : 3 <= Cp.card := by
       have := clc (isub hc2p (inter_subset_left : Cp ∩ Cq ⊆ Cp)); rw [cinm hc2_nsh] at this; omega
     have hdp9 : 9 <= e.d2 p := by omega
     let Fp : (Finset (Fin 13)) := {v} ∪ (if ({p, q} : (Finset (Fin 13))) ∈ e.L then {q} else ∅)
     by_cases hB3a : ∃ z2 ∈ W2, 1 <= (U p c2 \ (Fp ∪ {z2})).card
     · obtain ⟨z2, hz2_W2, hz2_ok⟩ := hB3a
       have hz2_nq : z2 ≠ q := (memp hz2_W2).1
       have hz2_np : z2 ≠ p := (memp (mme hz2_W2)).1
       have hz2_U2 : z2 ∈ U v c2 := mme (mme hz2_W2)
       have hz2_nv : z2 ≠ v := (edge_of_N2 e.L e.hlin (msdp hz2_U2).1).2.2
       by_cases hcb : ∃ c_bad ∈ Cp'.erase c2, ({p, q} : (Finset (Fin 13))) ∈ e.L /\ U p c_bad = {v, q}
       · obtain ⟨c_bad, hcb_p'', hLpq, hUp_cb⟩ := hcb
         have hcb_ne2 : c_bad ≠ c2 := (memp hcb_p'').1
         have hcb_p' : c_bad ∈ Cp' := mme hcb_p''
         have hcb_ne1 : c_bad ≠ c1 := (memp hcb_p').1
         have hcb_p : c_bad ∈ Cp := mme hcb_p'
         have hcb_R : c_bad ∈ R := hCpR hcb_p
         have hq_nScb : q ∉ e.S c_bad := (msdp (hUp_cb ▸ mim (mss q) : q ∈ U p c_bad)).2
         have hdj_pqcb : Disjoint ({p, q} : (Finset (Fin 13))) (e.S c_bad) := dlp fun w hw hwS => by
           rcases mimp hw with rfl | hw'; exact hpS c_bad hcb_p hwS; rw [msmp hw'] at hwS; exact hq_nScb hwS
         let Cp'' := Cp'.erase c_bad
         let Cq'' := Cq.erase c_bad
         let bad2 : Fin 7 -> (Finset (Fin 13)) := fun c => if c = c2 then {z2} else ∅
         let Up'' : Fin 7 -> (Finset (Fin 13)) := fun c => U p c \ ({v, q} ∪ bad2 c)
         let Uq'' : Fin 7 -> (Finset (Fin 13)) := fun c => U q c \ {p}
         obtain ⟨fq, hfq_inj, hfq_mem⟩ := hall_single Cq'' Uq''
           (fun c hc => by
             have h2 := hU_card2 hq2 c (mme hc)
             have := csdi (U q c) {p}
             have := clc (inter_subset_right : U q c ∩ {p} ⊆ {p}); rw [csing] at this; dsimp only [Uq'']; omega)
           (fun ca ha cb hb hne => by
             have hu := hU_pair q ca cb (hCqR (mme ha)) (hCqR (mme hb)) hne
             have hsub : U q ca ∪ U q cb ⊆ (Uq'' ca ∪ Uq'' cb) ∪ ({p} : (Finset (Fin 13))) := fun w hw => by
               by_cases hwp : w = p; exact mur_ _ (hwp ▸ mss _)
               rcases mump hw with h | h
               · exact mul_ _ (mul_ _ (msdr ⟨h, fun hm => hwp (msmp hm)⟩))
               · exact mul_ _ (mur_ _ (msdr ⟨h, fun hm => hwp (msmp hm)⟩))
             have := clc hsub; have := cul (Uq'' ca ∪ Uq'' cb) ({p} : (Finset (Fin 13))); rw [csing] at this
             have := clc (esub c_bad Cq); dsimp only [Cq'']; omega)
         let Vp : Fin 7 -> (Finset (Fin 13)) := fun c => if hq : c ∈ Cq'' then (Up'' c).erase (fq ⟨c, hq⟩) else Up'' c
         have hVp_big : ∀ c ∈ Cp'', Cp''.card <= (Vp c).card := fun c hc => by
           have hu := hU_pair p c_bad c hcb_R (hCpR (mme (mme hc))) (memp hc).1.symm
           have hsub0 : U p c_bad ∪ U p c ⊆ ({v, q} : (Finset (Fin 13))) ∪ (U p c \ {v, q}) := fun w hw => by
             by_cases hm : w ∈ ({v, q} : (Finset (Fin 13))); exact mul_ _ hm
             rcases mump hw with h | h; exact absurd (hUp_cb ▸ h) hm; exact mur_ _ (msdr ⟨h, hm⟩)
           have := clc hsub0; have := cul ({v, q} : (Finset (Fin 13))) (U p c \ {v, q}); have := cpair hvq
           have hc_er : Cp''.card = Cp'.card - 1 := ceom hcb_p'; have := clc (esub c1 Cp)
           have hbig : Cp''.card + 1 <= (U p c \ {v, q}).card := by dsimp only [Cp'] at hc_er; omega
           by_cases h2c : c = c2
           · rw [h2c] at hbig ⊢
             have hnq'' : c2 ∉ Cq'' := fun h => hc2q (mme h)
             dsimp only [Vp]; rw [dif_neg hnq'']
             have hsub1 : U p c2 \ {v, q} ⊆ insert z2 (Up'' c2) := fun w hw => by
               by_cases hww : w = z2; exact hww ▸ mis _ _
               exact mim (msdr ⟨(msdp hw).1, fun hm => by
                 rcases mump hm with h1 | h1; exact (msdp hw).2 h1
                 dsimp only [bad2] at h1; rw [if_pos rfl] at h1; exact hww (msmp h1)⟩)
             have := clc hsub1; have := cil z2 (Up'' c2); omega
           · have hUeq : Up'' c = U p c \ {v, q} := by dsimp only [Up'', bad2]; rw [if_neg h2c, union_empty]
             dsimp only [Vp]; rw [hUeq]; split_ifs with hq
             · by_cases hm : fq ⟨c, hq⟩ ∈ U p c \ {v, q}; rw [ceom hm]; omega; rw [eenm hm]; omega
             · omega
         obtain ⟨fp, hfp_inj, hfp_mem'⟩ := hall_single Cp'' Vp
           (fun c hc => by have := hVp_big c hc; have := cp_r ⟨c, hc⟩; omega)
           (fun ca ha _ _ _ => (hVp_big ca ha).trans (clc subset_union_left))
         have hfp_mem : ∀ c : ↑Cp'', fp c ∈ Up'' c.1 := fun c => by
           have hm := hfp_mem' c; dsimp only [Vp] at hm; split_ifs at hm; exact mme hm; exact hm
         have hfp_U : ∀ c : ↑Cp'', fp c ∈ U p c.1 := fun c => (msdp (hfp_mem c)).1
         have hfp_nv : ∀ c : ↑Cp'', fp c ≠ v := fun c h => (msdp (hfp_mem c)).2 (mul_ _ (h ▸ mis _ _))
         have hfp_nq : ∀ c : ↑Cp'', fp c ≠ q := fun c h => (msdp (hfp_mem c)).2 (mul_ _ (h ▸ mim (mss _)))
         have hfq_U : ∀ c : ↑Cq'', fq c ∈ U q c.1 := fun c => (msdp (hfq_mem c)).1
         have hfq_np : ∀ c : ↑Cq'', fq c ≠ p := fun c h => (msdp (hfq_mem c)).2 (h ▸ mss _)
         obtain ⟨Nb0, a1, a2, a3, a4, a5, hm_cb, hcov_p0, hcov_q0, _, _, hmem0⟩ :=
           mk_nb_two e R hpq Cp'' Cq'' (fun c hc => hCpR (mme (mme hc))) (fun c hc => hCqR (mme hc))
             (fun c hc => hpS c (mme (mme hc))) (fun c hc => hqS c (mme hc))
             (some c_bad) (fun c h => by have hEq : c = c_bad := Option.some.inj h.symm; subst hEq; exact ⟨hcb_R, hLpq, hdj_pqcb, nmer _ _, nmer _ _⟩)
             fp hfp_inj hfp_U hfp_nq fq hfq_inj hfq_U hfq_np (fun c hp' hq' hEq => by
               have hm := hfp_mem' ⟨c, hp'⟩; dsimp only [Vp] at hm; rw [dif_pos hq'] at hm; exact (memp hm).1 hEq)
         refine add_v_pz Nb0 z2 hz2_np hz2_U2 a1 a2 a3 a4 a5
           (fun c hc => by
             by_cases hb : c = c_bad; exact ⟨{p, q}, hb ▸ hm_cb c_bad rfl, mis _ _⟩
             exact hcov_p0 c (memr ⟨hb, hc⟩))
           (fun c hc => by
             by_cases hb : c = c_bad; exact Or.inr ⟨{p, q}, hb ▸ hm_cb c_bad rfl, mim (mss _)⟩
             exact Or.inr (hcov_q0 c (memr ⟨hb, hc⟩)))
           (fun z hz => by
             rcases hmem0 c1 z hz with ⟨hcb', _⟩ | ⟨hp', _⟩ | ⟨hq', rfl⟩
             · exact absurd (Option.some.inj hcb'.symm) hcb_ne1.symm
             · exact absurd (mme hp') (nmer _ _)
             · have hc1q : c1 ∈ Cq := mme hq'
               have hfq_nv1 : fq ⟨c1, hq'⟩ ≠ v := fun h => hnotU_of_notL (by rw [pair_comm]; exact hc1q_nLvq hc1q) c1 (h ▸ hfq_U ⟨c1, hq'⟩)
               refine dlp fun w hw1 hw2 => ?_
               rcases mimp hw1 with rfl | hw1'
               · rcases mimp hw2 with h | h; exact hvq h; exact hfq_nv1 (msmp h).symm
               · rw [msmp hw1'] at hw2; rcases mimp hw2 with h | h; exact hpq h; exact hfq_np ⟨c1, hq'⟩ (msmp h).symm)
           (fun z hz => by
             rcases hmem0 c2 z hz with ⟨hcb', _⟩ | ⟨hp', rfl⟩ | ⟨hq', _⟩
             · exact absurd (Option.some.inj hcb'.symm) hcb_ne2.symm
             · have hnz : fp ⟨c2, hp'⟩ ≠ z2 := fun h => (msdp (hfp_mem ⟨c2, hp'⟩)).2 (mur_ _ (by dsimp only [bad2]; rw [if_pos rfl, h]; exact mss _))
               refine dlp fun w hw1 hw2 => ?_
               rcases mimp hw1 with rfl | hw1'
               · rcases mimp hw2 with h | h; exact hvp h; exact hfp_nv ⟨c2, hp'⟩ (msmp h).symm
               · rw [msmp hw1'] at hw2; rcases mimp hw2 with h | h; exact hz2_np h; exact hnz (msmp h).symm
             · exact absurd (mme hq') hc2q)
           (fun c hm => by
             rcases hmem0 c {v, p} hm with ⟨_, hEq⟩ | ⟨hp', hEq⟩ | ⟨hq', hEq⟩
             · have hv_in : v ∈ ({p, q} : (Finset (Fin 13))) := hEq.symm ▸ mis _ _
               rcases mimp hv_in with h | h; exact hvp h; exact hvq (msmp h)
             · have hv_in : v ∈ ({p, fp ⟨c, hp'⟩} : (Finset (Fin 13))) := hEq.symm ▸ mis _ _
               rcases mimp hv_in with h | h; exact hvp h; exact hfp_nv ⟨c, hp'⟩ (msmp h).symm
             · have hq_in : q ∈ ({v, p} : (Finset (Fin 13))) := hEq ▸ mis _ _
               rcases mimp hq_in with h | h; exact hvq h.symm; exact hpq (msmp h).symm)
           (fun c hm => by
             rcases hmem0 c {v, z2} hm with ⟨_, hEq⟩ | ⟨hp', hEq⟩ | ⟨hq', hEq⟩
             · have hv_in : v ∈ ({p, q} : (Finset (Fin 13))) := hEq.symm ▸ mis _ _
               rcases mimp hv_in with h | h; exact hvp h; exact hvq (msmp h)
             · have hp_in : p ∈ ({v, z2} : (Finset (Fin 13))) := hEq ▸ mis _ _
               rcases mimp hp_in with h | h; exact hvp h.symm; exact hz2_np (msmp h).symm
             · have hq_in : q ∈ ({v, z2} : (Finset (Fin 13))) := hEq ▸ mis _ _
               rcases mimp hq_in with h | h; exact hvq h.symm; exact hz2_nq (msmp h).symm)
       · push_neg at hcb
         let bad_p : Fin 7 -> (Finset (Fin 13)) := fun c => if c = c2 then {z2} else ∅
         obtain ⟨Nb0, a1, a2, a3, a4, a5, hcov_p0, hcov_q0, hpq_mem, hnvp, _, hbdp, _, hdom⟩ :=
           match_xy_T_pair e R hRm2 hvp hvq hpq hdp8 hdq8 Cp' Cq (fun c hc => hCpR (mme hc)) hCqR
             (fun c hc => hp2 c (mme hc)) hq2 hCp'_sl hCq_sl
             (by rw [hsh_p'q]; exact cp_p (by omega)) true false bad_p (fun _ => ∅)
             (fun c _ => by dsimp only [bad_p]; split_ifs <;> simp) (fun _ _ => by simp)
             (fun c _ h => by dsimp only [bad_p] at h; split_ifs at h; exact hz2_np (msmp h).symm; exact nme _ h)
             (fun _ _ => nme _)
             (fun c hc => by dsimp only [bad_p]; rw [if_neg (fun h => by rw [hsh_p'q] at hc; exact hc2_nsh (h ▸ hc))]) (fun _ _ => rfl)
             (fun c hc => by
               by_cases h2c : c = c2
               · rw [h2c]
                 change 1 <= (U p c2 \ ((if true = true then {v} else ∅) ∪ (if ({p, q} : (Finset (Fin 13))) ∈ e.L then {q} else ∅) ∪ bad_p c2)).card
                 rw [if_pos rfl]; dsimp only [bad_p]; rw [if_pos rfl]; exact hz2_ok
               · have h2 := hU_card2 hp2 c (mme hc)
                 change 1 <= (U p c \ ((if true = true then {v} else ∅) ∪ (if ({p, q} : (Finset (Fin 13))) ∈ e.L then {q} else ∅) ∪ bad_p c)).card
                 dsimp only [bad_p]; rw [if_pos rfl, if_neg h2c, union_empty]
                 by_cases hLpq : ({p, q} : (Finset (Fin 13))) ∈ e.L
                 · rw [if_pos hLpq]; by_contra h0; push_neg at h0
                   have hsub : U p c ⊆ {v, q} := fun w hw => by
                     by_contra hn
                     have hm : w ∈ U p c \ ({v} ∪ {q}) := msdr ⟨hw, fun h => by
                       rcases mump h with h1 | h1
                       · exact hn (msmp h1 ▸ mis _ _)
                       · exact hn (msmp h1 ▸ mim (mss _))⟩
                     have := cp_r ⟨w, hm⟩; omega
                   exact hcb c (memr ⟨h2c, hc⟩) hLpq (eoscl hsub (by rw [cpair hvq]; omega))
                 · rw [if_neg hLpq, union_empty]
                   have := csdi (U p c) {v}
                   have := clc (inter_subset_right : U p c ∩ {v} ⊆ {v}); rw [csing] at this; omega)
             (fun c hc => by
               have h2 := hU_card2 hq2 c hc
               change 1 <= (U q c \ ((if false = true then {v} else ∅) ∪ (if ({p, q} : (Finset (Fin 13))) ∈ e.L then {p} else ∅) ∪ ∅)).card
               rw [if_neg (by simp), empty_union, union_empty]
               have hle : (if ({p, q} : (Finset (Fin 13))) ∈ e.L then ({p} : (Finset (Fin 13))) else ∅).card <= 1 := by split_ifs <;> simp
               have := csdi (U q c) (if ({p, q} : (Finset (Fin 13))) ∈ e.L then {p} else ∅)
               have := clc (inter_subset_right : U q c ∩ (if ({p, q} : (Finset (Fin 13))) ∈ e.L then {p} else ∅) ⊆ _); omega)
             (Or.inr (Or.inl ⟨by
               have hsub : (Cp'.filter fun c => (bad_p c).Nonempty) ⊆ {c2} := fun c hc => by
                 have hne := (mfp hc).2; dsimp only [bad_p] at hne
                 by_cases h : c = c2; exact h ▸ mss _; rw [if_neg h] at hne; exact absurd hne (by simp)
               have := clc hsub; rw [csing] at this; simp only [↓reduceIte]; omega, by simp⟩))
             (Or.inr (Or.inl rfl))
         refine add_v_pz Nb0 z2 hz2_np hz2_U2 a1 a2 a3 a4 a5 hcov_p0 (fun c hc => Or.inr (hcov_q0 c hc))
           (fun z hz => by
             have hzL := mfp (a1 c1 hz)
             have hq_in : q ∈ z := by
               rcases hpq_mem c1 z hz with hp_in | hq_in; exact absurd ((hdom c1 z hz).1 hp_in) (nmer _ _); exact hq_in
             have hc1q : c1 ∈ Cq := (hdom c1 z hz).2 hq_in
             have hp_nz : p ∉ z := fun hpz => nmer c1 Cp ((hdom c1 z hz).1 hpz)
             have hv_nz : v ∉ z := fun hvz => hc1q_nLvq hc1q (eoscl (isub hvz (ssir hq_in)) (by rw [cpair hvq, hzL.2]) ▸ hzL.1)
             refine dlp fun w hw1 hw2 => ?_; rcases mimp hw1 with rfl | hw1'; exact hv_nz hw2; exact hp_nz (msmp hw1' ▸ hw2))
           (fun z hz => by
             have hzL := mfp (a1 c2 hz)
             have hp_in : p ∈ z := by
               rcases hpq_mem c2 z hz with hp_in | hq_in; exact hp_in; exact absurd ((hdom c2 z hz).2 hq_in) hc2q
             have hdj_z2 : Disjoint z {z2} := by have h := hbdp c2 hc2_p' z hz hp_in; dsimp only [bad_p] at h; rw [if_pos rfl] at h; exact h
             have hv_nz : v ∉ z := fun hvz => hnvp rfl c2 (eoscl (isub hvz (ssir hp_in)) (by rw [cpair hvp, hzL.2]) ▸ hz)
             refine dlp fun w hw1 hw2 => ?_; rcases mimp hw1 with rfl | hw1'; exact hv_nz hw2; exact dl_p hdj_z2 hw2 (msmp hw1' ▸ mss _))
           (hnvp rfl)
           (fun c hm => by
             rcases hpq_mem c {v, z2} hm with h | h
             · rcases mimp h with h1 | h1; exact hvp h1.symm; exact hz2_np (msmp h1).symm
             · rcases mimp h with h1 | h1; exact hvq h1.symm; exact hz2_nq (msmp h1).symm)
     ·
       push_neg at hB3a
       obtain ⟨z2, hz2_W2⟩ := cp_p (by omega : 0 < W2.card)
       have hz2_nq : z2 ≠ q := (memp hz2_W2).1
       have hz2_np : z2 ≠ p := (memp (mme hz2_W2)).1
       have hz2_U2 : z2 ∈ U v c2 := mme (mme hz2_W2)
       have hz2_nv : z2 ≠ v := (edge_of_N2 e.L e.hlin (msdp hz2_U2).1).2.2
       have hUp2_sub : U p c2 ⊆ Fp ∪ {z2} := fun w hw => by
         by_contra hn; have h0 := hB3a z2 hz2_W2
         have := cp_r ⟨w, (msdr ⟨hw, hn⟩ : w ∈ U p c2 \ (Fp ∪ {z2}))⟩; omega
       by_cases hq_Up2 : ({p, q} : (Finset (Fin 13))) ∈ e.L /\ q ∈ U p c2
       ·
         obtain ⟨hLpq, hq_in2⟩ := hq_Up2
         have hq_nSc2 : q ∉ e.S c2 := (msdp hq_in2).2
         have hdj_pqc2 : Disjoint ({p, q} : (Finset (Fin 13))) (e.S c2) := dlp fun w hw hwS => by
           rcases mimp hw with rfl | hw'; exact hpS c2 hc2p hwS; rw [msmp hw'] at hwS; exact hq_nSc2 hwS
         let Cp'' := Cp'.erase c2
         let Up'' : Fin 7 -> (Finset (Fin 13)) := fun c => U p c \ {v, q}
         let Uq'' : Fin 7 -> (Finset (Fin 13)) := fun c => U q c \ {p}
         have hUp''_ge2 : ∀ c ∈ Cp'', 2 <= (Up'' c).card := fun c hc => by
           have hu := hU_pair p c2 c hc2R (hCpR (mme (mme hc))) (memp hc).1.symm
           have hsub : U p c2 ∪ U p c ⊆ ({v, q, z2} : (Finset (Fin 13))) ∪ Up'' c := fun w hw => by
             by_cases hm : w ∈ ({v, q, z2} : (Finset (Fin 13))); exact mul_ _ hm
             rcases mump hw with h | h
             · have h1 := hUp2_sub h; dsimp only [Fp] at h1; rw [if_pos hLpq] at h1
               rcases mump h1 with h2 | h2
               · rcases mump h2 with h3 | h3
                 · exact absurd (msmp h3 ▸ mis _ _) hm
                 · exact absurd (msmp h3 ▸ mim (mis _ _)) hm
               · exact absurd (msmp h2 ▸ mim (mim (mss _))) hm
             · exact mur_ _ (msdr ⟨h, fun h' => by
                 rcases mimp h' with h1 | h1; exact hm (h1 ▸ mis _ _)
                 exact hm (msmp h1 ▸ mim (mis _ _))⟩)
           have := clc hsub; have := cul ({v, q, z2} : (Finset (Fin 13))) (Up'' c)
           have hc3 : ({v, q, z2} : (Finset (Fin 13))).card <= 3 := (cil v {q, z2}).trans (by have := cil q {z2}; rw [csing] at this; omega)
           omega
         obtain ⟨fp, fq, hfp_inj, hfp_mem, hfq_inj, hfq_mem, hdj_pq⟩ :=
           hall_two_general Cp'' Cq Up'' Uq''
             (fun c hc => by have := hUp''_ge2 c hc; omega)
             (fun ca ha cb hb hne => by
               have hu := hU_pair p ca cb (hCpR (mme (mme ha))) (hCpR (mme (mme hb))) hne
               have hsub : U p ca ∪ U p cb ⊆ (Up'' ca ∪ Up'' cb) ∪ ({v, q} : (Finset (Fin 13))) := fun w hw => by
                 by_cases hm : w ∈ ({v, q} : (Finset (Fin 13))); exact mur_ _ hm
                 rcases mump hw with h | h
                 · exact mul_ _ (mul_ _ (msdr ⟨h, hm⟩))
                 · exact mul_ _ (mur_ _ (msdr ⟨h, hm⟩))
               have := clc hsub; have := cul (Up'' ca ∪ Up'' cb) ({v, q} : (Finset (Fin 13))); have := cpair hvq
               have hc_er : Cp''.card = Cp'.card - 1 := ceom hc2_p'; omega)
             (fun c hc => by
               have h2 := hU_card2 hq2 c hc
               have := csdi (U q c) {p}
               have := clc (inter_subset_right : U q c ∩ {p} ⊆ {p}); rw [csing] at this; dsimp only [Uq'']; omega)
             (fun ca ha cb hb hne => by
               have hu := hU_pair q ca cb (hCqR ha) (hCqR hb) hne
               have hsub : U q ca ∪ U q cb ⊆ (Uq'' ca ∪ Uq'' cb) ∪ ({p} : (Finset (Fin 13))) := fun w hw => by
                 by_cases hwp : w = p; exact mur_ _ (hwp ▸ mss _)
                 rcases mump hw with h | h
                 · exact mul_ _ (mul_ _ (msdr ⟨h, fun hm => hwp (msmp hm)⟩))
                 · exact mul_ _ (mur_ _ (msdr ⟨h, fun hm => hwp (msmp hm)⟩))
               have := clc hsub; have := cul (Uq'' ca ∪ Uq'' cb) ({p} : (Finset (Fin 13))); rw [csing] at this; omega)
             (fun c hc ⟨_, h1⟩ => by have := hUp''_ge2 c (minp hc).1; omega)
         have hfp_U : ∀ c : ↑Cp'', fp c ∈ U p c.1 := fun c => (msdp (hfp_mem c)).1
         have hfp_nv : ∀ c : ↑Cp'', fp c ≠ v := fun c h => (msdp (hfp_mem c)).2 (h ▸ mis _ _)
         have hfp_nq : ∀ c : ↑Cp'', fp c ≠ q := fun c h => (msdp (hfp_mem c)).2 (h ▸ mim (mss _))
         have hfq_U : ∀ c : ↑Cq, fq c ∈ U q c.1 := fun c => (msdp (hfq_mem c)).1
         have hfq_np : ∀ c : ↑Cq, fq c ≠ p := fun c h => (msdp (hfq_mem c)).2 (h ▸ mss _)
         obtain ⟨Nb0, a1, a2, a3, a4, a5, hm_c2, hcov_p0, hcov_q0, _, _, hmem0⟩ :=
           mk_nb_two e R hpq Cp'' Cq (fun c hc => hCpR (mme (mme hc))) hCqR
             (fun c hc => hpS c (mme (mme hc))) hqS
             (some c2) (fun c h => by have hEq : c = c2 := Option.some.inj h.symm; subst hEq; exact ⟨hc2R, hLpq, hdj_pqc2, nmer _ _, hc2q⟩)
             fp hfp_inj hfp_U hfp_nq fq hfq_inj hfq_U hfq_np hdj_pq
         refine add_v_pz Nb0 z2 hz2_np hz2_U2 a1 a2 a3 a4 a5
           (fun c hc => by
             by_cases h2 : c = c2; exact ⟨{p, q}, h2 ▸ hm_c2 c2 rfl, mis _ _⟩
             exact hcov_p0 c (memr ⟨h2, hc⟩))
           (fun c hc => Or.inr (hcov_q0 c hc))
           (fun z hz => by
             rcases hmem0 c1 z hz with ⟨hc2', _⟩ | ⟨hp', _⟩ | ⟨hq', rfl⟩
             · exact absurd (Option.some.inj hc2'.symm) hc12
             · exact absurd (mme hp') (nmer _ _)
             · have hfq_nv1 : fq ⟨c1, hq'⟩ ≠ v := fun h => hnotU_of_notL (by rw [pair_comm]; exact hc1q_nLvq hq') c1 (h ▸ hfq_U ⟨c1, hq'⟩)
               refine dlp fun w hw1 hw2 => ?_
               rcases mimp hw1 with rfl | hw1'
               · rcases mimp hw2 with h | h; exact hvq h; exact hfq_nv1 (msmp h).symm
               · rw [msmp hw1'] at hw2; rcases mimp hw2 with h | h; exact hpq h; exact hfq_np ⟨c1, hq'⟩ (msmp h).symm)
           (fun z hz => by
             rcases hmem0 c2 z hz with ⟨_, rfl⟩ | ⟨hp', _⟩ | ⟨hq', _⟩
             · refine dlp fun w hw1 hw2 => ?_
               rcases mimp hw1 with rfl | hw1'
               · rcases mimp hw2 with h | h; exact hvp h; exact hvq (msmp h)
               · rw [msmp hw1'] at hw2; rcases mimp hw2 with h | h; exact hz2_np h; exact hz2_nq (msmp h)
             · exact absurd hp' (nmer _ _)
             · exact absurd hq' hc2q)
           (fun c hm => by
             rcases hmem0 c {v, p} hm with ⟨_, hEq⟩ | ⟨hp', hEq⟩ | ⟨hq', hEq⟩
             · have hv_in : v ∈ ({p, q} : (Finset (Fin 13))) := hEq.symm ▸ mis _ _
               rcases mimp hv_in with h | h; exact hvp h; exact hvq (msmp h)
             · have hv_in : v ∈ ({p, fp ⟨c, hp'⟩} : (Finset (Fin 13))) := hEq.symm ▸ mis _ _
               rcases mimp hv_in with h | h; exact hvp h; exact hfp_nv ⟨c, hp'⟩ (msmp h).symm
             · have hq_in : q ∈ ({v, p} : (Finset (Fin 13))) := hEq ▸ mis _ _
               rcases mimp hq_in with h | h; exact hvq h.symm; exact hpq (msmp h).symm)
           (fun c hm => by
             rcases hmem0 c {v, z2} hm with ⟨_, hEq⟩ | ⟨hp', hEq⟩ | ⟨hq', hEq⟩
             · have hv_in : v ∈ ({p, q} : (Finset (Fin 13))) := hEq.symm ▸ mis _ _
               rcases mimp hv_in with h | h; exact hvp h; exact hvq (msmp h)
             · have hp_in : p ∈ ({v, z2} : (Finset (Fin 13))) := hEq ▸ mis _ _
               rcases mimp hp_in with h | h; exact hvp h.symm; exact hz2_np (msmp h).symm
             · have hq_in : q ∈ ({v, z2} : (Finset (Fin 13))) := hEq ▸ mis _ _
               rcases mimp hq_in with h | h; exact hvq h.symm; exact hz2_nq (msmp h).symm)
       ·
         have hUp2_eq : U p c2 = {v, z2} := by
           have hsub : U p c2 ⊆ {v, z2} := fun w hw => by
             have h1 := hUp2_sub hw; dsimp only [Fp] at h1
             rcases mump h1 with h2 | h2
             · rcases mump h2 with h3 | h3
               · exact msmp h3 ▸ mis _ _
               · split_ifs at h3 with hLpq
                 · exact absurd ⟨hLpq, msmp h3 ▸ hw⟩ hq_Up2
                 · exact absurd h3 (nme _)
             · exact msmp h2 ▸ mim (mss _)
           have h2 := hU_card2 hp2 c2 hc2p
           exact eoscl hsub (by rw [cpair hz2_nv.symm]; omega)
         have hW2_1 : W2.card = 1 := by
           have hsub : W2 ⊆ {z2} := fun z' hz' => by
             by_contra hne
             have hz2_in : z2 ∈ U p c2 \ (Fp ∪ {z'}) := msdr ⟨hUp2_eq ▸ mim (mss z2), fun hm => by
               rcases mump hm with h1 | h1
               · dsimp only [Fp] at h1; rcases mump h1 with h2 | h2
                 · exact hz2_nv (msmp h2)
                 · split_ifs at h2; exact hz2_nq (msmp h2); exact nme _ h2
               · exact hne (mem_singleton.mpr (msmp h1).symm)⟩
             have := hB3a z' hz'; have := cp_r ⟨z2, hz2_in⟩; omega
           have := clc hsub; rw [csing] at this; omega
         have hqU2 : q ∈ U v c2 := by
           by_contra hnq
           have hW2_eq : W2 = (U v c2).erase p := eenm (fun h => hnq (mme h))
           rw [hW2_eq] at hW2_1; omega
         have hLvq : ({v, q} : (Finset (Fin 13))) ∈ e.L := (edge_of_N2 e.L e.hlin (msdp hqU2).1).1
         have hc1_nq : c1 ∉ Cq := fun h => hc1q_nLvq h hLvq
         have hz2_Up2 : z2 ∈ U p c2 := hUp2_eq ▸ mim (mss _)
         obtain ⟨hLpz2, _, _⟩ := edge_of_N2 e.L e.hlin (msdp hz2_Up2).1
         have hdj_pz2 : Disjoint ({p, z2} : (Finset (Fin 13))) (e.S c2) := dlp fun w hw hwS => by
           rcases mimp hw with rfl | hw'; exact hpS c2 hc2p hwS; rw [msmp hw'] at hwS; exact (msdp hz2_Up2).2 hwS
         let Cp'' := Cp'.erase c2
         have hUp_big : ∀ c ∈ Cp'', Cp.card <= (U p c \ {v, z2}).card := fun c hc => by
           have hu := hU_pair p c2 c hc2R (hCpR (mme (mme hc))) (memp hc).1.symm
           have hsub : U p c2 ∪ U p c ⊆ ({v, z2} : (Finset (Fin 13))) ∪ (U p c \ {v, z2}) := fun w hw => by
             by_cases hm : w ∈ ({v, z2} : (Finset (Fin 13))); exact mul_ _ hm
             rcases mump hw with h | h; exact absurd (hUp2_eq ▸ h) hm; exact mur_ _ (msdr ⟨h, hm⟩)
           have := clc hsub; have := cul ({v, z2} : (Finset (Fin 13))) (U p c \ {v, z2}); have := cpair hz2_nv.symm; omega
         have finish_pz2 : ∀ (Nb0 : Fin 7 -> Finset (Finset (Fin 13))),
             (∀ c, Nb0 c ⊆ e.L.filter fun z => z.card = 2) ->
             (∀ c, ∀ e₁ ∈ Nb0 c, ∀ e₂ ∈ Nb0 c, e₁ ≠ e₂ -> Disjoint e₁ e₂) ->
             (∀ c, ∀ z ∈ Nb0 c, Disjoint z (e.S c)) ->
             (∀ c₁ c₂, c₁ ≠ c₂ -> Disjoint (Nb0 c₁) (Nb0 c₂)) ->
             (∀ c, c ∉ R -> Nb0 c = ∅) ->
             (∀ c ∈ Cp'', ∃ z ∈ Nb0 c, p ∈ z) ->
             (∀ c ∈ Cq, ∃ z ∈ Nb0 c, q ∈ z) ->
             Nb0 c1 = ∅ -> Nb0 c2 = ∅ ->
             (∀ c, ({p, z2} : (Finset (Fin 13))) ∉ Nb0 c) ->
             (∀ c, ({v, p} : (Finset (Fin 13))) ∉ Nb0 c) -> (∀ c, ({v, q} : (Finset (Fin 13))) ∉ Nb0 c) ->
             ∃ N_base : Fin 7 -> Finset (Finset (Fin 13)),
               (∀ c, N_base c ⊆ e.L.filter fun z => z.card = 2) /\
               (∀ c, ∀ e₁ ∈ N_base c, ∀ e₂ ∈ N_base c, e₁ ≠ e₂ -> Disjoint e₁ e₂) /\
               (∀ c, ∀ z ∈ N_base c, Disjoint z (e.S c)) /\
               (∀ c₁ c₂, c₁ ≠ c₂ -> Disjoint (N_base c₁) (N_base c₂)) /\
               (∀ c, c ∉ R -> N_base c = ∅) /\
               (∀ c ∈ R, ∀ w ∈ A c, ∃ z ∈ N_base c, w ∈ z) :=
           fun Nb0 a1 a2 a3 a4 a5 hcp0 hcq0 he1 he2 hnu_pz2 hnu_vp hnu_vq => by
             obtain ⟨Nb1, b1, b2, b3, b4, b5, hsub1, hm_c2, hdef1⟩ :=
               add_edge_to_color e R Nb0 a1 a2 a3 a4 a5 hc2R hz2_np.symm hLpz2 hdj_pz2
                 (fun z hz => by rw [he2] at hz; exact absurd hz (nme _)) hnu_pz2
             refine add_v_pz Nb1 q hpq.symm hqU2 b1 b2 b3 b4 b5
               (fun c hc => by
                 by_cases h2 : c = c2; exact ⟨{p, z2}, h2 ▸ hm_c2, mis _ _⟩
                 obtain ⟨z, hz, hpz⟩ := hcp0 c (memr ⟨h2, hc⟩); exact ⟨z, hsub1 c hz, hpz⟩)
               (fun c hc => by obtain ⟨z, hz, hqz⟩ := hcq0 c hc; exact Or.inr ⟨z, hsub1 c hz, hqz⟩)
               (fun z hz => by rw [hdef1 c1, if_neg hc12, he1] at hz; exact absurd hz (nme _))
               (fun z hz => by
                 rw [hdef1 c2, if_pos rfl, he2] at hz; rw [msmp hz]
                 refine dlp fun w hw1 hw2 => ?_
                 rcases mimp hw1 with rfl | hw1'
                 · rcases mimp hw2 with h | h; exact hvp h; exact hz2_nv.symm (msmp h)
                 · rw [msmp hw1'] at hw2; rcases mimp hw2 with h | h; exact hpq h.symm; exact hz2_nq.symm (msmp h))
               (fun c hm => by
                 rw [hdef1 c] at hm; split_ifs at hm with h2
                 · rcases mimp hm with hEq | h'
                   · have hv_in : v ∈ ({p, z2} : (Finset (Fin 13))) := hEq ▸ mis _ _
                     rcases mimp hv_in with h | h; exact hvp h; exact hz2_nv.symm (msmp h)
                   · exact hnu_vp c h'
                 · exact hnu_vp c hm)
               (fun c hm => by
                 rw [hdef1 c] at hm; split_ifs at hm with h2
                 · rcases mimp hm with hEq | h'
                   · have hv_in : v ∈ ({p, z2} : (Finset (Fin 13))) := hEq ▸ mis _ _
                     rcases mimp hv_in with h | h; exact hvp h; exact hz2_nv.symm (msmp h)
                   · exact hnu_vq c h'
                 · exact hnu_vq c hm)
         by_cases hLpq : ({p, q} : (Finset (Fin 13))) ∈ e.L
         · by_cases hcb : ∃ c_bad ∈ Cq, U q c_bad = {v, p}
           ·
             obtain ⟨c_bad, hcb_q, hUq_cb⟩ := hcb
             have hcb_ne1 : c_bad ≠ c1 := fun h => hc1_nq (h ▸ hcb_q)
             have hcb_ne2 : c_bad ≠ c2 := fun h => hc2q (h ▸ hcb_q)
             have hcb_R : c_bad ∈ R := hCqR hcb_q
             have hp_nScb : p ∉ e.S c_bad := (msdp (hUq_cb ▸ mim (mss p) : p ∈ U q c_bad)).2
             have hdj_pqcb : Disjoint ({p, q} : (Finset (Fin 13))) (e.S c_bad) := dlp fun w hw hwS => by
               rcases mimp hw with rfl | hw'; exact hp_nScb hwS; rw [msmp hw'] at hwS; exact hqS c_bad hcb_q hwS
             let Cp''' := Cp''.erase c_bad
             let Cq'' := Cq.erase c_bad
             let Up''' : Fin 7 -> (Finset (Fin 13)) := fun c => U p c \ {v, q, z2}
             let Uq'' : Fin 7 -> (Finset (Fin 13)) := fun c => U q c \ {v, p}
             have hUp'''_big : ∀ c ∈ Cp''', Cp'''.card <= (Up''' c).card := fun c hc => by
               have hb := hUp_big c (mme hc)
               have hsub : U p c \ {v, z2} ⊆ insert q (Up''' c) := fun w hw => by
                 by_cases hwq : w = q; exact hwq ▸ mis _ _
                 exact mim (msdr ⟨(msdp hw).1, fun hm => by
                   rcases mimp hm with h1 | h1; exact (msdp hw).2 (h1 ▸ mis _ _)
                   rcases mimp h1 with h2 | h2; exact hwq h2
                   exact (msdp hw).2 (msmp h2 ▸ mim (mss _))⟩)
               have := clc hsub; have := cil q (Up''' c)
               have := clc (esub c_bad Cp''); have hc_er : Cp''.card = Cp'.card - 1 := ceom hc2_p'
               have := clc (esub c1 Cp); dsimp only [Cp''', Cp'] at *; omega
             obtain ⟨fp, hfp_inj, hfp_mem⟩ := hall_single Cp''' Up'''
               (fun c hc => by have := hUp'''_big c hc; have := cp_r ⟨c, hc⟩; omega)
               (fun ca ha _ _ _ => (hUp'''_big ca ha).trans (clc subset_union_left))
             let Vq : Fin 7 -> (Finset (Fin 13)) := fun c => if hp' : c ∈ Cp''' then (Uq'' c).erase (fp ⟨c, hp'⟩) else Uq'' c
             have hVq_big : ∀ c ∈ Cq'', Cq''.card <= (Vq c).card := fun c hc => by
               have hu := hU_pair q c_bad c hcb_R (hCqR (mme hc)) (memp hc).1.symm
               have hsub : U q c_bad ∪ U q c ⊆ ({v, p} : (Finset (Fin 13))) ∪ Uq'' c := fun w hw => by
                 by_cases hm : w ∈ ({v, p} : (Finset (Fin 13))); exact mul_ _ hm
                 rcases mump hw with h | h; exact absurd (hUq_cb ▸ h) hm; exact mur_ _ (msdr ⟨h, hm⟩)
               have := clc hsub; have := cul ({v, p} : (Finset (Fin 13))) (Uq'' c); have := cpair hvp
               have hc_er : Cq''.card = Cq.card - 1 := ceom hcb_q
               dsimp only [Vq]; split_ifs with hp'
               · by_cases hm : fp ⟨c, hp'⟩ ∈ Uq'' c; rw [ceom hm]; omega; rw [eenm hm]; omega
               · omega
             obtain ⟨fq, hfq_inj, hfq_mem'⟩ := hall_single Cq'' Vq
               (fun c hc => by have := hVq_big c hc; have := cp_r ⟨c, hc⟩; omega)
               (fun ca ha _ _ _ => (hVq_big ca ha).trans (clc subset_union_left))
             have hfq_mem : ∀ c : ↑Cq'', fq c ∈ Uq'' c.1 := fun c => by
               have hm := hfq_mem' c; dsimp only [Vq] at hm; split_ifs at hm; exact mme hm; exact hm
             have hfp_U : ∀ c : ↑Cp''', fp c ∈ U p c.1 := fun c => (msdp (hfp_mem c)).1
             have hfp_nv : ∀ c : ↑Cp''', fp c ≠ v := fun c h => (msdp (hfp_mem c)).2 (h ▸ mis _ _)
             have hfp_nq : ∀ c : ↑Cp''', fp c ≠ q := fun c h => (msdp (hfp_mem c)).2 (h ▸ mim (mis _ _))
             have hfp_nz2 : ∀ c : ↑Cp''', fp c ≠ z2 := fun c h => (msdp (hfp_mem c)).2 (h ▸ mim (mim (mss _)))
             have hfq_U : ∀ c : ↑Cq'', fq c ∈ U q c.1 := fun c => (msdp (hfq_mem c)).1
             have hfq_nv : ∀ c : ↑Cq'', fq c ≠ v := fun c h => (msdp (hfq_mem c)).2 (h ▸ mis _ _)
             have hfq_np : ∀ c : ↑Cq'', fq c ≠ p := fun c h => (msdp (hfq_mem c)).2 (h ▸ mim (mss _))
             obtain ⟨Nb0, a1, a2, a3, a4, a5, hm_cb, hcov_p0, hcov_q0, _, _, hmem0⟩ :=
               mk_nb_two e R hpq Cp''' Cq'' (fun c hc => hCpR (mme (mme (mme hc)))) (fun c hc => hCqR (mme hc))
                 (fun c hc => hpS c (mme (mme (mme hc)))) (fun c hc => hqS c (mme hc))
                 (some c_bad) (fun c h => by have hEq : c = c_bad := Option.some.inj h.symm; subst hEq; exact ⟨hcb_R, hLpq, hdj_pqcb, nmer _ _, nmer _ _⟩)
                 fp hfp_inj hfp_U hfp_nq fq hfq_inj hfq_U hfq_np (fun c hp' hq' hEq => by
                   have hm := hfq_mem' ⟨c, hq'⟩; dsimp only [Vq] at hm; rw [dif_pos hp'] at hm; exact (memp hm).1 hEq.symm)
             refine finish_pz2 Nb0 a1 a2 a3 a4 a5
               (fun c hc => by by_cases hb : c = c_bad; exact ⟨{p, q}, hb ▸ hm_cb c_bad rfl, mis _ _⟩; exact hcov_p0 c (memr ⟨hb, hc⟩))
               (fun c hc => by by_cases hb : c = c_bad; exact ⟨{p, q}, hb ▸ hm_cb c_bad rfl, mim (mss _)⟩; exact hcov_q0 c (memr ⟨hb, hc⟩))
               (eq_empty_iff_forall_notMem.mpr fun z hz => by
                 rcases hmem0 c1 z hz with ⟨hcb', _⟩ | ⟨hp', _⟩ | ⟨hq', _⟩
                 · exact hcb_ne1 (Option.some.inj hcb'.symm).symm
                 · exact nmer c1 Cp (mme (mme hp'))
                 · exact hc1_nq (mme hq'))
               (eq_empty_iff_forall_notMem.mpr fun z hz => by
                 rcases hmem0 c2 z hz with ⟨hcb', _⟩ | ⟨hp', _⟩ | ⟨hq', _⟩
                 · exact hcb_ne2 (Option.some.inj hcb'.symm).symm
                 · exact nmer c2 Cp' (mme hp')
                 · exact hc2q (mme hq'))
               (fun c hm => by
                 rcases hmem0 c {p, z2} hm with ⟨_, hEq⟩ | ⟨hp', hEq⟩ | ⟨hq', hEq⟩
                 · have hz_in : z2 ∈ ({p, q} : (Finset (Fin 13))) := hEq.symm ▸ mim (mss _)
                   rcases mimp hz_in with h | h; exact hz2_np h; exact hz2_nq (msmp h)
                 · have hz_in : z2 ∈ ({p, fp ⟨c, hp'⟩} : (Finset (Fin 13))) := hEq.symm ▸ mim (mss _)
                   rcases mimp hz_in with h | h; exact hz2_np h; exact hfp_nz2 ⟨c, hp'⟩ (msmp h).symm
                 · have hp_in : p ∈ ({q, fq ⟨c, hq'⟩} : (Finset (Fin 13))) := hEq.symm ▸ mis _ _
                   rcases mimp hp_in with h | h; exact hpq h; exact hfq_np ⟨c, hq'⟩ (msmp h).symm)
               (fun c hm => by
                 rcases hmem0 c {v, p} hm with ⟨_, hEq⟩ | ⟨hp', hEq⟩ | ⟨hq', hEq⟩
                 · have hv_in : v ∈ ({p, q} : (Finset (Fin 13))) := hEq.symm ▸ mis _ _
                   rcases mimp hv_in with h | h; exact hvp h; exact hvq (msmp h)
                 · have hv_in : v ∈ ({p, fp ⟨c, hp'⟩} : (Finset (Fin 13))) := hEq.symm ▸ mis _ _
                   rcases mimp hv_in with h | h; exact hvp h; exact hfp_nv ⟨c, hp'⟩ (msmp h).symm
                 · have hv_in : v ∈ ({q, fq ⟨c, hq'⟩} : (Finset (Fin 13))) := hEq.symm ▸ mis _ _
                   rcases mimp hv_in with h | h; exact hvq h; exact hfq_nv ⟨c, hq'⟩ (msmp h).symm)
               (fun c hm => by
                 rcases hmem0 c {v, q} hm with ⟨_, hEq⟩ | ⟨hp', hEq⟩ | ⟨hq', hEq⟩
                 · have hv_in : v ∈ ({p, q} : (Finset (Fin 13))) := hEq.symm ▸ mis _ _
                   rcases mimp hv_in with h | h; exact hvp h; exact hvq (msmp h)
                 · have hv_in : v ∈ ({p, fp ⟨c, hp'⟩} : (Finset (Fin 13))) := hEq.symm ▸ mis _ _
                   rcases mimp hv_in with h | h; exact hvp h; exact hfp_nv ⟨c, hp'⟩ (msmp h).symm
                 · have hv_in : v ∈ ({q, fq ⟨c, hq'⟩} : (Finset (Fin 13))) := hEq.symm ▸ mis _ _
                   rcases mimp hv_in with h | h; exact hvq h; exact hfq_nv ⟨c, hq'⟩ (msmp h).symm)
           ·
             push_neg at hcb
             have hsh_p''q : Cp'' ∩ Cq = Cp ∩ Cq := by
               ext c; simp only [Cp'', Cp', mem_inter, mem_erase]
               exact ⟨fun ⟨⟨_, _, h1⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨fun h => hc2q (h ▸ h2), fun h => hc1_nq (h ▸ h2), h1⟩, h2⟩⟩
             obtain ⟨c_xy, hcxy_sh⟩ := cp_p (by rw [hsh_p''q]; omega : 0 < (Cp'' ∩ Cq).card)
             have hcxy_p'' := (minp hcxy_sh).1
             have hcxy_q := (minp hcxy_sh).2
             have hcxy_ne1 : c_xy ≠ c1 := fun h => hc1_nq (h ▸ hcxy_q)
             have hcxy_ne2 : c_xy ≠ c2 := fun h => hc2q (h ▸ hcxy_q)
             have hdj_pqxy : Disjoint ({p, q} : (Finset (Fin 13))) (e.S c_xy) := dlp fun w hw hwS => by
               rcases mimp hw with rfl | hw'; exact hpS c_xy (mme (mme hcxy_p'')) hwS
               rw [msmp hw'] at hwS; exact hqS c_xy hcxy_q hwS
             let Cp''' := Cp''.erase c_xy
             let Cq'' := Cq.erase c_xy
             let Up''' : Fin 7 -> (Finset (Fin 13)) := fun c => U p c \ {v, q, z2}
             let Uq'' : Fin 7 -> (Finset (Fin 13)) := fun c => U q c \ {v, p}
             have hUp'''_ge2 : ∀ c ∈ Cp''', 2 <= (Up''' c).card := fun c hc => by
               have hb := hUp_big c (mme hc)
               have hsub : U p c \ {v, z2} ⊆ insert q (Up''' c) := fun w hw => by
                 by_cases hwq : w = q; exact hwq ▸ mis _ _
                 exact mim (msdr ⟨(msdp hw).1, fun hm => by
                   rcases mimp hm with h1 | h1; exact (msdp hw).2 (h1 ▸ mis _ _)
                   rcases mimp h1 with h2 | h2; exact hwq h2
                   exact (msdp hw).2 (msmp h2 ▸ mim (mss _))⟩)
               have := clc hsub; have := cil q (Up''' c); omega
             obtain ⟨fp, fq, hfp_inj, hfp_mem, hfq_inj, hfq_mem, hdj_pq⟩ :=
               hall_two_general Cp''' Cq'' Up''' Uq''
                 (fun c hc => by have := hUp'''_ge2 c hc; omega)
                 (fun ca ha cb hb hne => by
                   have hu := hU_pair p ca cb (hCpR (mme (mme (mme ha)))) (hCpR (mme (mme (mme hb)))) hne
                   have hsub : U p ca ∪ U p cb ⊆ (Up''' ca ∪ Up''' cb) ∪ ({v, q, z2} : (Finset (Fin 13))) := fun w hw => by
                     by_cases hm : w ∈ ({v, q, z2} : (Finset (Fin 13))); exact mur_ _ hm
                     rcases mump hw with h | h
                     · exact mul_ _ (mul_ _ (msdr ⟨h, hm⟩))
                     · exact mul_ _ (mur_ _ (msdr ⟨h, hm⟩))
                   have := clc hsub; have := cul (Up''' ca ∪ Up''' cb) ({v, q, z2} : (Finset (Fin 13)))
                   have hc3 : ({v, q, z2} : (Finset (Fin 13))).card <= 3 := (cil v {q, z2}).trans (by have := cil q {z2}; rw [csing] at this; omega)
                   have hc1 : Cp'''.card = Cp''.card - 1 := ceom hcxy_p''; have hc2 : Cp''.card = Cp'.card - 1 := ceom hc2_p'
                   have := clc (esub c1 Cp); omega)
                 (fun c hc => by
                   have h2 := hU_card2 hq2 c (mme hc)
                   by_contra h0; push_neg at h0; dsimp only [Uq''] at h0
                   have hsub : U q c ⊆ {v, p} := fun w hw => by
                     by_contra hn; have := cp_r ⟨w, msdr ⟨hw, hn⟩⟩; omega
                   exact hcb c (mme hc) (eoscl hsub (by rw [cpair hvp]; omega)))
                 (fun ca ha cb hb hne => by
                   have hu := hU_pair q ca cb (hCqR (mme ha)) (hCqR (mme hb)) hne
                   have hsub : U q ca ∪ U q cb ⊆ (Uq'' ca ∪ Uq'' cb) ∪ ({v, p} : (Finset (Fin 13))) := fun w hw => by
                     by_cases hm : w ∈ ({v, p} : (Finset (Fin 13))); exact mur_ _ hm
                     rcases mump hw with h | h
                     · exact mul_ _ (mul_ _ (msdr ⟨h, hm⟩))
                     · exact mul_ _ (mur_ _ (msdr ⟨h, hm⟩))
                   have := clc hsub; have := cul (Uq'' ca ∪ Uq'' cb) ({v, p} : (Finset (Fin 13))); have := cpair hvp
                   have hc_er : Cq''.card = Cq.card - 1 := ceom hcxy_q; omega)
                 (fun c hc ⟨_, h1⟩ => by have := hUp'''_ge2 c (minp hc).1; omega)
             have hfp_U : ∀ c : ↑Cp''', fp c ∈ U p c.1 := fun c => (msdp (hfp_mem c)).1
             have hfp_nv : ∀ c : ↑Cp''', fp c ≠ v := fun c h => (msdp (hfp_mem c)).2 (h ▸ mis _ _)
             have hfp_nq : ∀ c : ↑Cp''', fp c ≠ q := fun c h => (msdp (hfp_mem c)).2 (h ▸ mim (mis _ _))
             have hfp_nz2 : ∀ c : ↑Cp''', fp c ≠ z2 := fun c h => (msdp (hfp_mem c)).2 (h ▸ mim (mim (mss _)))
             have hfq_U : ∀ c : ↑Cq'', fq c ∈ U q c.1 := fun c => (msdp (hfq_mem c)).1
             have hfq_nv : ∀ c : ↑Cq'', fq c ≠ v := fun c h => (msdp (hfq_mem c)).2 (h ▸ mis _ _)
             have hfq_np : ∀ c : ↑Cq'', fq c ≠ p := fun c h => (msdp (hfq_mem c)).2 (h ▸ mim (mss _))
             obtain ⟨Nb0, a1, a2, a3, a4, a5, hm_xy, hcov_p0, hcov_q0, _, _, hmem0⟩ :=
               mk_nb_two e R hpq Cp''' Cq'' (fun c hc => hCpR (mme (mme (mme hc)))) (fun c hc => hCqR (mme hc))
                 (fun c hc => hpS c (mme (mme (mme hc)))) (fun c hc => hqS c (mme hc))
                 (some c_xy) (fun c h => by have hEq : c = c_xy := Option.some.inj h.symm; subst hEq; exact ⟨hCqR hcxy_q, hLpq, hdj_pqxy, nmer _ _, nmer _ _⟩)
                 fp hfp_inj hfp_U hfp_nq fq hfq_inj hfq_U hfq_np hdj_pq
             refine finish_pz2 Nb0 a1 a2 a3 a4 a5
               (fun c hc => by by_cases hb : c = c_xy; exact ⟨{p, q}, hb ▸ hm_xy c_xy rfl, mis _ _⟩; exact hcov_p0 c (memr ⟨hb, hc⟩))
               (fun c hc => by by_cases hb : c = c_xy; exact ⟨{p, q}, hb ▸ hm_xy c_xy rfl, mim (mss _)⟩; exact hcov_q0 c (memr ⟨hb, hc⟩))
               (eq_empty_iff_forall_notMem.mpr fun z hz => by
                 rcases hmem0 c1 z hz with ⟨hcb', _⟩ | ⟨hp', _⟩ | ⟨hq', _⟩
                 · exact hcxy_ne1 (Option.some.inj hcb'.symm).symm
                 · exact nmer c1 Cp (mme (mme hp'))
                 · exact hc1_nq (mme hq'))
               (eq_empty_iff_forall_notMem.mpr fun z hz => by
                 rcases hmem0 c2 z hz with ⟨hcb', _⟩ | ⟨hp', _⟩ | ⟨hq', _⟩
                 · exact hcxy_ne2 (Option.some.inj hcb'.symm).symm
                 · exact nmer c2 Cp' (mme hp')
                 · exact hc2q (mme hq'))
               (fun c hm => by
                 rcases hmem0 c {p, z2} hm with ⟨_, hEq⟩ | ⟨hp', hEq⟩ | ⟨hq', hEq⟩
                 · have hz_in : z2 ∈ ({p, q} : (Finset (Fin 13))) := hEq.symm ▸ mim (mss _)
                   rcases mimp hz_in with h | h; exact hz2_np h; exact hz2_nq (msmp h)
                 · have hz_in : z2 ∈ ({p, fp ⟨c, hp'⟩} : (Finset (Fin 13))) := hEq.symm ▸ mim (mss _)
                   rcases mimp hz_in with h | h; exact hz2_np h; exact hfp_nz2 ⟨c, hp'⟩ (msmp h).symm
                 · have hp_in : p ∈ ({q, fq ⟨c, hq'⟩} : (Finset (Fin 13))) := hEq.symm ▸ mis _ _
                   rcases mimp hp_in with h | h; exact hpq h; exact hfq_np ⟨c, hq'⟩ (msmp h).symm)
               (fun c hm => by
                 rcases hmem0 c {v, p} hm with ⟨_, hEq⟩ | ⟨hp', hEq⟩ | ⟨hq', hEq⟩
                 · have hv_in : v ∈ ({p, q} : (Finset (Fin 13))) := hEq.symm ▸ mis _ _
                   rcases mimp hv_in with h | h; exact hvp h; exact hvq (msmp h)
                 · have hv_in : v ∈ ({p, fp ⟨c, hp'⟩} : (Finset (Fin 13))) := hEq.symm ▸ mis _ _
                   rcases mimp hv_in with h | h; exact hvp h; exact hfp_nv ⟨c, hp'⟩ (msmp h).symm
                 · have hv_in : v ∈ ({q, fq ⟨c, hq'⟩} : (Finset (Fin 13))) := hEq.symm ▸ mis _ _
                   rcases mimp hv_in with h | h; exact hvq h; exact hfq_nv ⟨c, hq'⟩ (msmp h).symm)
               (fun c hm => by
                 rcases hmem0 c {v, q} hm with ⟨_, hEq⟩ | ⟨hp', hEq⟩ | ⟨hq', hEq⟩
                 · have hv_in : v ∈ ({p, q} : (Finset (Fin 13))) := hEq.symm ▸ mis _ _
                   rcases mimp hv_in with h | h; exact hvp h; exact hvq (msmp h)
                 · have hv_in : v ∈ ({p, fp ⟨c, hp'⟩} : (Finset (Fin 13))) := hEq.symm ▸ mis _ _
                   rcases mimp hv_in with h | h; exact hvp h; exact hfp_nv ⟨c, hp'⟩ (msmp h).symm
                 · have hv_in : v ∈ ({q, fq ⟨c, hq'⟩} : (Finset (Fin 13))) := hEq.symm ▸ mis _ _
                   rcases mimp hv_in with h | h; exact hvq h; exact hfq_nv ⟨c, hq'⟩ (msmp h).symm)
         ·
           have hp_nUq : ∀ c, p ∉ U q c := hnotU_of_notL (by rw [pair_comm]; exact hLpq)
           have hq_nUp : ∀ c, q ∉ U p c := hnotU_of_notL hLpq
           let Up'' : Fin 7 -> (Finset (Fin 13)) := fun c => U p c \ {v, z2}
           let Uq'' : Fin 7 -> (Finset (Fin 13)) := fun c => U q c \ {v}
           obtain ⟨fp, fq, hfp_inj, hfp_mem, hfq_inj, hfq_mem, hdj_pq⟩ :=
             hall_two_general Cp'' Cq Up'' Uq''
               (fun c hc => by have := hUp_big c hc; dsimp only [Up'']; omega)
               (fun ca ha cb hb hne => by
                 have hu := hU_pair p ca cb (hCpR (mme (mme ha))) (hCpR (mme (mme hb))) hne
                 have hsub : U p ca ∪ U p cb ⊆ (Up'' ca ∪ Up'' cb) ∪ ({v, z2} : (Finset (Fin 13))) := fun w hw => by
                   by_cases hm : w ∈ ({v, z2} : (Finset (Fin 13))); exact mur_ _ hm
                   rcases mump hw with h | h
                   · exact mul_ _ (mul_ _ (msdr ⟨h, hm⟩))
                   · exact mul_ _ (mur_ _ (msdr ⟨h, hm⟩))
                 have := clc hsub; have := cul (Up'' ca ∪ Up'' cb) ({v, z2} : (Finset (Fin 13))); have := cpair hz2_nv.symm
                 have hc_er : Cp''.card = Cp'.card - 1 := ceom hc2_p'; omega)
               (fun c hc => by
                 have h2 := hU_card2 hq2 c hc
                 have := csdi (U q c) {v}
                 have := clc (inter_subset_right : U q c ∩ {v} ⊆ {v}); rw [csing] at this; dsimp only [Uq'']; omega)
               (fun ca ha cb hb hne => by
                 have hu := hU_pair q ca cb (hCqR ha) (hCqR hb) hne
                 have hsub : U q ca ∪ U q cb ⊆ (Uq'' ca ∪ Uq'' cb) ∪ ({v} : (Finset (Fin 13))) := fun w hw => by
                   by_cases hwv : w = v; exact mur_ _ (hwv ▸ mss _)
                   rcases mump hw with h | h
                   · exact mul_ _ (mul_ _ (msdr ⟨h, fun hm => hwv (msmp hm)⟩))
                   · exact mul_ _ (mur_ _ (msdr ⟨h, fun hm => hwv (msmp hm)⟩))
                 have := clc hsub; have := cul (Uq'' ca ∪ Uq'' cb) ({v} : (Finset (Fin 13))); rw [csing] at this; omega)
               (fun c hc ⟨_, h1⟩ => by have := hUp_big c (minp hc).1; dsimp only [Up''] at h1; omega)
           have hfp_U : ∀ c : ↑Cp'', fp c ∈ U p c.1 := fun c => (msdp (hfp_mem c)).1
           have hfp_nv : ∀ c : ↑Cp'', fp c ≠ v := fun c h => (msdp (hfp_mem c)).2 (h ▸ mis _ _)
           have hfp_nz2 : ∀ c : ↑Cp'', fp c ≠ z2 := fun c h => (msdp (hfp_mem c)).2 (h ▸ mim (mss _))
           have hfp_nq : ∀ c : ↑Cp'', fp c ≠ q := fun c h => hq_nUp c.1 (h ▸ hfp_U c)
           have hfq_U : ∀ c : ↑Cq, fq c ∈ U q c.1 := fun c => (msdp (hfq_mem c)).1
           have hfq_nv : ∀ c : ↑Cq, fq c ≠ v := fun c h => (msdp (hfq_mem c)).2 (h ▸ mss _)
           have hfq_np : ∀ c : ↑Cq, fq c ≠ p := fun c h => hp_nUq c.1 (h ▸ hfq_U c)
           obtain ⟨Nb0, a1, a2, a3, a4, a5, _, hcov_p0, hcov_q0, _, _, hmem0⟩ :=
             mk_nb_two e R hpq Cp'' Cq (fun c hc => hCpR (mme (mme hc))) hCqR
               (fun c hc => hpS c (mme (mme hc))) hqS
               none (fun _ h => absurd h (by simp)) fp hfp_inj hfp_U hfp_nq fq hfq_inj hfq_U hfq_np hdj_pq
           refine finish_pz2 Nb0 a1 a2 a3 a4 a5 hcov_p0 hcov_q0
             (eq_empty_iff_forall_notMem.mpr fun z hz => by
               rcases hmem0 c1 z hz with ⟨h', _⟩ | ⟨hp', _⟩ | ⟨hq', _⟩
               · exact absurd h' (by simp)
               · exact nmer c1 Cp (mme hp')
               · exact hc1_nq hq')
             (eq_empty_iff_forall_notMem.mpr fun z hz => by
               rcases hmem0 c2 z hz with ⟨h', _⟩ | ⟨hp', _⟩ | ⟨hq', _⟩
               · exact absurd h' (by simp)
               · exact nmer c2 Cp' hp'
               · exact hc2q hq')
             (fun c hm => by
               rcases hmem0 c {p, z2} hm with ⟨h', _⟩ | ⟨hp', hEq⟩ | ⟨hq', hEq⟩
               · exact absurd h' (by simp)
               · have hz_in : z2 ∈ ({p, fp ⟨c, hp'⟩} : (Finset (Fin 13))) := hEq.symm ▸ mim (mss _)
                 rcases mimp hz_in with h | h; exact hz2_np h; exact hfp_nz2 ⟨c, hp'⟩ (msmp h).symm
               · have hp_in : p ∈ ({q, fq ⟨c, hq'⟩} : (Finset (Fin 13))) := hEq.symm ▸ mis _ _
                 rcases mimp hp_in with h | h; exact hpq h; exact hfq_np ⟨c, hq'⟩ (msmp h).symm)
             (fun c hm => by
               rcases hmem0 c {v, p} hm with ⟨h', _⟩ | ⟨hp', hEq⟩ | ⟨hq', hEq⟩
               · exact absurd h' (by simp)
               · have hv_in : v ∈ ({p, fp ⟨c, hp'⟩} : (Finset (Fin 13))) := hEq.symm ▸ mis _ _
                 rcases mimp hv_in with h | h; exact hvp h; exact hfp_nv ⟨c, hp'⟩ (msmp h).symm
               · have hv_in : v ∈ ({q, fq ⟨c, hq'⟩} : (Finset (Fin 13))) := hEq.symm ▸ mis _ _
                 rcases mimp hv_in with h | h; exact hvq h; exact hfq_nv ⟨c, hq'⟩ (msmp h).symm)
             (fun c hm => by
               rcases hmem0 c {v, q} hm with ⟨h', _⟩ | ⟨hp', hEq⟩ | ⟨hq', hEq⟩
               · exact absurd h' (by simp)
               · have hv_in : v ∈ ({p, fp ⟨c, hp'⟩} : (Finset (Fin 13))) := hEq.symm ▸ mis _ _
                 rcases mimp hv_in with h | h; exact hvp h; exact hfp_nv ⟨c, hp'⟩ (msmp h).symm
               · have hv_in : v ∈ ({q, fq ⟨c, hq'⟩} : (Finset (Fin 13))) := hEq.symm ▸ mis _ _
                 rcases mimp hv_in with h | h; exact hvq h; exact hfq_nv ⟨c, hq'⟩ (msmp h).symm)
   ·
     obtain ⟨z2, hz2_W2⟩ := cp_p (by omega : 0 < W2.card)
     have hz2_nq : z2 ≠ q := (memp hz2_W2).1
     have hz2_np : z2 ≠ p := (memp (mme hz2_W2)).1
     have hz2_U2 : z2 ∈ U v c2 := mme (mme hz2_W2)
     by_cases hcb : ∃ c_bad ∈ Cp', ({p, q} : (Finset (Fin 13))) ∈ e.L /\ U p c_bad = {v, q}
     · obtain ⟨c_bad, hcb_p', hLpq, hUp_cb⟩ := hcb
       have hcb_p : c_bad ∈ Cp := mme hcb_p'
       have hcb_ne1 : c_bad ≠ c1 := (memp hcb_p').1
       have hcb_ne2 : c_bad ≠ c2 := fun h => hc2p (h ▸ hcb_p)
       have hcb_R : c_bad ∈ R := hCpR hcb_p
       have hq_nScb : q ∉ e.S c_bad := (msdp (hUp_cb ▸ mim (mss q) : q ∈ U p c_bad)).2
       have hdj_pqcb : Disjoint ({p, q} : (Finset (Fin 13))) (e.S c_bad) := dlp fun w hw hwS => by
         rcases mimp hw with rfl | hw'; exact hpS c_bad hcb_p hwS; rw [msmp hw'] at hwS; exact hq_nScb hwS
       let Cp'' := Cp'.erase c_bad
       let Cq'' := Cq.erase c_bad
       let Up'' : Fin 7 -> (Finset (Fin 13)) := fun c => U p c \ {v, q}
       let Uq'' : Fin 7 -> (Finset (Fin 13)) := fun c => U q c \ {p}
       have hUp''_ge2 : ∀ c ∈ Cp'', 2 <= (Up'' c).card := fun c hc => by
         have hu := hU_pair p c_bad c hcb_R (hCpR (mme (mme hc))) (memp hc).1.symm
         have hsub : U p c_bad ∪ U p c ⊆ ({v, q} : (Finset (Fin 13))) ∪ Up'' c := fun w hw => by
           by_cases hm : w ∈ ({v, q} : (Finset (Fin 13))); exact mul_ _ hm
           rcases mump hw with h | h; exact absurd (hUp_cb ▸ h) hm; exact mur_ _ (msdr ⟨h, hm⟩)
         have := clc hsub; have := cul ({v, q} : (Finset (Fin 13))) (Up'' c); have := cpair hvq; omega
       obtain ⟨fp, fq, hfp_inj, hfp_mem, hfq_inj, hfq_mem, hdj_pq⟩ :=
         hall_two_general Cp'' Cq'' Up'' Uq''
           (fun c hc => by have := hUp''_ge2 c hc; omega)
           (fun ca ha cb hb hne => by
             have hu := hU_pair p ca cb (hCpR (mme (mme ha))) (hCpR (mme (mme hb))) hne
             have hsub : U p ca ∪ U p cb ⊆ (Up'' ca ∪ Up'' cb) ∪ ({v, q} : (Finset (Fin 13))) := fun w hw => by
               by_cases hm : w ∈ ({v, q} : (Finset (Fin 13))); exact mur_ _ hm
               rcases mump hw with h | h
               · exact mul_ _ (mul_ _ (msdr ⟨h, hm⟩))
               · exact mul_ _ (mur_ _ (msdr ⟨h, hm⟩))
             have := clc hsub; have := cul (Up'' ca ∪ Up'' cb) ({v, q} : (Finset (Fin 13))); have := cpair hvq
             have hc_er : Cp''.card = Cp'.card - 1 := ceom hcb_p'; omega)
           (fun c hc => by
             have h2 := hU_card2 hq2 c (mme hc)
             have := csdi (U q c) {p}
             have := clc (inter_subset_right : U q c ∩ {p} ⊆ {p}); rw [csing] at this; dsimp only [Uq'']; omega)
           (fun ca ha cb hb hne => by
             have hu := hU_pair q ca cb (hCqR (mme ha)) (hCqR (mme hb)) hne
             have hsub : U q ca ∪ U q cb ⊆ (Uq'' ca ∪ Uq'' cb) ∪ ({p} : (Finset (Fin 13))) := fun w hw => by
               by_cases hwp : w = p; exact mur_ _ (hwp ▸ mss _)
               rcases mump hw with h | h
               · exact mul_ _ (mul_ _ (msdr ⟨h, fun hm => hwp (msmp hm)⟩))
               · exact mul_ _ (mur_ _ (msdr ⟨h, fun hm => hwp (msmp hm)⟩))
             have := clc hsub; have := cul (Uq'' ca ∪ Uq'' cb) ({p} : (Finset (Fin 13))); rw [csing] at this
             have := clc (esub c_bad Cq); dsimp only [Cq'']; omega)
           (fun c hc ⟨_, h1⟩ => by have := hUp''_ge2 c (minp hc).1; omega)
       have hfp_U : ∀ c : ↑Cp'', fp c ∈ U p c.1 := fun c => (msdp (hfp_mem c)).1
       have hfp_nv : ∀ c : ↑Cp'', fp c ≠ v := fun c h => (msdp (hfp_mem c)).2 (h ▸ mis _ _)
       have hfp_nq : ∀ c : ↑Cp'', fp c ≠ q := fun c h => (msdp (hfp_mem c)).2 (h ▸ mim (mss _))
       have hfq_U : ∀ c : ↑Cq'', fq c ∈ U q c.1 := fun c => (msdp (hfq_mem c)).1
       have hfq_np : ∀ c : ↑Cq'', fq c ≠ p := fun c h => (msdp (hfq_mem c)).2 (h ▸ mss _)
       obtain ⟨Nb0, a1, a2, a3, a4, a5, hm_cb, hcov_p0, hcov_q0, _, _, hmem0⟩ :=
         mk_nb_two e R hpq Cp'' Cq'' (fun c hc => hCpR (mme (mme hc))) (fun c hc => hCqR (mme hc))
           (fun c hc => hpS c (mme (mme hc))) (fun c hc => hqS c (mme hc))
           (some c_bad) (fun c h => by have hEq : c = c_bad := Option.some.inj h.symm; subst hEq; exact ⟨hcb_R, hLpq, hdj_pqcb, nmer _ _, nmer _ _⟩)
           fp hfp_inj hfp_U hfp_nq fq hfq_inj hfq_U hfq_np hdj_pq
       refine add_v_pz Nb0 z2 hz2_np hz2_U2 a1 a2 a3 a4 a5
         (fun c hc => by by_cases hb : c = c_bad; exact ⟨{p, q}, hb ▸ hm_cb c_bad rfl, mis _ _⟩; exact hcov_p0 c (memr ⟨hb, hc⟩))
         (fun c hc => by by_cases hb : c = c_bad; exact Or.inr ⟨{p, q}, hb ▸ hm_cb c_bad rfl, mim (mss _)⟩; exact Or.inr (hcov_q0 c (memr ⟨hb, hc⟩)))
         (fun z hz => by
           rcases hmem0 c1 z hz with ⟨hcb', _⟩ | ⟨hp', _⟩ | ⟨hq', rfl⟩
           · exact absurd (Option.some.inj hcb'.symm) hcb_ne1.symm
           · exact absurd (mme hp') (nmer _ _)
           · have hc1q : c1 ∈ Cq := mme hq'
             have hfq_nv1 : fq ⟨c1, hq'⟩ ≠ v := fun h => hnotU_of_notL (by rw [pair_comm]; exact hc1q_nLvq hc1q) c1 (h ▸ hfq_U ⟨c1, hq'⟩)
             refine dlp fun w hw1 hw2 => ?_
             rcases mimp hw1 with rfl | hw1'
             · rcases mimp hw2 with h | h; exact hvq h; exact hfq_nv1 (msmp h).symm
             · rw [msmp hw1'] at hw2; rcases mimp hw2 with h | h; exact hpq h; exact hfq_np ⟨c1, hq'⟩ (msmp h).symm)
         (fun z hz => by
           rcases hmem0 c2 z hz with ⟨hcb', _⟩ | ⟨hp', _⟩ | ⟨hq', _⟩
           · exact absurd (Option.some.inj hcb'.symm) hcb_ne2.symm
           · exact absurd (mme (mme hp')) hc2p
           · exact absurd (mme hq') hc2q)
         (fun c hm => by
           rcases hmem0 c {v, p} hm with ⟨_, hEq⟩ | ⟨hp', hEq⟩ | ⟨hq', hEq⟩
           · have hv_in : v ∈ ({p, q} : (Finset (Fin 13))) := hEq.symm ▸ mis _ _
             rcases mimp hv_in with h | h; exact hvp h; exact hvq (msmp h)
           · have hv_in : v ∈ ({p, fp ⟨c, hp'⟩} : (Finset (Fin 13))) := hEq.symm ▸ mis _ _
             rcases mimp hv_in with h | h; exact hvp h; exact hfp_nv ⟨c, hp'⟩ (msmp h).symm
           · have hq_in : q ∈ ({v, p} : (Finset (Fin 13))) := hEq ▸ mis _ _
             rcases mimp hq_in with h | h; exact hvq h.symm; exact hpq (msmp h).symm)
         (fun c hm => by
           rcases hmem0 c {v, z2} hm with ⟨_, hEq⟩ | ⟨hp', hEq⟩ | ⟨hq', hEq⟩
           · have hv_in : v ∈ ({p, q} : (Finset (Fin 13))) := hEq.symm ▸ mis _ _
             rcases mimp hv_in with h | h; exact hvp h; exact hvq (msmp h)
           · have hp_in : p ∈ ({v, z2} : (Finset (Fin 13))) := hEq ▸ mis _ _
             rcases mimp hp_in with h | h; exact hvp h.symm; exact hz2_np (msmp h).symm
           · have hq_in : q ∈ ({v, z2} : (Finset (Fin 13))) := hEq ▸ mis _ _
             rcases mimp hq_in with h | h; exact hvq h.symm; exact hz2_nq (msmp h).symm)
     · push_neg at hcb
       obtain ⟨Nb0, a1, a2, a3, a4, a5, hcov_p0, hcov_q0, hpq_mem, hnvp, _, _, _, hdom⟩ :=
         match_xy_T_pair e R hRm2 hvp hvq hpq hdp8 hdq8 Cp' Cq (fun c hc => hCpR (mme hc)) hCqR
           (fun c hc => hp2 c (mme hc)) hq2 hCp'_sl hCq_sl
           (by rw [hsh_p'q]; exact cp_p (by omega)) true false (fun _ => ∅) (fun _ => ∅)
           (fun _ _ => by simp) (fun _ _ => by simp) (fun _ _ => nme _) (fun _ _ => nme _)
           (fun _ _ => rfl) (fun _ _ => rfl)
           (fun c hc => by
             have h2 := hU_card2 hp2 c (mme hc)
             by_cases hLpq : ({p, q} : (Finset (Fin 13))) ∈ e.L
             · by_contra h0; push_neg at h0
               have hsub : U p c ⊆ {v, q} := fun w hw => by
                 by_contra hn
                 have hm' : w ∈ (((e.L.filter fun z => z.card = 2 /\ p ∈ z).biUnion fun z => z.erase p) \ e.S c) \
                   ((if true = true then {v} else ∅) ∪ (if ({p, q} : (Finset (Fin 13))) ∈ e.L then {q} else ∅) ∪ ∅) := by
                   rw [if_pos rfl, if_pos hLpq, union_empty]
                   exact msdr ⟨hw, fun h => by
                     rcases mump h with h1 | h1
                     · exact hn (msmp h1 ▸ mis _ _)
                     · exact hn (msmp h1 ▸ mim (mss _))⟩
                 have := cp_r ⟨w, hm'⟩; omega
               exact hcb c hc hLpq (eoscl hsub (by rw [cpair hvq]; omega))
             · rw [if_pos rfl, if_neg hLpq, union_empty, union_empty]
               have := csdi (U p c) {v}
               have := clc (inter_subset_right : U p c ∩ {v} ⊆ {v}); rw [csing] at this; change 1 <= (U p c \ {v}).card; omega)
           (fun c hc => by
             have h2 := hU_card2 hq2 c hc
             change 1 <= (U q c \ ((if false = true then {v} else ∅) ∪ (if ({p, q} : (Finset (Fin 13))) ∈ e.L then {p} else ∅) ∪ ∅)).card
             rw [if_neg (by simp), empty_union, union_empty]
             have hle : (if ({p, q} : (Finset (Fin 13))) ∈ e.L then ({p} : (Finset (Fin 13))) else ∅).card <= 1 := by split_ifs <;> simp
             have := csdi (U q c) (if ({p, q} : (Finset (Fin 13))) ∈ e.L then {p} else ∅)
             have := clc (inter_subset_right : U q c ∩ (if ({p, q} : (Finset (Fin 13))) ∈ e.L then {p} else ∅) ⊆ _); omega)
           (Or.inl ⟨by simp, by simp⟩) (Or.inr (Or.inl rfl))
       refine add_v_pz Nb0 z2 hz2_np hz2_U2 a1 a2 a3 a4 a5 hcov_p0 (fun c hc => Or.inr (hcov_q0 c hc))
         (fun z hz => by
           have hzL := mfp (a1 c1 hz)
           have hq_in : q ∈ z := by
             rcases hpq_mem c1 z hz with hp_in | hq_in; exact absurd ((hdom c1 z hz).1 hp_in) (nmer _ _); exact hq_in
           have hc1q : c1 ∈ Cq := (hdom c1 z hz).2 hq_in
           have hp_nz : p ∉ z := fun hpz => nmer c1 Cp ((hdom c1 z hz).1 hpz)
           have hv_nz : v ∉ z := fun hvz => hc1q_nLvq hc1q (eoscl (isub hvz (ssir hq_in)) (by rw [cpair hvq, hzL.2]) ▸ hzL.1)
           refine dlp fun w hw1 hw2 => ?_; rcases mimp hw1 with rfl | hw1'; exact hv_nz hw2; exact hp_nz (msmp hw1' ▸ hw2))
         (fun z hz => by
           rcases hpq_mem c2 z hz with h | h; exact absurd (mme ((hdom c2 z hz).1 h)) hc2p; exact absurd ((hdom c2 z hz).2 h) hc2q)
         (hnvp rfl)
         (fun c hm => by
           rcases hpq_mem c {v, z2} hm with h | h
           · rcases mimp h with h1 | h1; exact hvp h1.symm; exact hz2_np (msmp h1).symm
           · rcases mimp h with h1 | h1; exact hvq h1.symm; exact hz2_nq (msmp h1).symm)
set_option maxHeartbeats 1200000 in
lemma branchB_match_three_deg2_av1 (e : P3Env)
   (hLg1 : (univ.filter fun c : Fin 7 => e.w c <= 4).card = 1)
   (T : (Finset (Fin 13))) (hTP : T ⊆ e.P) (hsT : e.s ∈ T)
   (hT_spec :
     (T = {e.s} /\ (∀ v ∈ e.P, v ≠ e.s -> 8 <= e.d2 v) /\ (e.P.card = 3 -> ∀ v ∈ e.P, e.d2 v = 9)) \/
     (∃ y2 ∈ e.P, e.s ≠ y2 /\ T = {e.s, y2} /\
       (e.d2 e.s = 7 \/ e.d2 y2 = 7 \/ (univ.filter fun u : Fin 13 => u ∉ e.P /\ e.d4 u = 0).card <= 1) /\
       True))
   (A : Fin 7 -> (Finset (Fin 13))) (hAsub : ∀ c, A c ⊆ e.P) (hAav : ∀ c, ∀ v ∈ A c, 1 <= e.avail v c)
   (hAdeg : ∀ v ∈ e.P, (univ.filter fun c : Fin 7 => v ∈ A c).card = (if v ∈ T then e.d2 v - 6 else e.d2 v - 5))
   (hAcap : ∀ c, (A c).card <= cap1 e c)
   (hAphi : ∀ v ∈ e.P, ∀ j1 j2 : Fin 7, j1 ≠ j2 ->
     v ∈ A j1 -> 1 <= e.avail v j2 -> v ∉ A j2 -> (A j2).card + 1 <= cap1 e j2 ->
     (A j1).card + 100 * e.avail v j2 <= ((A j2).card + 1) + 100 * e.avail v j1)
   {cL : Fin 7} (hcLw : e.w cL <= 4)
   (hrest : ∀ c : Fin 7, c ≠ cL -> e.m c = 2 /\ 6 <= e.w c /\ e.w c <= 8 /\ cap1 e c = 2)
   {v x y : Fin 13} (hvx : v ≠ x) (hvy : v ≠ y) (hxy : x ≠ y)
   (hPR : (univ.erase cL).biUnion A = {v, x, y})
   (hdeg2 : ∀ w ∈ ({v, x, y} : (Finset (Fin 13))), 2 <= ((univ.erase cL).filter fun c => w ∈ A c).card)
   {c1 : Fin 7} (hc1R : c1 ∈ univ.erase cL) (hvA1 : v ∈ A c1) (hav1 : e.avail v c1 = 1) (hAeq : A = e.A0 := by assumption) :
   ∃ N_base : Fin 7 -> Finset (Finset (Fin 13)),
     (∀ c, N_base c ⊆ e.L.filter fun z => z.card = 2) /\
     (∀ c, ∀ e₁ ∈ N_base c, ∀ e₂ ∈ N_base c, e₁ ≠ e₂ -> Disjoint e₁ e₂) /\
     (∀ c, ∀ z ∈ N_base c, Disjoint z (e.S c)) /\
     (∀ c₁ c₂, c₁ ≠ c₂ -> Disjoint (N_base c₁) (N_base c₂)) /\
     (∀ c, c ∉ (univ.erase cL) -> N_base c = ∅) /\
     (∀ c ∈ (univ.erase cL), ∀ w ∈ A c, ∃ z ∈ N_base c, w ∈ z) := by
 let R := (univ : Finset (Fin 7)).erase cL
 have hRm2 : ∀ c ∈ R, e.m c = 2 := fun c hc => (hrest c (memp hc).1).1
 have hAcap2 : ∀ c ∈ R, (A c).card <= 2 := fun c hc => by have := hAcap c; rw [(hrest c (memp hc).1).2.2.2] at this; exact this
 have hPeq : e.P = {v, x, y} := by
   have hsub : ({v, x, y} : (Finset (Fin 13))) ⊆ e.P := fun w hw => by
     obtain ⟨c, _, hwc⟩ := mbup (hPR.symm ▸ hw); exact hAsub c hwc
   have hcard : ({v, x, y} : (Finset (Fin 13))).card = 3 := by
     rw [cinm (by simp only [mem_insert, mem_singleton, hvx, hvy, or_self, not_false_eq_true]), cpair hxy]
   have hP3 : e.P.card <= 3 := e.hP3
   exact (eoscl hsub (by omega)).symm
 have hvP : v ∈ e.P := hPeq ▸ mis _ _
 have hxP : x ∈ e.P := hPeq ▸ mim (mis _ _)
 have hyP : y ∈ e.P := hPeq ▸ mim (mim (mss _))
 have hdv7 : 7 <= e.d2 v := (mfp hvP).2
 let Cv := R.filter fun c => v ∈ A c
 let Cx := R.filter fun c => x ∈ A c
 let Cy := R.filter fun c => y ∈ A c
 have hCv_ge2 : 2 <= Cv.card := hdeg2 v (mis _ _)
 have hCx_ge2 : 2 <= Cx.card := hdeg2 x (mim (mis _ _))
 have hCy_ge2 : 2 <= Cy.card := hdeg2 y (mim (mim (mss _)))
 have hc1ne : c1 ≠ cL := (memp hc1R).1
 have ⟨hdv8, hCv_le2, _, _⟩ := branchB_av1_char e hLg1 T A hAsub hAav hAdeg hAcap hAphi hcLw hrest hc1ne hvA1 hav1
 have hCv_eq2 : Cv.card = 2 := by change Cv.card <= 2 at hCv_le2; omega
 have hv_nT : v ∉ T := fun hvT => by
   have := branchB_inT_av2 e hLg1 T A hAsub hAav hAdeg hAcap hAphi hcLw hrest hvT hCv_ge2 hc1ne hvA1; omega
 have hT_card2 : T.card = 2 := by
   rcases hT_spec with ⟨_, _, hall9⟩ | ⟨y2, _, hsy2, hTeq, _, _⟩
   · have hP3 : e.P.card = 3 := by
       rw [hPeq, cinm (by simp only [mem_insert, mem_singleton, hvx, hvy, or_self, not_false_eq_true]), cpair hxy]
     have := hall9 hP3 v hvP; omega
   · rw [hTeq, cpair hsy2]
 have hT_eq : T = {x, y} := by
   have hsub : T ⊆ ({x, y} : (Finset (Fin 13))) := fun w hw => by
     have hwP : w ∈ ({v, x, y} : (Finset (Fin 13))) := hPeq ▸ hTP hw
     rcases mimp hwP with rfl | hxy'; exact absurd hw hv_nT; exact hxy'
   exact eoscl hsub (by rw [cpair hxy, hT_card2])
 have hxT : x ∈ T := hT_eq ▸ mis _ _
 have hyT : y ∈ T := hT_eq ▸ mim (mss _)
 have hx2 : ∀ c ∈ Cx, 2 <= e.avail x c := fun c hc =>
   branchB_inT_av2 e hLg1 T A hAsub hAav hAdeg hAcap hAphi hcLw hrest hxT hCx_ge2 (memp (mfp hc).1).1 (mfp hc).2
 have hy2 : ∀ c ∈ Cy, 2 <= e.avail y c := fun c hc =>
   branchB_inT_av2 e hLg1 T A hAsub hAav hAdeg hAcap hAphi hcLw hrest hyT hCy_ge2 (memp (mfp hc).1).1 (mfp hc).2
 have hdR_eq : ∀ w ∈ e.P, (R.filter fun c => w ∈ A c).card + (if w ∈ A cL then 1 else 0) =
     (if w ∈ T then e.d2 w - 6 else e.d2 w - 5) := fun w hwP => by
   rw [← hAdeg w hwP]
   have h1 : R.filter (fun c => w ∈ A c) = (univ.filter fun c => w ∈ A c).erase cL := by
     ext k; simp only [R, mem_filter, mem_erase, mem_univ, true_and]
     exact ⟨fun ⟨⟨a, _⟩, b⟩ => ⟨a, b⟩, fun ⟨a, b⟩ => ⟨⟨a, trivial⟩, b⟩⟩
   rw [h1]; by_cases hm : w ∈ A cL
   · have hmem : cL ∈ univ.filter fun c => w ∈ A c := mfr ⟨mem_univ cL, hm⟩
     rw [if_pos hm, ceom hmem]; have := cp_r ⟨cL, hmem⟩; omega
   · have hnot : cL ∉ univ.filter fun c => w ∈ A c := fun h => hm (mfp h).2
     rw [if_neg hm, eenm hnot]; omega
 have hCx_sl : Cx.card + 2 <= e.d2 x - 4 := by have := hdR_eq x hxP; change Cx.card + _ = _ at this; rw [if_pos hxT] at this; split_ifs at this <;> omega
 have hCy_sl : Cy.card + 2 <= e.d2 y - 4 := by have := hdR_eq y hyP; change Cy.card + _ = _ at this; rw [if_pos hyT] at this; split_ifs at this <;> omega
 have hdx8 : 8 <= e.d2 x := by omega
 have hdy8 : 8 <= e.d2 y := by omega
 have hsh2 : 2 <= (Cx ∩ Cy).card := by
   have hsh := branchB_av1_shared_ge2 e hLg1 T A hAsub hAav hAdeg hAcap hAphi hcLw hrest hvx hvy hxy hPR hc1ne hvA1 hav1
   have heq_f : (univ.erase cL).filter (fun k => x ∈ A k /\ y ∈ A k) = Cx ∩ Cy := by
     ext k; simp only [R, Cx, Cy, mem_filter, mem_inter, mem_erase, mem_univ]
     exact ⟨fun ⟨⟨a, b⟩, c, d⟩ => ⟨⟨⟨a, b⟩, c⟩, ⟨⟨a, b⟩, d⟩⟩, fun ⟨⟨⟨a, b⟩, c⟩, ⟨_, d⟩⟩ => ⟨⟨a, b⟩, c, d⟩⟩
   rw [heq_f] at hsh; change _ - Cv.card <= _ at hsh; rw [hCv_eq2] at hsh; split_ifs at hsh <;> omega
 have hc1v : c1 ∈ Cv := mfr ⟨hc1R, hvA1⟩
 have hCv_er1 : (Cv.erase c1).card = 1 := by rw [ceom hc1v, hCv_eq2]
 obtain ⟨c2, hc2_er_eq⟩ := ce1p hCv_er1
 have hc2_er : c2 ∈ Cv.erase c1 := hc2_er_eq ▸ mss c2
 have hc12 : c1 ≠ c2 := (memp hc2_er).1.symm
 have hc2v : c2 ∈ Cv := mme hc2_er
 have hc2R : c2 ∈ R := (mfp hc2v).1
 have hvA2 : v ∈ A c2 := (mfp hc2v).2
 have hCv_pair : Cv = {c1, c2} := by
   have hsub : ({c1, c2} : Finset (Fin 7)) ⊆ Cv := isub hc1v (ssir hc2v)
   exact (eoscl hsub (by rw [cpair hc12, hCv_eq2])).symm
 let N2 : Fin 13 -> (Finset (Fin 13)) := fun w => (e.L.filter fun z => z.card = 2 /\ w ∈ z).biUnion fun z => z.erase w
 let U : Fin 13 -> Fin 7 -> (Finset (Fin 13)) := fun w c => N2 w \ e.S c
 have hU_card : ∀ w c, 1 <= e.avail w c -> (U w c).card = e.avail w c := fun w c hav =>
   card_N2_sdiff_eq_avail e.L e.hlin w (e.S c) (not_mem_S_of_avail_pos e.L (e.S c) w hav)
 have hU_pair : ∀ w c1' c2', c1' ∈ R -> c2' ∈ R -> c1' ≠ c2' -> e.d2 w - 4 <= (U w c1' ∪ U w c2').card := fun w c1' c2' h1 h2 hne => by
   have h := p3_union_pair e w c1' c2' hne; rw [hRm2 c1' h1, hRm2 c2' h2] at h; exact h
 have hvS1 : v ∉ e.S c1 := not_mem_S_of_avail_pos e.L (e.S c1) v (hAav c1 v hvA1)
 have hvS2 : v ∉ e.S c2 := not_mem_S_of_avail_pos e.L (e.S c2) v (hAav c2 v hvA2)
 have hxS : ∀ c ∈ Cx, x ∉ e.S c := fun c hc => not_mem_S_of_avail_pos e.L (e.S c) x (show 1 <= e.avail x c by have := hx2 c hc; omega)
 have hyS : ∀ c ∈ Cy, y ∉ e.S c := fun c hc => not_mem_S_of_avail_pos e.L (e.S c) y (show 1 <= e.avail y c by have := hy2 c hc; omega)
 have hUv1_card : (U v c1).card = 1 := by rw [hU_card v c1 (by omega), hav1]
 obtain ⟨z0, hz0_eq⟩ := ce1p hUv1_card
 have hz0_U1 : z0 ∈ U v c1 := hz0_eq ▸ mss z0
 obtain ⟨hLvz0, _, hz0_nv⟩ := edge_of_N2 e.L e.hlin (msdp hz0_U1).1
 have hdj_vz0 : Disjoint ({v, z0} : (Finset (Fin 13))) (e.S c1) := dlp fun w hw hwS => by
   rcases mimp hw with rfl | hw'; exact hvS1 hwS
   rw [msmp hw'] at hwS; exact (msdp hz0_U1).2 hwS
 have hUv2_er_ge2 : 2 <= ((U v c2).erase z0).card := by
   have hu := hU_pair v c1 c2 hc1R hc2R hc12
   have hsub : U v c1 ∪ U v c2 ⊆ insert z0 ((U v c2).erase z0) := fun w hw => by
     by_cases hwz : w = z0; exact hwz ▸ mis _ _
     rcases mump hw with h | h
     · rw [hz0_eq, mem_singleton] at h; exact absurd h hwz
     · exact mim (memr ⟨hwz, h⟩)
   have := clc hsub; have := cil z0 ((U v c2).erase z0); omega
 have add_v_pair : ∀ (Nb : Fin 7 -> Finset (Finset (Fin 13))) (z1 z2 : Fin 13),
     z1 ≠ z2 -> z1 ∈ U v c1 -> z2 ∈ U v c2 ->
     (∀ c, Nb c ⊆ e.L.filter fun z => z.card = 2) ->
     (∀ c, ∀ e₁ ∈ Nb c, ∀ e₂ ∈ Nb c, e₁ ≠ e₂ -> Disjoint e₁ e₂) ->
     (∀ c, ∀ z ∈ Nb c, Disjoint z (e.S c)) ->
     (∀ c₁ c₂, c₁ ≠ c₂ -> Disjoint (Nb c₁) (Nb c₂)) ->
     (∀ c, c ∉ R -> Nb c = ∅) ->
     (∀ c ∈ Cx, (c = c1 /\ z1 = x) \/ (c = c2 /\ z2 = x) \/ ∃ z ∈ Nb c, x ∈ z) ->
     (∀ c ∈ Cy, (c = c1 /\ z1 = y) \/ (c = c2 /\ z2 = y) \/ ∃ z ∈ Nb c, y ∈ z) ->
     (∀ z ∈ Nb c1, Disjoint ({v, z1} : (Finset (Fin 13))) z) ->
     (∀ z ∈ Nb c2, Disjoint ({v, z2} : (Finset (Fin 13))) z) ->
     (∀ c, ({v, z1} : (Finset (Fin 13))) ∉ Nb c) -> (∀ c, ({v, z2} : (Finset (Fin 13))) ∉ Nb c) ->
     ∃ N_base : Fin 7 -> Finset (Finset (Fin 13)),
       (∀ c, N_base c ⊆ e.L.filter fun z => z.card = 2) /\
       (∀ c, ∀ e₁ ∈ N_base c, ∀ e₂ ∈ N_base c, e₁ ≠ e₂ -> Disjoint e₁ e₂) /\
       (∀ c, ∀ z ∈ N_base c, Disjoint z (e.S c)) /\
       (∀ c₁ c₂, c₁ ≠ c₂ -> Disjoint (N_base c₁) (N_base c₂)) /\
       (∀ c, c ∉ R -> N_base c = ∅) /\
       (∀ c ∈ R, ∀ w ∈ A c, ∃ z ∈ N_base c, w ∈ z) :=
   fun Nb z1 z2 hz12 hz1U hz2U h1 h2 h3 h4 h5 hcx hcy hdj1 hdj2 hnu1 hnu2 => by
     obtain ⟨hL1, _, hz1_nv⟩ := edge_of_N2 e.L e.hlin (msdp hz1U).1
     obtain ⟨hL2, _, hz2_nv⟩ := edge_of_N2 e.L e.hlin (msdp hz2U).1
     have hdjS1 : Disjoint ({v, z1} : (Finset (Fin 13))) (e.S c1) := dlp fun w hw hwS => by
       rcases mimp hw with rfl | hw'; exact hvS1 hwS
       rw [msmp hw'] at hwS; exact (msdp hz1U).2 hwS
     have hdjS2 : Disjoint ({v, z2} : (Finset (Fin 13))) (e.S c2) := dlp fun w hw hwS => by
       rcases mimp hw with rfl | hw'; exact hvS2 hwS
       rw [msmp hw'] at hwS; exact (msdp hz2U).2 hwS
     obtain ⟨Nb1, a1, a2, a3, a4, a5, hsub1, hm1, hdef1⟩ :=
       add_edge_to_color e R Nb h1 h2 h3 h4 h5 hc1R hz1_nv.symm hL1 hdjS1 hdj1 hnu1
     have hne_edges : ({v, z2} : (Finset (Fin 13))) ≠ {v, z1} := fun hEq => by
       have hm : z2 ∈ ({v, z1} : (Finset (Fin 13))) := hEq ▸ mim (mss _)
       rcases mimp hm with h | h; exact hz2_nv h; exact hz12 (msmp h).symm
     obtain ⟨Nb2, b1, b2, b3, b4, b5, hsub2, hm2, _⟩ :=
       add_edge_to_color e R Nb1 a1 a2 a3 a4 a5 hc2R hz2_nv.symm hL2 hdjS2
         (fun z hz => by rw [hdef1 c2, if_neg hc12.symm] at hz; exact hdj2 z hz)
         (fun c hmem => by
           rw [hdef1 c] at hmem; split_ifs at hmem with hc
           · rcases mimp hmem with h | h; exact hne_edges h; exact hnu2 c h
           · exact hnu2 c hmem)
     refine ⟨Nb2, b1, b2, b3, b4, b5, fun c hcR w hwA => ?_⟩
     have hwP : w ∈ ({v, x, y} : (Finset (Fin 13))) := hPeq ▸ hAsub c hwA
     rcases mimp hwP with hwv | hw'
     · rw [hwv] at hwA ⊢
       have hcv : c ∈ Cv := mfr ⟨hcR, hwA⟩
       rw [hCv_pair] at hcv
       rcases mimp hcv with hc1' | hc'
       · rw [hc1']; exact ⟨({v, z1} : (Finset (Fin 13))), hsub2 c1 hm1, mis _ _⟩
       · rw [msmp hc']; exact ⟨({v, z2} : (Finset (Fin 13))), hm2, mis _ _⟩
     · rcases mimp hw' with hwx | hw''
       · rw [hwx] at hwA ⊢
         rcases hcx c (mfr ⟨hcR, hwA⟩) with ⟨hc1', hz1'⟩ | ⟨hc2', hz2'⟩ | ⟨z, hz, hxz⟩
         · rw [hc1']; exact ⟨({v, x} : (Finset (Fin 13))), hz1' ▸ hsub2 c1 hm1, mim (mss _)⟩
         · rw [hc2']; exact ⟨({v, x} : (Finset (Fin 13))), hz2' ▸ hm2, mim (mss _)⟩
         · exact ⟨z, hsub2 c (hsub1 c hz), hxz⟩
       · rw [msmp hw''] at hwA ⊢
         rcases hcy c (mfr ⟨hcR, hwA⟩) with ⟨hc1', hz1'⟩ | ⟨hc2', hz2'⟩ | ⟨z, hz, hyz⟩
         · rw [hc1']; exact ⟨({v, y} : (Finset (Fin 13))), hz1' ▸ hsub2 c1 hm1, mim (mss _)⟩
         · rw [hc2']; exact ⟨({v, y} : (Finset (Fin 13))), hz2' ▸ hm2, mim (mss _)⟩
         · exact ⟨z, hsub2 c (hsub1 c hz), hyz⟩
 have hCxR : Cx ⊆ R := fsub _ _
 have hCyR : Cy ⊆ R := fsub _ _
 have hnc_sh : ∀ {c : Fin 7}, c ∈ R -> v ∈ A c -> c ∉ Cx ∩ Cy := fun {c} hcR hvA hsh => by
   have hsub : ({v, x, y} : (Finset (Fin 13))) ⊆ A c :=
     isub hvA (isub (mfp (minp hsh).1).2 (ssir (mfp (minp hsh).2).2))
   have hc3 : ({v, x, y} : (Finset (Fin 13))).card = 3 := by
     rw [cinm (by simp only [mem_insert, mem_singleton, hvx, hvy, or_self, not_false_eq_true]), cpair hxy]
   have := clc hsub; have := hAcap2 c hcR; omega
 have hc1_nsh : c1 ∉ Cx ∩ Cy := hnc_sh hc1R hvA1
 have hc2_nsh : c2 ∉ Cx ∩ Cy := hnc_sh hc2R hvA2
 have hsh1 : (Cx ∩ Cy).Nonempty := cp_p (by omega)
 have hU_of_L : ∀ {w u : Fin 13} {c : Fin 7}, ({w, u} : (Finset (Fin 13))) ∈ e.L -> u ∉ e.S c -> w ≠ u -> u ∈ U w c :=
   fun {w u c} hL huS hne => msdr ⟨mbur ⟨{w, u}, mfr ⟨hL, cpair hne, mis _ _⟩,
     memr ⟨hne.symm, mim (mss _)⟩⟩, huS⟩
 have hnotU_of_notL : ∀ {w u : Fin 13}, ({w, u} : (Finset (Fin 13))) ∉ e.L -> ∀ c, u ∉ U w c :=
   fun {w u} hnL c hu => hnL (edge_of_N2 e.L e.hlin (msdp hu).1).1
 have hU_card2 : ∀ {w : Fin 13} {Cw : Finset (Fin 7)}, (∀ c ∈ Cw, 2 <= e.avail w c) -> ∀ c ∈ Cw, 2 <= (U w c).card :=
   fun {w Cw} hw2 c hc => by rw [hU_card w c (by have := hw2 c hc; omega)]; exact hw2 c hc
 have solve_A1 : ∀ (p q : Fin 13) (hvp : v ≠ p) (hvq : v ≠ q) (hpq : p ≠ q)
     (Cp Cq : Finset (Fin 7))
     (hCeq : (p = x /\ q = y /\ Cp = Cx /\ Cq = Cy) \/ (p = y /\ q = x /\ Cp = Cy /\ Cq = Cx)),
     z0 ≠ p -> z0 ≠ q -> c2 ∈ Cp -> p ∈ U v c2 ->
     ∃ N_base : Fin 7 -> Finset (Finset (Fin 13)),
       (∀ c, N_base c ⊆ e.L.filter fun z => z.card = 2) /\
       (∀ c, ∀ e₁ ∈ N_base c, ∀ e₂ ∈ N_base c, e₁ ≠ e₂ -> Disjoint e₁ e₂) /\
       (∀ c, ∀ z ∈ N_base c, Disjoint z (e.S c)) /\
       (∀ c₁ c₂, c₁ ≠ c₂ -> Disjoint (N_base c₁) (N_base c₂)) /\
       (∀ c, c ∉ R -> N_base c = ∅) /\
       (∀ c ∈ R, ∀ w ∈ A c, ∃ z ∈ N_base c, w ∈ z) :=
   fun p q hvp hvq hpq Cp Cq hCeq hz0p hz0q hc2p hpU2 => by
     have hCpR : Cp ⊆ R := by rcases hCeq with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩; exact hCxR; exact hCyR
     have hCqR : Cq ⊆ R := by rcases hCeq with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩; exact hCyR; exact hCxR
     have hpS : ∀ c ∈ Cp, p ∉ e.S c := by rcases hCeq with ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩; exact hxS; exact hyS
     have hqS : ∀ c ∈ Cq, q ∉ e.S c := by rcases hCeq with ⟨_, rfl, _, rfl⟩ | ⟨_, rfl, _, rfl⟩; exact hyS; exact hxS
     have hp2 : ∀ c ∈ Cp, 2 <= e.avail p c := by rcases hCeq with ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩; exact hx2; exact hy2
     have hq2 : ∀ c ∈ Cq, 2 <= e.avail q c := by rcases hCeq with ⟨_, rfl, _, rfl⟩ | ⟨_, rfl, _, rfl⟩; exact hy2; exact hx2
     have hCp_sl : Cp.card + 2 <= e.d2 p - 4 := by rcases hCeq with ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩; exact hCx_sl; exact hCy_sl
     have hCq_sl : Cq.card + 2 <= e.d2 q - 4 := by rcases hCeq with ⟨_, rfl, _, rfl⟩ | ⟨_, rfl, _, rfl⟩; exact hCy_sl; exact hCx_sl
     have hdp8 : 8 <= e.d2 p := by rcases hCeq with ⟨rfl, _, _, _⟩ | ⟨rfl, _, _, _⟩; exact hdx8; exact hdy8
     have hdq8 : 8 <= e.d2 q := by rcases hCeq with ⟨_, rfl, _, _⟩ | ⟨_, rfl, _, _⟩; exact hdy8; exact hdx8
     have hsh_pq : 2 <= (Cp ∩ Cq).card := by rcases hCeq with ⟨_, _, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩; exact hsh2; rw [inter_comm]; exact hsh2
     have hc1_nsh' : c1 ∉ Cp ∩ Cq := by rcases hCeq with ⟨_, _, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩; exact hc1_nsh; rw [inter_comm]; exact hc1_nsh
     have hc2_nsh' : c2 ∉ Cp ∩ Cq := by rcases hCeq with ⟨_, _, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩; exact hc2_nsh; rw [inter_comm]; exact hc2_nsh
     have add_v_pq : ∀ (Nb : Fin 7 -> Finset (Finset (Fin 13))) (z1 z2 : Fin 13),
         z1 ≠ z2 -> z1 ∈ U v c1 -> z2 ∈ U v c2 ->
         (∀ c, Nb c ⊆ e.L.filter fun z => z.card = 2) ->
         (∀ c, ∀ e₁ ∈ Nb c, ∀ e₂ ∈ Nb c, e₁ ≠ e₂ -> Disjoint e₁ e₂) ->
         (∀ c, ∀ z ∈ Nb c, Disjoint z (e.S c)) ->
         (∀ c₁ c₂, c₁ ≠ c₂ -> Disjoint (Nb c₁) (Nb c₂)) ->
         (∀ c, c ∉ R -> Nb c = ∅) ->
         (∀ c ∈ Cp, (c = c1 /\ z1 = p) \/ (c = c2 /\ z2 = p) \/ ∃ z ∈ Nb c, p ∈ z) ->
         (∀ c ∈ Cq, (c = c1 /\ z1 = q) \/ (c = c2 /\ z2 = q) \/ ∃ z ∈ Nb c, q ∈ z) ->
         (∀ z ∈ Nb c1, Disjoint ({v, z1} : (Finset (Fin 13))) z) ->
         (∀ z ∈ Nb c2, Disjoint ({v, z2} : (Finset (Fin 13))) z) ->
         (∀ c, ({v, z1} : (Finset (Fin 13))) ∉ Nb c) -> (∀ c, ({v, z2} : (Finset (Fin 13))) ∉ Nb c) ->
         ∃ N_base : Fin 7 -> Finset (Finset (Fin 13)),
           (∀ c, N_base c ⊆ e.L.filter fun z => z.card = 2) /\
           (∀ c, ∀ e₁ ∈ N_base c, ∀ e₂ ∈ N_base c, e₁ ≠ e₂ -> Disjoint e₁ e₂) /\
           (∀ c, ∀ z ∈ N_base c, Disjoint z (e.S c)) /\
           (∀ c₁ c₂, c₁ ≠ c₂ -> Disjoint (N_base c₁) (N_base c₂)) /\
           (∀ c, c ∉ R -> N_base c = ∅) /\
           (∀ c ∈ R, ∀ w ∈ A c, ∃ z ∈ N_base c, w ∈ z) := by
       rcases hCeq with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
       · exact add_v_pair
       · exact fun Nb z1 z2 h1 h2 h3 h4 h5 h6 h7 h8 hp_c hq_c d1 d2 n1 n2 =>
           add_v_pair Nb z1 z2 h1 h2 h3 h4 h5 h6 h7 h8 hq_c hp_c d1 d2 n1 n2
     have hLvp : ({v, p} : (Finset (Fin 13))) ∈ e.L := (edge_of_N2 e.L e.hlin (msdp hpU2).1).1
     have hc1_np : c1 ∉ Cp := fun hc1p => by
       have hpU1 : p ∈ U v c1 := hU_of_L hLvp (hpS c1 hc1p) hvp
       rw [hz0_eq, mem_singleton] at hpU1; exact hz0p hpU1.symm
     have hc2_nq : c2 ∉ Cq := fun hc2q => hc2_nsh' (minr ⟨hc2p, hc2q⟩)
     have hCp_ge3 : 3 <= Cp.card := by
       have hsub : insert c2 (Cp ∩ Cq) ⊆ Cp := isub hc2p inter_subset_left
       have := clc hsub; rw [cinm hc2_nsh'] at this; omega
     have hdp9 : 9 <= e.d2 p := by omega
     have hc1q_nLvq : c1 ∈ Cq -> ({v, q} : (Finset (Fin 13))) ∉ e.L := fun hc1q hLvq => by
       have hqU1 : q ∈ U v c1 := hU_of_L hLvq (hqS c1 hc1q) hvq
       rw [hz0_eq, mem_singleton] at hqU1; exact hz0q hqU1.symm
     let Cp' := Cp.erase c2
     have hCp'_card : Cp'.card = Cp.card - 1 := ceom hc2p
     have hsh_p'q : Cp' ∩ Cq = Cp ∩ Cq := by
       ext c; simp only [Cp', mem_inter, mem_erase]
       exact ⟨fun ⟨⟨_, h1⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨fun h => hc2_nq (h ▸ h2), h1⟩, h2⟩⟩
     by_cases hbad1 : c1 ∈ Cq /\ ({p, q} : (Finset (Fin 13))) ∈ e.L /\ U q c1 = {p, z0}
     ·
       obtain ⟨hc1q, hLpq, hUq1_eq⟩ := hbad1
       have hnLvq : ({v, q} : (Finset (Fin 13))) ∉ e.L := hc1q_nLvq hc1q
       have hq_nU2 : q ∉ U v c2 := hnotU_of_notL hnLvq c2
       have hv_nUq : ∀ c, v ∉ U q c := hnotU_of_notL (by rw [pair_comm]; exact hnLvq)
       have hCq_ge3 : 3 <= Cq.card := by
         have hsub : insert c1 (Cp ∩ Cq) ⊆ Cq := isub hc1q inter_subset_right
         have := clc hsub; rw [cinm hc1_nsh'] at this; omega
       have hdq9 : 9 <= e.d2 q := by omega
       have hp_nSc1 : p ∉ e.S c1 := (msdp (hUq1_eq ▸ mis p {z0} : p ∈ U q c1)).2
       have hdj_pqc1 : Disjoint ({p, q} : (Finset (Fin 13))) (e.S c1) := dlp fun w hw hwS => by
         rcases mimp hw with rfl | hw'; exact hp_nSc1 hwS
         rw [msmp hw'] at hwS; exact hqS c1 hc1q hwS
       let Cq' := Cq.erase c1
       have hCq'_card : Cq'.card = Cq.card - 1 := ceom hc1q
       let Uq' : Fin 7 -> (Finset (Fin 13)) := fun c => U q c \ {p}
       have hUq'_ge3 : ∀ c ∈ Cq', 3 <= (Uq' c).card := fun c hc => by
         have hc_ne : c ≠ c1 := (memp hc).1
         have hc_q : c ∈ Cq := mme hc
         have hu := hU_pair q c1 c hc1R (hCqR hc_q) hc_ne.symm
         have hsub : U q c1 ∪ U q c ⊆ insert p (insert z0 (Uq' c)) := fun w hw => by
           by_cases hwp : w = p; exact hwp ▸ mis _ _
           by_cases hwz : w = z0; exact mim (hwz ▸ mis _ _)
           rcases mump hw with h | h
           · rw [hUq1_eq] at h; rcases mimp h with h1 | h1; exact absurd h1 hwp; exact absurd (msmp h1) hwz
           · exact mim (mim (msdr ⟨h, fun h' => hwp (msmp h')⟩))
         have := clc hsub; have := cil p (insert z0 (Uq' c)); have := cil z0 (Uq' c); omega
       by_cases hcb : ∃ c_bad ∈ Cp', U p c_bad = {v, q}
       · obtain ⟨c_bad, hcb_p', hUp_cb⟩ := hcb
         have hcb_p : c_bad ∈ Cp := mme hcb_p'
         have hcb_ne2 : c_bad ≠ c2 := (memp hcb_p').1
         have hcb_ne1 : c_bad ≠ c1 := fun h => hc1_np (h ▸ hcb_p)
         have hcb_R : c_bad ∈ R := hCpR hcb_p
         have hUp_ge3 : ∀ c ∈ Cp.erase c_bad, 3 <= (U p c \ {v, q}).card := fun c hc => by
           have hne := (memp hc).1; have hc_p := mme hc
           have hu := hU_pair p c_bad c hcb_R (hCpR hc_p) hne.symm
           have hsub : U p c_bad ∪ U p c ⊆ ({v, q} : (Finset (Fin 13))) ∪ (U p c \ {v, q}) := fun w hw => by
             by_cases hm : w ∈ ({v, q} : (Finset (Fin 13))); exact mul_ _ hm
             rcases mump hw with h | h; exact absurd (hUp_cb ▸ h) hm; exact mur_ _ (msdr ⟨h, hm⟩)
           have := clc hsub; have := cul ({v, q} : (Finset (Fin 13))) (U p c \ {v, q}); have := cpair hvq; omega
         obtain ⟨z2, hz2_in⟩ := cp_p (by
           have h1 : (((U v c2).erase z0).erase p).card >= 1 := by
             by_cases hm : p ∈ (U v c2).erase z0; rw [ceom hm]; omega; rw [eenm hm]; omega
           omega : 0 < (((U v c2).erase z0).erase p).card)
         have hz2_np : z2 ≠ p := (memp hz2_in).1
         have hz2_nz0 : z2 ≠ z0 := (memp (mme hz2_in)).1
         have hz2_U2 : z2 ∈ U v c2 := mme (mme hz2_in)
         have hz2_nq : z2 ≠ q := fun h => hq_nU2 (h ▸ hz2_U2)
         have hz2_nv : z2 ≠ v := (edge_of_N2 e.L e.hlin (msdp hz2_U2).1).2.2
         have hUp2_ge2 : 2 <= ((U p c2 \ {v, q}).erase z2).card := by
           have h3 := hUp_ge3 c2 (memr ⟨hcb_ne2.symm, hc2p⟩)
           by_cases hm : z2 ∈ U p c2 \ {v, q}; rw [ceom hm]; omega; rw [eenm hm]; omega
         obtain ⟨w2, hw2_in⟩ := cp_p (by omega : 0 < ((U p c2 \ {v, q}).erase z2).card)
         have hw2_nz2 : w2 ≠ z2 := (memp hw2_in).1
         have hw2_U2 : w2 ∈ U p c2 := (msdp (mme hw2_in)).1
         have hw2_nv : w2 ≠ v := fun h => (msdp (mme hw2_in)).2 (h ▸ mis _ _)
         have hw2_nq : w2 ≠ q := fun h => (msdp (mme hw2_in)).2 (h ▸ mim (mss _))
         obtain ⟨hLpw2, _, hw2_np⟩ := edge_of_N2 e.L e.hlin (msdp hw2_U2).1
         let Cp'' := Cp'.erase c_bad
         let Up'' : Fin 7 -> (Finset (Fin 13)) := fun c => U p c \ {v, q, w2}
         obtain ⟨fp, fq, hfp_inj, hfp_mem, hfq_inj, hfq_mem, hdj_pq⟩ :=
           hall_two_vertex_match_slack2 Cp'' Cq' Up'' Uq'
             (fun c hc => by
               have h3 := hUp_ge3 c (memr ⟨(memp hc).1, mme (mme hc)⟩)
               have hsub : U p c \ {v, q} ⊆ insert w2 (Up'' c) := fun w hw => by
                 by_cases hww : w = w2; exact hww ▸ mis _ _
                 exact mim (msdr ⟨(msdp hw).1, fun hm => by
                   rcases mimp hm with h | h; exact (msdp hw).2 (h ▸ mis _ _)
                   rcases mimp h with h' | h'; exact (msdp hw).2 (h' ▸ mim (mss _))
                   exact hww (msmp h')⟩)
               have := clc hsub; have := cil w2 (Up'' c); omega)
             (fun ca ha cb hb hne => by
               have ha_p := mme (mme ha); have hb_p := mme (mme hb)
               have hu := hU_pair p ca cb (hCpR ha_p) (hCpR hb_p) hne
               have hsub : U p ca ∪ U p cb ⊆ (Up'' ca ∪ Up'' cb) ∪ ({v, q, w2} : (Finset (Fin 13))) := fun w hw => by
                 by_cases hm : w ∈ ({v, q, w2} : (Finset (Fin 13))); exact mur_ _ hm
                 rcases mump hw with h | h
                 · exact mul_ _ (mul_ _ (msdr ⟨h, hm⟩))
                 · exact mul_ _ (mur_ _ (msdr ⟨h, hm⟩))
               have := clc hsub; have := cul (Up'' ca ∪ Up'' cb) ({v, q, w2} : (Finset (Fin 13)))
               have hc3 : ({v, q, w2} : (Finset (Fin 13))).card <= 3 := (cil v {q, w2}).trans (by have := cil q {w2}; rw [csing] at this; omega)
               have hc_er : Cp''.card = Cp.card - 2 := by rw [ceom hcb_p', hCp'_card]; omega
               omega)
             (fun c hc => by have := hUq'_ge3 c hc; omega)
             (fun c hc => by have := hUq'_ge3 c (minp hc).2; omega)
             (fun ca ha cb hb hne => by
               have ha_q := mme ha; have hb_q := mme hb
               have hu := hU_pair q ca cb (hCqR ha_q) (hCqR hb_q) hne
               have hsub : U q ca ∪ U q cb ⊆ (Uq' ca ∪ Uq' cb) ∪ ({p} : (Finset (Fin 13))) := fun w hw => by
                 by_cases hwp : w = p; exact mur_ _ (hwp ▸ mss _)
                 rcases mump hw with h | h
                 · exact mul_ _ (mul_ _ (msdr ⟨h, fun hm => hwp (msmp hm)⟩))
                 · exact mul_ _ (mur_ _ (msdr ⟨h, fun hm => hwp (msmp hm)⟩))
               have := clc hsub; have := cul (Uq' ca ∪ Uq' cb) ({p} : (Finset (Fin 13))); rw [csing] at this; omega)
         have hfp_U : ∀ c : ↑Cp'', fp c ∈ U p c.1 := fun c => (msdp (hfp_mem c)).1
         have hfp_nq : ∀ c : ↑Cp'', fp c ≠ q := fun c h => (msdp (hfp_mem c)).2 (h ▸ mim (mis _ _))
         have hfp_nv : ∀ c : ↑Cp'', fp c ≠ v := fun c h => (msdp (hfp_mem c)).2 (h ▸ mis _ _)
         have hfp_nw2 : ∀ c : ↑Cp'', fp c ≠ w2 := fun c h => (msdp (hfp_mem c)).2 (h ▸ mim (mim (mss _)))
         have hfq_U : ∀ c : ↑Cq', fq c ∈ U q c.1 := fun c => (msdp (hfq_mem c)).1
         have hfq_np : ∀ c : ↑Cq', fq c ≠ p := fun c h => (msdp (hfq_mem c)).2 (h ▸ mss _)
         have hfq_nv : ∀ c : ↑Cq', fq c ≠ v := fun c h => hv_nUq c.1 (h ▸ hfq_U c)
         obtain ⟨Nb0, a1, a2, a3, a4, a5, hm_c1, hcov_p0, hcov_q0, _, _, hmem0⟩ :=
           mk_nb_two e R hpq Cp'' Cq' (fun c hc => hCpR (mme (mme hc))) (fun c hc => hCqR (mme hc))
             (fun c hc => hpS c (mme (mme hc))) (fun c hc => hqS c (mme hc))
             (some c1) (fun c h => by
               have hEq : c = c1 := Option.some.inj h.symm; subst hEq
               exact ⟨hc1R, hLpq, hdj_pqc1, fun hm => hc1_np (mme (mme hm)), nmer _ _⟩)
             fp hfp_inj hfp_U hfp_nq fq hfq_inj hfq_U hfq_np hdj_pq
         have hv_Scb : v ∉ e.S c_bad := (msdp (hUp_cb ▸ mis v {q} : v ∈ U p c_bad)).2
         have hdj_pv_cb : Disjoint ({p, v} : (Finset (Fin 13))) (e.S c_bad) := dlp fun w hw hwS => by
           rcases mimp hw with rfl | hw'; exact hpS c_bad hcb_p hwS; rw [msmp hw'] at hwS; exact hv_Scb hwS
         have hdj_pv_Nb0 : ∀ z ∈ Nb0 c_bad, Disjoint ({p, v} : (Finset (Fin 13))) z := fun z hz => by
           rcases hmem0 c_bad z hz with ⟨hc1', _⟩ | ⟨hp', _⟩ | ⟨hq', rfl⟩
           · exact absurd (Option.some.inj hc1'.symm) hcb_ne1
           · exact absurd hp' (nmer _ _)
           · refine dlp fun w hw1 hw2 => ?_
             rcases mimp hw1 with rfl | hw1'
             · rcases mimp hw2 with h | h; exact hpq h; exact hfq_np ⟨c_bad, hq'⟩ (msmp h).symm
             · rw [msmp hw1'] at hw2
               rcases mimp hw2 with h | h; exact hvq h; exact hfq_nv ⟨c_bad, hq'⟩ (msmp h).symm
         have hnu_pv : ∀ c, ({p, v} : (Finset (Fin 13))) ∉ Nb0 c := fun c hm => by
           rcases hmem0 c {p, v} hm with ⟨_, hEq⟩ | ⟨hp', hEq⟩ | ⟨hq', hEq⟩
           · have hv_in : v ∈ ({p, q} : (Finset (Fin 13))) := hEq.symm ▸ mim (mss _)
             rcases mimp hv_in with h | h; exact hvp h; exact hvq (msmp h)
           · have hv_in : v ∈ ({p, fp ⟨c, hp'⟩} : (Finset (Fin 13))) := hEq.symm ▸ mim (mss _)
             rcases mimp hv_in with h | h; exact hvp h; exact hfp_nv ⟨c, hp'⟩ (msmp h).symm
           · have hv_in : v ∈ ({q, fq ⟨c, hq'⟩} : (Finset (Fin 13))) := hEq.symm ▸ mim (mss _)
             rcases mimp hv_in with h | h; exact hvq h; exact hfq_nv ⟨c, hq'⟩ (msmp h).symm
         obtain ⟨Nb1, b1, b2, b3, b4, b5, hsub1, hm_cb, hdef1⟩ :=
           add_edge_to_color e R Nb0 a1 a2 a3 a4 a5 hcb_R hvp.symm (by rw [pair_comm]; exact hLvp) hdj_pv_cb hdj_pv_Nb0 hnu_pv
         have hNb1_c2_empty : Nb1 c2 = ∅ := by
           rw [hdef1 c2, if_neg hcb_ne2.symm]; refine eq_empty_iff_forall_notMem.mpr fun z hz => ?_
           rcases hmem0 c2 z hz with ⟨hc1', _⟩ | ⟨hp', _⟩ | ⟨hq', _⟩
           · exact hc12 (Option.some.inj hc1'.symm).symm
           · exact nmer c2 Cp (mme hp')
           · exact hc2_nq (mme hq')
         have hdj_pw2_c2 : Disjoint ({p, w2} : (Finset (Fin 13))) (e.S c2) := dlp fun w hw hwS => by
           rcases mimp hw with rfl | hw'; exact hpS c2 hc2p hwS; rw [msmp hw'] at hwS; exact (msdp hw2_U2).2 hwS
         have hnu_pw2 : ∀ c, ({p, w2} : (Finset (Fin 13))) ∉ Nb1 c := fun c hm => by
           rw [hdef1 c] at hm
           have hin0 : ({p, w2} : (Finset (Fin 13))) ∈ Nb0 c := by
             split_ifs at hm with hc
             · rcases mimp hm with hEq | h'
               · have hw2_in : w2 ∈ ({p, v} : (Finset (Fin 13))) := hEq ▸ mim (mss _)
                 rcases mimp hw2_in with h | h; exact absurd h hw2_np; exact absurd (msmp h) hw2_nv
               · exact h'
             · exact hm
           rcases hmem0 c {p, w2} hin0 with ⟨_, hEq⟩ | ⟨hp', hEq⟩ | ⟨hq', hEq⟩
           · have hw2_in : w2 ∈ ({p, q} : (Finset (Fin 13))) := hEq.symm ▸ mim (mss _)
             rcases mimp hw2_in with h | h; exact hw2_np h; exact hw2_nq (msmp h)
           · have hw2_in : w2 ∈ ({p, fp ⟨c, hp'⟩} : (Finset (Fin 13))) := hEq.symm ▸ mim (mss _)
             rcases mimp hw2_in with h | h; exact hw2_np h; exact hfp_nw2 ⟨c, hp'⟩ (msmp h).symm
           · have hp_in : p ∈ ({q, fq ⟨c, hq'⟩} : (Finset (Fin 13))) := hEq.symm ▸ mis _ _
             rcases mimp hp_in with h | h; exact hpq h; exact hfq_np ⟨c, hq'⟩ (msmp h).symm
         obtain ⟨Nb2, c1', c2', c3', c4', c5', hsub2, hm_c2, hdef2⟩ :=
           add_edge_to_color e R Nb1 b1 b2 b3 b4 b5 hc2R hw2_np.symm hLpw2 hdj_pw2_c2
             (fun z hz => by rw [hNb1_c2_empty] at hz; exact absurd hz (nme _)) hnu_pw2
         have hnu_v_other : ∀ (z_v : Fin 13), z_v ≠ p -> z_v ≠ q -> ∀ c, ({v, z_v} : (Finset (Fin 13))) ∉ Nb2 c := fun z_v hzp hzq c hm => by
           rw [hdef2 c] at hm
           have hm1 : ({v, z_v} : (Finset (Fin 13))) ∈ Nb1 c := by
             split_ifs at hm with h2
             · rcases mimp hm with hEq | h'
               · have hv_in : v ∈ ({p, w2} : (Finset (Fin 13))) := hEq ▸ mis _ _
                 rcases mimp hv_in with h | h; exact absurd h hvp; exact absurd (msmp h).symm hw2_nv
               · exact h'
             · exact hm
           rw [hdef1 c] at hm1
           have hm0 : ({v, z_v} : (Finset (Fin 13))) ∈ Nb0 c := by
             split_ifs at hm1 with hb
             · rcases mimp hm1 with hEq | h'
               · have hp_in : p ∈ ({v, z_v} : (Finset (Fin 13))) := hEq.symm ▸ mis _ _
                 rcases mimp hp_in with h | h; exact absurd h.symm hvp; exact absurd (msmp h).symm hzp
               · exact h'
             · exact hm1
           rcases hmem0 c {v, z_v} hm0 with ⟨_, hEq⟩ | ⟨hp', hEq⟩ | ⟨hq', hEq⟩
           · have hv_in : v ∈ ({p, q} : (Finset (Fin 13))) := hEq.symm ▸ mis _ _
             rcases mimp hv_in with h | h; exact hvp h; exact hvq (msmp h)
           · have hv_in : v ∈ ({p, fp ⟨c, hp'⟩} : (Finset (Fin 13))) := hEq.symm ▸ mis _ _
             rcases mimp hv_in with h | h; exact hvp h; exact hfp_nv ⟨c, hp'⟩ (msmp h).symm
           · have hv_in : v ∈ ({q, fq ⟨c, hq'⟩} : (Finset (Fin 13))) := hEq.symm ▸ mis _ _
             rcases mimp hv_in with h | h; exact hvq h; exact hfq_nv ⟨c, hq'⟩ (msmp h).symm
         refine add_v_pq Nb2 z0 z2 hz2_nz0.symm hz0_U1 hz2_U2 c1' c2' c3' c4' c5'
           (fun c hc => by
             by_cases h2 : c = c2; exact Or.inr (Or.inr ⟨{p, w2}, h2 ▸ hm_c2, mis _ _⟩)
             by_cases hb : c = c_bad; exact Or.inr (Or.inr ⟨{p, v}, hsub2 c (hb ▸ hm_cb), mis _ _⟩)
             obtain ⟨z, hz, hpz⟩ := hcov_p0 c (memr ⟨hb, memr ⟨h2, hc⟩⟩)
             exact Or.inr (Or.inr ⟨z, hsub2 c (hsub1 c hz), hpz⟩))
           (fun c hc => by
             by_cases h1 : c = c1; exact Or.inr (Or.inr ⟨{p, q}, hsub2 c (hsub1 c (h1 ▸ hm_c1 c1 rfl)), mim (mss _)⟩)
             obtain ⟨z, hz, hqz⟩ := hcov_q0 c (memr ⟨h1, hc⟩)
             exact Or.inr (Or.inr ⟨z, hsub2 c (hsub1 c hz), hqz⟩))
           (fun z hz => by
             rw [hdef2 c1, if_neg hc12, hdef1 c1, if_neg hcb_ne1.symm] at hz
             rcases hmem0 c1 z hz with ⟨_, rfl⟩ | ⟨hp', _⟩ | ⟨hq', _⟩
             · refine dlp fun w hw1 hw2 => ?_
               rcases mimp hw1 with rfl | hw1'
               · rcases mimp hw2 with h | h; exact hvp h; exact hvq (msmp h)
               · rw [msmp hw1'] at hw2
                 rcases mimp hw2 with h | h; exact hz0p h; exact hz0q (msmp h)
             · exact absurd (mme (mme hp')) hc1_np
             · exact absurd hq' (nmer _ _))
           (fun z hz => by
             rw [hdef2 c2, if_pos rfl, hNb1_c2_empty] at hz
             rw [msmp hz]; refine dlp fun w hw1 hw2 => ?_
             rcases mimp hw1 with rfl | hw1'
             · rcases mimp hw2 with h | h; exact hvp h; exact hw2_nv.symm (msmp h)
             · rw [msmp hw1'] at hw2
               rcases mimp hw2 with h | h; exact hz2_np h; exact hw2_nz2.symm (msmp h))
           (hnu_v_other z0 hz0p hz0q) (hnu_v_other z2 hz2_np hz2_nq)
       · push_neg at hcb
         let Up' : Fin 7 -> (Finset (Fin 13)) := fun c => U p c \ {v, q}
         obtain ⟨fp, fq, hfp_inj, hfp_mem, hfq_inj, hfq_mem, hdj_pq⟩ :=
           hall_two_vertex_match_slack2 Cp' Cq' Up' Uq'
             (fun c hc => by
               have h2 := hU_card2 hp2 c (mme hc)
               by_contra h0; push_neg at h0; dsimp only [Up'] at h0
               have hsub : U p c ⊆ {v, q} := fun w hw => by
                 by_contra hn; have := cp_r ⟨w, msdr ⟨hw, hn⟩⟩; omega
               exact hcb c hc (eoscl hsub (by rw [cpair hvq]; omega)))
             (fun ca ha cb hb hne => by
               have ha_p := mme ha; have hb_p := mme hb
               have hu := hU_pair p ca cb (hCpR ha_p) (hCpR hb_p) hne
               have hsub : U p ca ∪ U p cb ⊆ (Up' ca ∪ Up' cb) ∪ ({v, q} : (Finset (Fin 13))) := fun w hw => by
                 by_cases hm : w ∈ ({v, q} : (Finset (Fin 13))); exact mur_ _ hm
                 rcases mump hw with h | h
                 · exact mul_ _ (mul_ _ (msdr ⟨h, hm⟩))
                 · exact mul_ _ (mur_ _ (msdr ⟨h, hm⟩))
               have := clc hsub; have := cul (Up' ca ∪ Up' cb) ({v, q} : (Finset (Fin 13))); have := cpair hvq; omega)
             (fun c hc => by have := hUq'_ge3 c hc; omega)
             (fun c hc => by have := hUq'_ge3 c (minp hc).2; omega)
             (fun ca ha cb hb hne => by
               have ha_q := mme ha; have hb_q := mme hb
               have hu := hU_pair q ca cb (hCqR ha_q) (hCqR hb_q) hne
               have hsub : U q ca ∪ U q cb ⊆ (Uq' ca ∪ Uq' cb) ∪ ({p} : (Finset (Fin 13))) := fun w hw => by
                 by_cases hwp : w = p; exact mur_ _ (hwp ▸ mss _)
                 rcases mump hw with h | h
                 · exact mul_ _ (mul_ _ (msdr ⟨h, fun hm => hwp (msmp hm)⟩))
                 · exact mul_ _ (mur_ _ (msdr ⟨h, fun hm => hwp (msmp hm)⟩))
               have := clc hsub; have := cul (Uq' ca ∪ Uq' cb) ({p} : (Finset (Fin 13))); rw [csing] at this; omega)
         have hfp_U : ∀ c : ↑Cp', fp c ∈ U p c.1 := fun c => (msdp (hfp_mem c)).1
         have hfp_nq : ∀ c : ↑Cp', fp c ≠ q := fun c h => (msdp (hfp_mem c)).2 (h ▸ mim (mss _))
         have hfp_nv : ∀ c : ↑Cp', fp c ≠ v := fun c h => (msdp (hfp_mem c)).2 (h ▸ mis _ _)
         have hfq_U : ∀ c : ↑Cq', fq c ∈ U q c.1 := fun c => (msdp (hfq_mem c)).1
         have hfq_np : ∀ c : ↑Cq', fq c ≠ p := fun c h => (msdp (hfq_mem c)).2 (h ▸ mss _)
         have hfq_nv : ∀ c : ↑Cq', fq c ≠ v := fun c h => hv_nUq c.1 (h ▸ hfq_U c)
         obtain ⟨Nb0, a1, a2, a3, a4, a5, hm_c1, hcov_p0, hcov_q0, _, _, hmem0⟩ :=
           mk_nb_two e R hpq Cp' Cq' (fun c hc => hCpR (mme hc)) (fun c hc => hCqR (mme hc))
             (fun c hc => hpS c (mme hc)) (fun c hc => hqS c (mme hc))
             (some c1) (fun c h => by
               have hEq : c = c1 := Option.some.inj h.symm; subst hEq
               exact ⟨hc1R, hLpq, hdj_pqc1, fun hm => hc1_np (mme hm), nmer _ _⟩)
             fp hfp_inj hfp_U hfp_nq fq hfq_inj hfq_U hfq_np hdj_pq
         refine add_v_pq Nb0 z0 p hz0p hz0_U1 hpU2 a1 a2 a3 a4 a5
           (fun c hc => by
             by_cases h2 : c = c2; exact Or.inr (Or.inl ⟨h2, rfl⟩)
             exact Or.inr (Or.inr (hcov_p0 c (memr ⟨h2, hc⟩))))
           (fun c hc => by
             by_cases h1 : c = c1; exact Or.inr (Or.inr ⟨{p, q}, h1 ▸ hm_c1 c1 rfl, mim (mss _)⟩)
             exact Or.inr (Or.inr (hcov_q0 c (memr ⟨h1, hc⟩))))
           (fun z hz => by
             rcases hmem0 c1 z hz with ⟨_, rfl⟩ | ⟨hp', _⟩ | ⟨hq', _⟩
             · refine dlp fun w hw1 hw2 => ?_
               rcases mimp hw1 with rfl | hw1'
               · rcases mimp hw2 with h | h; exact hvp h; exact hvq (msmp h)
               · rw [msmp hw1'] at hw2
                 rcases mimp hw2 with h | h; exact hz0p h; exact hz0q (msmp h)
             · exact absurd (mme hp') hc1_np
             · exact absurd hq' (nmer _ _))
           (fun z hz => by
             rcases hmem0 c2 z hz with ⟨hc1', _⟩ | ⟨hp', _⟩ | ⟨hq', _⟩
             · exact absurd (Option.some.inj hc1'.symm).symm hc12
             · exact absurd hp' (nmer _ _)
             · exact absurd (mme hq') hc2_nq)
           (fun c hm => by
             rcases hmem0 c {v, z0} hm with ⟨_, hEq⟩ | ⟨hp', hEq⟩ | ⟨hq', hEq⟩
             · have hv_in : v ∈ ({p, q} : (Finset (Fin 13))) := hEq.symm ▸ mis _ _
               rcases mimp hv_in with h | h; exact hvp h; exact hvq (msmp h)
             · have hv_in : v ∈ ({p, fp ⟨c, hp'⟩} : (Finset (Fin 13))) := hEq.symm ▸ mis _ _
               rcases mimp hv_in with h | h; exact hvp h; exact hfp_nv ⟨c, hp'⟩ (msmp h).symm
             · have hv_in : v ∈ ({q, fq ⟨c, hq'⟩} : (Finset (Fin 13))) := hEq.symm ▸ mis _ _
               rcases mimp hv_in with h | h; exact hvq h; exact hfq_nv ⟨c, hq'⟩ (msmp h).symm)
           (fun c hm => by
             rcases hmem0 c {v, p} hm with ⟨_, hEq⟩ | ⟨hp', hEq⟩ | ⟨hq', hEq⟩
             · have hv_in : v ∈ ({p, q} : (Finset (Fin 13))) := hEq.symm ▸ mis _ _
               rcases mimp hv_in with h | h; exact hvp h; exact hvq (msmp h)
             · have hv_in : v ∈ ({p, fp ⟨c, hp'⟩} : (Finset (Fin 13))) := hEq.symm ▸ mis _ _
               rcases mimp hv_in with h | h; exact hvp h; exact hfp_nv ⟨c, hp'⟩ (msmp h).symm
             · have hv_in : v ∈ ({q, fq ⟨c, hq'⟩} : (Finset (Fin 13))) := hEq.symm ▸ mis _ _
               rcases mimp hv_in with h | h; exact hvq h; exact hfq_nv ⟨c, hq'⟩ (msmp h).symm)
     ·
       let bad_q : Fin 7 -> (Finset (Fin 13)) := fun c => if c = c1 then {z0} else ∅
       have hbq_ok : ∀ c ∈ Cq, 1 <= (U q c \ ((if ({p, q} : (Finset (Fin 13))) ∈ e.L then {p} else ∅) ∪ bad_q c)).card := fun c hc => by
         have h2 := hU_card2 hq2 c hc
         by_cases hc1' : c = c1
         · rw [hc1'] at h2 hc ⊢; by_cases hLpq : ({p, q} : (Finset (Fin 13))) ∈ e.L
           · by_contra h0; push_neg at h0
             have hsub : U q c1 ⊆ {p, z0} := fun w hw => by
               by_contra hn
               have hmem : w ∈ U q c1 \ ((if ({p, q} : (Finset (Fin 13))) ∈ e.L then {p} else ∅) ∪ bad_q c1) :=
                 msdr ⟨hw, fun hm => by
                   rw [if_pos hLpq] at hm; dsimp only [bad_q] at hm; rw [if_pos rfl] at hm
                   rcases mump hm with h1 | h1
                   · exact hn (msmp h1 ▸ mis _ _)
                   · exact hn (msmp h1 ▸ mim (mss _))⟩
               have := cp_r ⟨w, hmem⟩; omega
             exact hbad1 ⟨hc, hLpq, eoscl hsub (by rw [cpair hz0p.symm]; omega)⟩
           · rw [if_neg hLpq, empty_union]; dsimp only [bad_q]; rw [if_pos rfl]
             have := csdi (U q c1) {z0}
             have := clc (inter_subset_right : U q c1 ∩ {z0} ⊆ {z0}); rw [csing] at this; omega
         · dsimp only [bad_q]; rw [if_neg hc1', union_empty]
           have hle : (if ({p, q} : (Finset (Fin 13))) ∈ e.L then ({p} : (Finset (Fin 13))) else ∅).card <= 1 := by split_ifs <;> simp
           have := csdi (U q c) (if ({p, q} : (Finset (Fin 13))) ∈ e.L then {p} else ∅)
           have := clc (inter_subset_right : U q c ∩ (if ({p, q} : (Finset (Fin 13))) ∈ e.L then {p} else ∅) ⊆ _); omega
       by_cases hcb : ∃ c_bad ∈ Cp', ({p, q} : (Finset (Fin 13))) ∈ e.L /\ U p c_bad = {v, q}
       · obtain ⟨c_bad, hcb_p', hLpq, hUp_cb⟩ := hcb
         have hcb_p : c_bad ∈ Cp := mme hcb_p'
         have hcb_ne2 : c_bad ≠ c2 := (memp hcb_p').1
         have hcb_ne1 : c_bad ≠ c1 := fun h => hc1_np (h ▸ hcb_p)
         have hcb_R : c_bad ∈ R := hCpR hcb_p
         have hq_nScb : q ∉ e.S c_bad := (msdp (hUp_cb ▸ mim (mss q) : q ∈ U p c_bad)).2
         have hdj_pqcb : Disjoint ({p, q} : (Finset (Fin 13))) (e.S c_bad) := dlp fun w hw hwS => by
           rcases mimp hw with rfl | hw'; exact hpS c_bad hcb_p hwS; rw [msmp hw'] at hwS; exact hq_nScb hwS
         let Cp'' := Cp'.erase c_bad
         let Cq'' := Cq.erase c_bad
         let Up'' : Fin 7 -> (Finset (Fin 13)) := fun c => U p c \ {v, q}
         let Uq'' : Fin 7 -> (Finset (Fin 13)) := fun c => U q c \ ({p} ∪ bad_q c)
         have hUp''_ge3 : ∀ c ∈ Cp'', 3 <= (Up'' c).card := fun c hc => by
           have hne := (memp hc).1; have hc_p := mme (mme hc)
           have hu := hU_pair p c_bad c hcb_R (hCpR hc_p) hne.symm
           have hsub : U p c_bad ∪ U p c ⊆ ({v, q} : (Finset (Fin 13))) ∪ Up'' c := fun w hw => by
             by_cases hm : w ∈ ({v, q} : (Finset (Fin 13))); exact mul_ _ hm
             rcases mump hw with h | h; exact absurd (hUp_cb ▸ h) hm; exact mur_ _ (msdr ⟨h, hm⟩)
           have := clc hsub; have := cul ({v, q} : (Finset (Fin 13))) (Up'' c); have := cpair hvq; omega
         obtain ⟨fq, fp, hfq_inj, hfq_mem, hfp_inj, hfp_mem, hdj_qp⟩ :=
           hall_two_vertex_match_slack2 Cq'' Cp'' Uq'' Up''
             (fun c hc => by have h := hbq_ok c (mme hc); rw [if_pos hLpq] at h; exact h)
             (fun ca ha cb hb hne => by
               have ha_q := mme ha; have hb_q := mme hb
               have hu := hU_pair q ca cb (hCqR ha_q) (hCqR hb_q) hne
               have hsub : U q ca ∪ U q cb ⊆ (Uq'' ca ∪ Uq'' cb) ∪ ({p, z0} : (Finset (Fin 13))) := fun w hw => by
                 by_cases hm : w ∈ ({p, z0} : (Finset (Fin 13))); exact mur_ _ hm
                 have hnb : ∀ c, w ∉ ({p} : (Finset (Fin 13))) ∪ bad_q c := fun c h => by
                   rcases mump h with h1 | h1
                   · exact hm (msmp h1 ▸ mis _ _)
                   · dsimp only [bad_q] at h1; split_ifs at h1
                     · exact hm (msmp h1 ▸ mim (mss _))
                     · exact nme _ h1
                 rcases mump hw with h | h
                 · exact mul_ _ (mul_ _ (msdr ⟨h, hnb ca⟩))
                 · exact mul_ _ (mur_ _ (msdr ⟨h, hnb cb⟩))
               have := clc hsub; have := cul (Uq'' ca ∪ Uq'' cb) ({p, z0} : (Finset (Fin 13)))
               have := cpair hz0p.symm; have := clc (esub c_bad Cq); dsimp only [Cq'']; omega)
             (fun c hc => by have := hUp''_ge3 c hc; omega)
             (fun c hc => by have := hUp''_ge3 c (minp hc).2; omega)
             (fun ca ha cb hb hne => by
               have ha_p := mme (mme ha); have hb_p := mme (mme hb)
               have hu := hU_pair p ca cb (hCpR ha_p) (hCpR hb_p) hne
               have hsub : U p ca ∪ U p cb ⊆ (Up'' ca ∪ Up'' cb) ∪ ({v, q} : (Finset (Fin 13))) := fun w hw => by
                 by_cases hm : w ∈ ({v, q} : (Finset (Fin 13))); exact mur_ _ hm
                 rcases mump hw with h | h
                 · exact mul_ _ (mul_ _ (msdr ⟨h, hm⟩))
                 · exact mul_ _ (mur_ _ (msdr ⟨h, hm⟩))
               have := clc hsub; have := cul (Up'' ca ∪ Up'' cb) ({v, q} : (Finset (Fin 13))); have := cpair hvq
               have hc_er : Cp''.card = Cp.card - 2 := by rw [ceom hcb_p', hCp'_card]; omega
               omega)
         have hfp_U : ∀ c : ↑Cp'', fp c ∈ U p c.1 := fun c => (msdp (hfp_mem c)).1
         have hfp_nq : ∀ c : ↑Cp'', fp c ≠ q := fun c h => (msdp (hfp_mem c)).2 (h ▸ mim (mss _))
         have hfp_nv : ∀ c : ↑Cp'', fp c ≠ v := fun c h => (msdp (hfp_mem c)).2 (h ▸ mis _ _)
         have hfq_U : ∀ c : ↑Cq'', fq c ∈ U q c.1 := fun c => (msdp (hfq_mem c)).1
         have hfq_np : ∀ c : ↑Cq'', fq c ≠ p := fun c h => (msdp (hfq_mem c)).2 (mul_ _ (h ▸ mss _))
         obtain ⟨Nb0, a1, a2, a3, a4, a5, hm_cb, hcov_p0, hcov_q0, _, _, hmem0⟩ :=
           mk_nb_two e R hpq Cp'' Cq'' (fun c hc => hCpR (mme (mme hc))) (fun c hc => hCqR (mme hc))
             (fun c hc => hpS c (mme (mme hc))) (fun c hc => hqS c (mme hc))
             (some c_bad) (fun c h => by
               have hEq : c = c_bad := Option.some.inj h.symm; subst hEq
               exact ⟨hcb_R, hLpq, hdj_pqcb, nmer _ _, nmer _ _⟩)
             fp hfp_inj hfp_U hfp_nq fq hfq_inj hfq_U hfq_np (fun c hp' hq' => (hdj_qp c hq' hp').symm)
         refine add_v_pq Nb0 z0 p hz0p hz0_U1 hpU2 a1 a2 a3 a4 a5
           (fun c hc => by
             by_cases h2 : c = c2; exact Or.inr (Or.inl ⟨h2, rfl⟩)
             by_cases hb : c = c_bad; exact Or.inr (Or.inr ⟨{p, q}, hb ▸ hm_cb c_bad rfl, mis _ _⟩)
             exact Or.inr (Or.inr (hcov_p0 c (memr ⟨hb, memr ⟨h2, hc⟩⟩))))
           (fun c hc => by
             by_cases hb : c = c_bad; exact Or.inr (Or.inr ⟨{p, q}, hb ▸ hm_cb c_bad rfl, mim (mss _)⟩)
             exact Or.inr (Or.inr (hcov_q0 c (memr ⟨hb, hc⟩))))
           (fun z hz => by
             rcases hmem0 c1 z hz with ⟨hcb', _⟩ | ⟨hp', _⟩ | ⟨hq', rfl⟩
             · exact absurd (Option.some.inj hcb'.symm) hcb_ne1.symm
             · exact absurd (mme (mme hp')) hc1_np
             · have hc1q : c1 ∈ Cq := mme hq'
               have hfq_nv1 : fq ⟨c1, hq'⟩ ≠ v := fun h => hnotU_of_notL (by rw [pair_comm]; exact hc1q_nLvq hc1q) c1 (h ▸ hfq_U ⟨c1, hq'⟩)
               have hfq_nz0 : fq ⟨c1, hq'⟩ ≠ z0 := fun h => (msdp (hfq_mem ⟨c1, hq'⟩)).2 (mur_ _ (by dsimp only [bad_q]; rw [if_pos rfl, h]; exact mss _))
               refine dlp fun w hw1 hw2 => ?_
               rcases mimp hw1 with rfl | hw1'
               · rcases mimp hw2 with h | h; exact hvq h; exact hfq_nv1 (msmp h).symm
               · rw [msmp hw1'] at hw2
                 rcases mimp hw2 with h | h; exact hz0q h; exact hfq_nz0 (msmp h).symm)
           (fun z hz => by
             rcases hmem0 c2 z hz with ⟨hcb', _⟩ | ⟨hp', _⟩ | ⟨hq', _⟩
             · exact absurd (Option.some.inj hcb'.symm) hcb_ne2.symm
             · exact absurd (mme hp') (nmer _ _)
             · exact absurd (mme hq') hc2_nq)
           (fun c hm => by
             rcases hmem0 c {v, z0} hm with ⟨_, hEq⟩ | ⟨hp', hEq⟩ | ⟨hq', hEq⟩
             · have hv_in : v ∈ ({p, q} : (Finset (Fin 13))) := hEq.symm ▸ mis _ _
               rcases mimp hv_in with h | h; exact hvp h; exact hvq (msmp h)
             · have hv_in : v ∈ ({p, fp ⟨c, hp'⟩} : (Finset (Fin 13))) := hEq.symm ▸ mis _ _
               rcases mimp hv_in with h | h; exact hvp h; exact hfp_nv ⟨c, hp'⟩ (msmp h).symm
             · have hq_in : q ∈ ({v, z0} : (Finset (Fin 13))) := hEq ▸ mis _ _
               rcases mimp hq_in with h | h; exact hvq h.symm; exact hz0q (msmp h).symm)
           (fun c hm => by
             rcases hmem0 c {v, p} hm with ⟨_, hEq⟩ | ⟨hp', hEq⟩ | ⟨hq', hEq⟩
             · have hv_in : v ∈ ({p, q} : (Finset (Fin 13))) := hEq.symm ▸ mis _ _
               rcases mimp hv_in with h | h; exact hvp h; exact hvq (msmp h)
             · have hv_in : v ∈ ({p, fp ⟨c, hp'⟩} : (Finset (Fin 13))) := hEq.symm ▸ mis _ _
               rcases mimp hv_in with h | h; exact hvp h; exact hfp_nv ⟨c, hp'⟩ (msmp h).symm
             · have hq_in : q ∈ ({v, p} : (Finset (Fin 13))) := hEq ▸ mis _ _
               rcases mimp hq_in with h | h; exact hvq h.symm; exact hpq (msmp h).symm)
       · push_neg at hcb
         obtain ⟨Nb0, a1, a2, a3, a4, a5, hcov_p0, hcov_q0, hpq_mem, hnvp, _, _, hbdq, hdom⟩ :=
           match_xy_T_pair e R hRm2 hvp hvq hpq hdp8 hdq8 Cp' Cq (fun c hc => hCpR (mme hc)) hCqR
             (fun c hc => hp2 c (mme hc)) hq2 (by omega) hCq_sl
             (by rw [hsh_p'q]; exact cp_p (by omega)) true false (fun _ => ∅) bad_q
             (fun _ _ => by simp) (fun c _ => by dsimp only [bad_q]; split_ifs <;> simp)
             (fun _ _ => nme _) (fun c _ h => by dsimp only [bad_q] at h; split_ifs at h; exact hz0q (msmp h).symm; exact nme _ h)
             (fun _ _ => rfl) (fun c hc => by dsimp only [bad_q]; rw [if_neg (fun h => by rw [hsh_p'q] at hc; exact hc1_nsh' (h ▸ hc))])
             (fun c hc => by
               have h2 := hU_card2 hp2 c (mme hc)
               by_cases hLpq : ({p, q} : (Finset (Fin 13))) ∈ e.L
               · by_contra h0; push_neg at h0
                 have hsub : U p c ⊆ {v, q} := fun w hw => by
                   by_contra hn
                   have hm : w ∈ U p c \ (({v} : (Finset (Fin 13))) ∪ {q} ∪ ∅) := msdr ⟨hw, fun h => by
                     rw [union_empty] at h; rcases mump h with h1 | h1
                     · exact hn (msmp h1 ▸ mis _ _)
                     · exact hn (msmp h1 ▸ mim (mss _))⟩
                   have hm' : w ∈ (((e.L.filter fun z => z.card = 2 /\ p ∈ z).biUnion fun z => z.erase p) \ e.S c) \
                     ((if true = true then {v} else ∅) ∪ (if ({p, q} : (Finset (Fin 13))) ∈ e.L then {q} else ∅) ∪ ∅) := by
                     rw [if_pos rfl, if_pos hLpq]; exact hm
                   have := cp_r ⟨w, hm'⟩; omega
                 exact hcb c hc hLpq (eoscl hsub (by rw [cpair hvq]; omega))
               · rw [if_pos rfl, if_neg hLpq, union_empty, union_empty]
                 have := csdi (U p c) {v}
                 have := clc (inter_subset_right : U p c ∩ {v} ⊆ {v}); rw [csing] at this; change 1 <= (U p c \ {v}).card; omega)
             (fun c hc => by
               have h := hbq_ok c hc
               change 1 <= (U q c \ ((if false = true then {v} else ∅) ∪ (if ({p, q} : (Finset (Fin 13))) ∈ e.L then {p} else ∅) ∪ bad_q c)).card
               rw [if_neg (by simp), empty_union]; exact h)
             (Or.inl ⟨by simp, by
               have hsub : (Cq.filter fun c => (bad_q c).Nonempty) ⊆ {c1} := fun c hc => by
                 have hne := (mfp hc).2; dsimp only [bad_q] at hne
                 by_cases h : c = c1; exact h ▸ mss _; rw [if_neg h] at hne; exact absurd hne (by simp)
               have := clc hsub; rw [csing] at this; simp only [Bool.false_eq_true, ↓reduceIte]; omega⟩)
             (Or.inr (Or.inl rfl))
         refine add_v_pq Nb0 z0 p hz0p hz0_U1 hpU2 a1 a2 a3 a4 a5
           (fun c hc => by
             by_cases h2 : c = c2; exact Or.inr (Or.inl ⟨h2, rfl⟩)
             exact Or.inr (Or.inr (hcov_p0 c (memr ⟨h2, hc⟩))))
           (fun c hc => Or.inr (Or.inr (hcov_q0 c hc)))
           (fun z hz => by
             have hq_in : q ∈ z := by
               rcases hpq_mem c1 z hz with hp_in | hq_in
               · exact absurd (mme ((hdom c1 z hz).1 hp_in)) hc1_np
               · exact hq_in
             have hc1q : c1 ∈ Cq := (hdom c1 z hz).2 hq_in
             have hdj_z0 : Disjoint z {z0} := by
               have h := hbdq c1 hc1q z hz hq_in; dsimp only [bad_q] at h; rw [if_pos rfl] at h; exact h
             have hv_nz : v ∉ z := fun hvz => by
               have hzL := mfp (a1 c1 hz)
               have hEq : ({v, q} : (Finset (Fin 13))) = z := eoscl (isub hvz (ssir hq_in)) (by rw [cpair hvq, hzL.2])
               exact hc1q_nLvq hc1q (hEq ▸ hzL.1)
             refine dlp fun w hw1 hw2 => ?_
             rcases mimp hw1 with rfl | hw1'
             · exact hv_nz hw2
             · exact dl_p hdj_z0 hw2 (msmp hw1' ▸ mss _))
           (fun z hz => by
             rcases hpq_mem c2 z hz with hp_in | hq_in
             · exact absurd ((hdom c2 z hz).1 hp_in) (nmer _ _)
             · exact absurd ((hdom c2 z hz).2 hq_in) hc2_nq)
           (fun c hm => by
             rcases hpq_mem c {v, z0} hm with hp_in | hq_in
             · rcases mimp hp_in with h | h; exact hvp h.symm; exact hz0p (msmp h).symm
             · rcases mimp hq_in with h | h; exact hvq h.symm; exact hz0q (msmp h).symm)
           (hnvp rfl)
 have solve_z0_out : z0 ≠ x -> z0 ≠ y ->
     ∃ N_base : Fin 7 -> Finset (Finset (Fin 13)),
       (∀ c, N_base c ⊆ e.L.filter fun z => z.card = 2) /\
       (∀ c, ∀ e₁ ∈ N_base c, ∀ e₂ ∈ N_base c, e₁ ≠ e₂ -> Disjoint e₁ e₂) /\
       (∀ c, ∀ z ∈ N_base c, Disjoint z (e.S c)) /\
       (∀ c₁ c₂, c₁ ≠ c₂ -> Disjoint (N_base c₁) (N_base c₂)) /\
       (∀ c, c ∉ R -> N_base c = ∅) /\
       (∀ c ∈ R, ∀ w ∈ A c, ∃ z ∈ N_base c, w ∈ z) := fun hz0x hz0y => by
   by_cases hA1x : c2 ∈ Cx /\ x ∈ U v c2
   · exact solve_A1 x y hvx hvy hxy Cx Cy (Or.inl ⟨rfl, rfl, rfl, rfl⟩) hz0x hz0y hA1x.1 hA1x.2
   by_cases hA1y : c2 ∈ Cy /\ y ∈ U v c2
   · exact solve_A1 y x hvy hvx hxy.symm Cy Cx (Or.inr ⟨rfl, rfl, rfl, rfl⟩) hz0y hz0x hA1y.1 hA1y.2
   have hc1x_nL : c1 ∈ Cx -> ({v, x} : (Finset (Fin 13))) ∉ e.L := fun hc1x hL => by
     have hm : x ∈ U v c1 := hU_of_L hL (hxS c1 hc1x) hvx
     rw [hz0_eq, mem_singleton] at hm; exact hz0x hm.symm
   have hc1y_nL : c1 ∈ Cy -> ({v, y} : (Finset (Fin 13))) ∉ e.L := fun hc1y hL => by
     have hm : y ∈ U v c1 := hU_of_L hL (hyS c1 hc1y) hvy
     rw [hz0_eq, mem_singleton] at hm; exact hz0y hm.symm
   have hc2x_nL : c2 ∈ Cx -> ({v, x} : (Finset (Fin 13))) ∉ e.L := fun hc2x hL =>
     hA1x ⟨hc2x, hU_of_L hL (hxS c2 hc2x) hvx⟩
   have hc2y_nL : c2 ∈ Cy -> ({v, y} : (Finset (Fin 13))) ∉ e.L := fun hc2y hL =>
     hA1y ⟨hc2y, hU_of_L hL (hyS c2 hc2y) hvy⟩
   let W2 : (Finset (Fin 13)) := ((U v c2).erase z0) \ {x, y}
   by_cases hW2 : W2 = ∅
   ·
     have hsub2 : (U v c2).erase z0 ⊆ {x, y} := fun w hw => by
       by_contra hn; exact nme w (hW2 ▸ msdr ⟨hw, hn⟩)
     have heq2 : (U v c2).erase z0 = {x, y} := eoscl hsub2 (by rw [cpair hxy]; omega)
     have hxU2 : x ∈ U v c2 := mme (heq2 ▸ mis x {y})
     have hyU2 : y ∈ U v c2 := mme (heq2 ▸ mim (mss y))
     have hLvx : ({v, x} : (Finset (Fin 13))) ∈ e.L := (edge_of_N2 e.L e.hlin (msdp hxU2).1).1
     have hLvy : ({v, y} : (Finset (Fin 13))) ∈ e.L := (edge_of_N2 e.L e.hlin (msdp hyU2).1).1
     have hc1_nx : c1 ∉ Cx := fun h => hc1x_nL h hLvx
     have hc1_ny : c1 ∉ Cy := fun h => hc1y_nL h hLvy
     have hc2_nx : c2 ∉ Cx := fun h => hc2x_nL h hLvx
     have hc2_ny : c2 ∉ Cy := fun h => hc2y_nL h hLvy
     by_cases hcb : ∃ c_bad ∈ Cx, ({x, y} : (Finset (Fin 13))) ∈ e.L /\ U x c_bad = {v, y}
     · obtain ⟨c_bad, hcb_x, hLxy, hUx_cb⟩ := hcb
       have hcb_R : c_bad ∈ R := hCxR hcb_x
       have hcb_ne1 : c_bad ≠ c1 := fun h => hc1_nx (h ▸ hcb_x)
       have hcb_ne2 : c_bad ≠ c2 := fun h => hc2_nx (h ▸ hcb_x)
       have hy_nScb : y ∉ e.S c_bad := (msdp (hUx_cb ▸ mim (mss y) : y ∈ U x c_bad)).2
       have hdj_xycb : Disjoint ({x, y} : (Finset (Fin 13))) (e.S c_bad) := dlp fun w hw hwS => by
         rcases mimp hw with rfl | hw'; exact hxS c_bad hcb_x hwS; rw [msmp hw'] at hwS; exact hy_nScb hwS
       let Cx' := Cx.erase c_bad
       let Cy' := Cy.erase c_bad
       let Ux' : Fin 7 -> (Finset (Fin 13)) := fun c => U x c \ {v, y}
       let Uy' : Fin 7 -> (Finset (Fin 13)) := fun c => U y c \ {x}
       have hUx'_ge2 : ∀ c ∈ Cx', 2 <= (Ux' c).card := fun c hc => by
         have hne := (memp hc).1; have hcx := mme hc
         have hu := hU_pair x c_bad c hcb_R (hCxR hcx) hne.symm
         have hsub : U x c_bad ∪ U x c ⊆ ({v, y} : (Finset (Fin 13))) ∪ Ux' c := fun w hw => by
           by_cases hm : w ∈ ({v, y} : (Finset (Fin 13))); exact mul_ _ hm
           rcases mump hw with h | h; exact absurd (hUx_cb ▸ h) hm; exact mur_ _ (msdr ⟨h, hm⟩)
         have := clc hsub; have := cul ({v, y} : (Finset (Fin 13))) (Ux' c); have := cpair hvy; omega
       obtain ⟨fx, fy, hfx_inj, hfx_mem, hfy_inj, hfy_mem, hdj_xy⟩ :=
         hall_two_general Cx' Cy' Ux' Uy'
           (fun c hc => by have := hUx'_ge2 c hc; omega)
           (fun ca ha cb hb hne => by
             have hu := hU_pair x ca cb (hCxR (mme ha)) (hCxR (mme hb)) hne
             have hsub : U x ca ∪ U x cb ⊆ (Ux' ca ∪ Ux' cb) ∪ ({v, y} : (Finset (Fin 13))) := fun w hw => by
               by_cases hm : w ∈ ({v, y} : (Finset (Fin 13))); exact mur_ _ hm
               rcases mump hw with h | h
               · exact mul_ _ (mul_ _ (msdr ⟨h, hm⟩))
               · exact mul_ _ (mur_ _ (msdr ⟨h, hm⟩))
             have := clc hsub; have := cul (Ux' ca ∪ Ux' cb) ({v, y} : (Finset (Fin 13))); have := cpair hvy
             have hc_er : Cx'.card = Cx.card - 1 := ceom hcb_x; omega)
           (fun c hc => by
             have h2 := hU_card2 hy2 c (mme hc)
             have := csdi (U y c) {x}
             have := clc (inter_subset_right : U y c ∩ {x} ⊆ {x}); rw [csing] at this; dsimp only [Uy']; omega)
           (fun ca ha cb hb hne => by
             have hu := hU_pair y ca cb (hCyR (mme ha)) (hCyR (mme hb)) hne
             have hsub : U y ca ∪ U y cb ⊆ (Uy' ca ∪ Uy' cb) ∪ ({x} : (Finset (Fin 13))) := fun w hw => by
               by_cases hm : w ∈ ({x} : (Finset (Fin 13))); exact mur_ _ hm
               rcases mump hw with h | h
               · exact mul_ _ (mul_ _ (msdr ⟨h, hm⟩))
               · exact mul_ _ (mur_ _ (msdr ⟨h, hm⟩))
             have := clc hsub; have := cul (Uy' ca ∪ Uy' cb) ({x} : (Finset (Fin 13))); rw [csing] at this
             have := clc (esub c_bad Cy); dsimp only [Cy']; omega)
           (fun c hc ⟨_, h1⟩ => by have := hUx'_ge2 c (minp hc).1; omega)
       have hfx_U : ∀ c : ↑Cx', fx c ∈ U x c.1 := fun c => (msdp (hfx_mem c)).1
       have hfx_ny : ∀ c : ↑Cx', fx c ≠ y := fun c h => (msdp (hfx_mem c)).2 (h ▸ mim (mss _))
       have hfx_nv : ∀ c : ↑Cx', fx c ≠ v := fun c h => (msdp (hfx_mem c)).2 (h ▸ mis _ _)
       have hfy_U : ∀ c : ↑Cy', fy c ∈ U y c.1 := fun c => (msdp (hfy_mem c)).1
       have hfy_nx : ∀ c : ↑Cy', fy c ≠ x := fun c h => (msdp (hfy_mem c)).2 (h ▸ mss _)
       obtain ⟨Nb0, a1, a2, a3, a4, a5, hm_cb, hcov_x0, hcov_y0, _, _, hmem0⟩ :=
         mk_nb_two e R hxy Cx' Cy' (fun c hc => hCxR (mme hc)) (fun c hc => hCyR (mme hc))
           (fun c hc => hxS c (mme hc)) (fun c hc => hyS c (mme hc))
           (some c_bad) (fun c h => by
             have hEq : c = c_bad := Option.some.inj h.symm; subst hEq
             exact ⟨hcb_R, hLxy, hdj_xycb, nmer _ _, nmer _ _⟩)
           fx hfx_inj hfx_U hfx_ny fy hfy_inj hfy_U hfy_nx hdj_xy
       refine add_v_pair Nb0 z0 x hz0x hz0_U1 hxU2 a1 a2 a3 a4 a5
         (fun c hc => by
           by_cases hb : c = c_bad; exact Or.inr (Or.inr ⟨{x, y}, hb ▸ hm_cb c_bad rfl, mis _ _⟩)
           exact Or.inr (Or.inr (hcov_x0 c (memr ⟨hb, hc⟩))))
         (fun c hc => by
           by_cases hb : c = c_bad; exact Or.inr (Or.inr ⟨{x, y}, hb ▸ hm_cb c_bad rfl, mim (mss _)⟩)
           exact Or.inr (Or.inr (hcov_y0 c (memr ⟨hb, hc⟩))))
         (fun z hz => by
           rcases hmem0 c1 z hz with ⟨hcb', _⟩ | ⟨hx', _⟩ | ⟨hy', _⟩
           · exact absurd (Option.some.inj hcb'.symm) hcb_ne1.symm
           · exact absurd (mme hx') hc1_nx
           · exact absurd (mme hy') hc1_ny)
         (fun z hz => by
           rcases hmem0 c2 z hz with ⟨hcb', _⟩ | ⟨hx', _⟩ | ⟨hy', _⟩
           · exact absurd (Option.some.inj hcb'.symm) hcb_ne2.symm
           · exact absurd (mme hx') hc2_nx
           · exact absurd (mme hy') hc2_ny)
         (fun c hm => by
           rcases hmem0 c {v, z0} hm with ⟨_, hEq⟩ | ⟨hx', hEq⟩ | ⟨hy', hEq⟩
           · have hv_in : v ∈ ({x, y} : (Finset (Fin 13))) := hEq.symm ▸ mis _ _
             rcases mimp hv_in with h | h; exact hvx h; exact hvy (msmp h)
           · have hx_in : x ∈ ({v, z0} : (Finset (Fin 13))) := hEq ▸ mis _ _
             rcases mimp hx_in with h | h; exact hvx h.symm; exact hz0x (msmp h).symm
           · have hy_in : y ∈ ({v, z0} : (Finset (Fin 13))) := hEq ▸ mis _ _
             rcases mimp hy_in with h | h; exact hvy h.symm; exact hz0y (msmp h).symm)
         (fun c hm => by
           rcases hmem0 c {v, x} hm with ⟨_, hEq⟩ | ⟨hx', hEq⟩ | ⟨hy', hEq⟩
           · have hv_in : v ∈ ({x, y} : (Finset (Fin 13))) := hEq.symm ▸ mis _ _
             rcases mimp hv_in with h | h; exact hvx h; exact hvy (msmp h)
           · have hv_in : v ∈ ({x, fx ⟨c, hx'⟩} : (Finset (Fin 13))) := hEq.symm ▸ mis _ _
             rcases mimp hv_in with h | h; exact hvx h; exact hfx_nv ⟨c, hx'⟩ (msmp h).symm
           · have hy_in : y ∈ ({v, x} : (Finset (Fin 13))) := hEq ▸ mis _ _
             rcases mimp hy_in with h | h; exact hvy h.symm; exact hxy (msmp h).symm)
     · push_neg at hcb
       obtain ⟨Nb0, a1, a2, a3, a4, a5, hcov_x0, hcov_y0, hxy_mem, hnvx, _, _, _, hdom⟩ :=
         match_xy_T_pair e R hRm2 hvx hvy hxy hdx8 hdy8 Cx Cy hCxR hCyR hx2 hy2 hCx_sl hCy_sl hsh1
           true false (fun _ => ∅) (fun _ => ∅)
           (fun _ _ => by simp) (fun _ _ => by simp) (fun _ _ => nme _) (fun _ _ => nme _)
           (fun _ _ => rfl) (fun _ _ => rfl)
           (fun c hc => by
             have h2 := hU_card2 hx2 c hc
             by_cases hLxy : ({x, y} : (Finset (Fin 13))) ∈ e.L
             · by_contra h0; push_neg at h0
               have hsub : U x c ⊆ {v, y} := fun w hw => by
                 by_contra hn
                 have hm' : w ∈ (((e.L.filter fun z => z.card = 2 /\ x ∈ z).biUnion fun z => z.erase x) \ e.S c) \
                   ((if true = true then {v} else ∅) ∪ (if ({x, y} : (Finset (Fin 13))) ∈ e.L then {y} else ∅) ∪ ∅) := by
                   rw [if_pos rfl, if_pos hLxy, union_empty]
                   exact msdr ⟨hw, fun h => by
                     rcases mump h with h1 | h1
                     · exact hn (msmp h1 ▸ mis _ _)
                     · exact hn (msmp h1 ▸ mim (mss _))⟩
                 have := cp_r ⟨w, hm'⟩; omega
               exact hcb c hc hLxy (eoscl hsub (by rw [cpair hvy]; omega))
             · rw [if_pos rfl, if_neg hLxy, union_empty, union_empty]
               have := csdi (U x c) {v}
               have := clc (inter_subset_right : U x c ∩ {v} ⊆ {v}); rw [csing] at this; change 1 <= (U x c \ {v}).card; omega)
           (fun c hc => by
             have h2 := hU_card2 hy2 c hc
             change 1 <= (U y c \ ((if false = true then {v} else ∅) ∪ (if ({x, y} : (Finset (Fin 13))) ∈ e.L then {x} else ∅) ∪ ∅)).card
             rw [if_neg (by simp), empty_union, union_empty]
             have hle : (if ({x, y} : (Finset (Fin 13))) ∈ e.L then ({x} : (Finset (Fin 13))) else ∅).card <= 1 := by split_ifs <;> simp
             have := csdi (U y c) (if ({x, y} : (Finset (Fin 13))) ∈ e.L then {x} else ∅)
             have := clc (inter_subset_right : U y c ∩ (if ({x, y} : (Finset (Fin 13))) ∈ e.L then {x} else ∅) ⊆ _); omega)
           (Or.inl ⟨by simp, by simp⟩) (Or.inr (Or.inl rfl))
       refine add_v_pair Nb0 z0 x hz0x hz0_U1 hxU2 a1 a2 a3 a4 a5
         (fun c hc => Or.inr (Or.inr (hcov_x0 c hc))) (fun c hc => Or.inr (Or.inr (hcov_y0 c hc)))
         (fun z hz => by rcases hxy_mem c1 z hz with h | h; exact absurd ((hdom c1 z hz).1 h) hc1_nx; exact absurd ((hdom c1 z hz).2 h) hc1_ny)
         (fun z hz => by rcases hxy_mem c2 z hz with h | h; exact absurd ((hdom c2 z hz).1 h) hc2_nx; exact absurd ((hdom c2 z hz).2 h) hc2_ny)
         (fun c hm => by
           rcases hxy_mem c {v, z0} hm with h | h
           · rcases mimp h with h1 | h1; exact hvx h1.symm; exact hz0x (msmp h1).symm
           · rcases mimp h with h1 | h1; exact hvy h1.symm; exact hz0y (msmp h1).symm)
         (hnvx rfl)
   ·
     have hW2_ne : W2.Nonempty := nonempty_iff_ne_empty.mpr hW2
     have hz2_pick : ∃ z2 ∈ W2,
         (c2 ∈ Cx /\ ({x, y} : (Finset (Fin 13))) ∈ e.L /\ U x c2 = {y, z2} -> W2.card = 1) /\
         (c2 ∈ Cy /\ ({x, y} : (Finset (Fin 13))) ∈ e.L /\ U y c2 = {x, z2} -> W2.card = 1) := by
       by_cases h1 : W2.card = 1
       · obtain ⟨z2, hz2⟩ := hW2_ne; exact ⟨z2, hz2, fun _ => h1, fun _ => h1⟩
       · have hge2 : 2 <= W2.card := by have := cp_r hW2_ne; omega
         by_cases hbx : ∃ w, c2 ∈ Cx /\ ({x, y} : (Finset (Fin 13))) ∈ e.L /\ U x c2 = {y, w}
         · obtain ⟨w, hc2x, _, hUeq⟩ := hbx
           have hc2_ny : c2 ∉ Cy := fun h => hc2_nsh (minr ⟨hc2x, h⟩)
           obtain ⟨z2, hz2⟩ := cp_p (by
             by_cases hm : w ∈ W2; rw [ceom hm]; omega; rw [eenm hm]; omega : 0 < (W2.erase w).card)
           refine ⟨z2, mme hz2, fun ⟨_, _, hEq⟩ => ?_, fun ⟨hc2y, _, _⟩ => absurd hc2y hc2_ny⟩
           have hw_in : z2 ∈ ({y, w} : (Finset (Fin 13))) := hUeq ▸ (hEq ▸ mim (mss z2))
           rcases mimp hw_in with h | h
           · exact absurd (h.symm ▸ mim (mss y)) (msdp (mme hz2)).2
           · exact absurd (msmp h) (memp hz2).1
         · by_cases hby : ∃ w, c2 ∈ Cy /\ ({x, y} : (Finset (Fin 13))) ∈ e.L /\ U y c2 = {x, w}
           · obtain ⟨w, hc2y, _, hUeq⟩ := hby
             have hc2_nx : c2 ∉ Cx := fun h => hc2_nsh (minr ⟨h, hc2y⟩)
             obtain ⟨z2, hz2⟩ := cp_p (by
               by_cases hm : w ∈ W2; rw [ceom hm]; omega; rw [eenm hm]; omega : 0 < (W2.erase w).card)
             refine ⟨z2, mme hz2, fun ⟨hc2x, _, _⟩ => absurd hc2x hc2_nx, fun ⟨_, _, hEq⟩ => ?_⟩
             have hw_in : z2 ∈ ({x, w} : (Finset (Fin 13))) := hUeq ▸ (hEq ▸ mim (mss z2))
             rcases mimp hw_in with h | h
             · exact absurd (h.symm ▸ mis x {y}) (msdp (mme hz2)).2
             · exact absurd (msmp h) (memp hz2).1
           · obtain ⟨z2, hz2⟩ := hW2_ne
             exact ⟨z2, hz2, fun h => absurd ⟨z2, h⟩ hbx, fun h => absurd ⟨z2, h⟩ hby⟩
     obtain ⟨z2, hz2_W2, hz2_bx, hz2_by⟩ := hz2_pick
     have hz2_nz0 : z2 ≠ z0 := (memp (msdp hz2_W2).1).1
     have hz2_U2 : z2 ∈ U v c2 := mme (msdp hz2_W2).1
     have hz2_nx : z2 ≠ x := fun h => (msdp hz2_W2).2 (h ▸ mis _ _)
     have hz2_ny : z2 ≠ y := fun h => (msdp hz2_W2).2 (h ▸ mim (mss _))
     have solve_A3b_peel_c1 : ∀ (p q : Fin 13) (hvp : v ≠ p) (hvq : v ≠ q) (hpq : p ≠ q)
         (Cp Cq : Finset (Fin 7))
         (hCeq : (p = x /\ q = y /\ Cp = Cx /\ Cq = Cy) \/ (p = y /\ q = x /\ Cp = Cy /\ Cq = Cx)),
         c1 ∈ Cp -> ({p, q} : (Finset (Fin 13))) ∈ e.L -> U p c1 = {q, z0} ->
         ∃ N_base : Fin 7 -> Finset (Finset (Fin 13)),
           (∀ c, N_base c ⊆ e.L.filter fun z => z.card = 2) /\
           (∀ c, ∀ e₁ ∈ N_base c, ∀ e₂ ∈ N_base c, e₁ ≠ e₂ -> Disjoint e₁ e₂) /\
           (∀ c, ∀ z ∈ N_base c, Disjoint z (e.S c)) /\
           (∀ c₁ c₂, c₁ ≠ c₂ -> Disjoint (N_base c₁) (N_base c₂)) /\
           (∀ c, c ∉ R -> N_base c = ∅) /\
           (∀ c ∈ R, ∀ w ∈ A c, ∃ z ∈ N_base c, w ∈ z) :=
       fun p q hvp hvq hpq Cp Cq hCeq hc1p hLpq hUp1 => by
         have hCpR : Cp ⊆ R := by rcases hCeq with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩; exact hCxR; exact hCyR
         have hCqR : Cq ⊆ R := by rcases hCeq with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩; exact hCyR; exact hCxR
         have hpS : ∀ c ∈ Cp, p ∉ e.S c := by rcases hCeq with ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩; exact hxS; exact hyS
         have hqS : ∀ c ∈ Cq, q ∉ e.S c := by rcases hCeq with ⟨_, rfl, _, rfl⟩ | ⟨_, rfl, _, rfl⟩; exact hyS; exact hxS
         have hp2 : ∀ c ∈ Cp, 2 <= e.avail p c := by rcases hCeq with ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩; exact hx2; exact hy2
         have hq2 : ∀ c ∈ Cq, 2 <= e.avail q c := by rcases hCeq with ⟨_, rfl, _, rfl⟩ | ⟨_, rfl, _, rfl⟩; exact hy2; exact hx2
         have hCp_sl : Cp.card + 2 <= e.d2 p - 4 := by rcases hCeq with ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩; exact hCx_sl; exact hCy_sl
         have hCq_sl : Cq.card + 2 <= e.d2 q - 4 := by rcases hCeq with ⟨_, rfl, _, rfl⟩ | ⟨_, rfl, _, rfl⟩; exact hCy_sl; exact hCx_sl
         have hsh_pq : 2 <= (Cp ∩ Cq).card := by rcases hCeq with ⟨_, _, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩; exact hsh2; rw [inter_comm]; exact hsh2
         have hc1_nsh' : c1 ∉ Cp ∩ Cq := by rcases hCeq with ⟨_, _, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩; exact hc1_nsh; rw [inter_comm]; exact hc1_nsh
         have hc2_nsh' : c2 ∉ Cp ∩ Cq := by rcases hCeq with ⟨_, _, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩; exact hc2_nsh; rw [inter_comm]; exact hc2_nsh
         have hz0p : z0 ≠ p := by rcases hCeq with ⟨rfl, _, _, _⟩ | ⟨rfl, _, _, _⟩; exact hz0x; exact hz0y
         have hz0q : z0 ≠ q := by rcases hCeq with ⟨_, rfl, _, _⟩ | ⟨_, rfl, _, _⟩; exact hz0y; exact hz0x
         have hz2p : z2 ≠ p := by rcases hCeq with ⟨rfl, _, _, _⟩ | ⟨rfl, _, _, _⟩; exact hz2_nx; exact hz2_ny
         have hz2q : z2 ≠ q := by rcases hCeq with ⟨_, rfl, _, _⟩ | ⟨_, rfl, _, _⟩; exact hz2_ny; exact hz2_nx
         have hnLvp : ({v, p} : (Finset (Fin 13))) ∉ e.L := by
           rcases hCeq with ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩; exact hc1x_nL hc1p; exact hc1y_nL hc1p
         have hc2q_nLvq : c2 ∈ Cq -> ({v, q} : (Finset (Fin 13))) ∉ e.L := by
           rcases hCeq with ⟨_, rfl, _, rfl⟩ | ⟨_, rfl, _, rfl⟩; exact hc2y_nL; exact hc2x_nL
         have hz2_bq : c2 ∈ Cq -> U q c2 = {p, z2} -> W2.card = 1 := fun hc2q hEq => by
           rcases hCeq with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
           · exact hz2_by ⟨hc2q, hLpq, hEq⟩
           · exact hz2_bx ⟨hc2q, by rw [pair_comm]; exact hLpq, hEq⟩
         have hc1_nq : c1 ∉ Cq := fun h => hc1_nsh' (minr ⟨hc1p, h⟩)
         have hCp_ge3 : 3 <= Cp.card := by
           have := clc (isub hc1p (inter_subset_left : Cp ∩ Cq ⊆ Cp)); rw [cinm hc1_nsh'] at this; omega
         have hdp9 : 9 <= e.d2 p := by omega
         have hq_nSc1 : q ∉ e.S c1 := (msdp (hUp1 ▸ mis q {z0} : q ∈ U p c1)).2
         have hdj_pqc1 : Disjoint ({p, q} : (Finset (Fin 13))) (e.S c1) := dlp fun w hw hwS => by
           rcases mimp hw with rfl | hw'; exact hpS c1 hc1p hwS; rw [msmp hw'] at hwS; exact hq_nSc1 hwS
         let Cp' := Cp.erase c1
         have hCp'_card : Cp'.card = Cp.card - 1 := ceom hc1p
         have hUp_ge3 : ∀ c ∈ Cp', 3 <= (U p c \ {q}).card := fun c hc => by
           have hu := hU_pair p c1 c hc1R (hCpR (mme hc)) (memp hc).1.symm
           have hsub : U p c1 ∪ U p c ⊆ insert q (insert z0 (U p c \ {q})) := fun w hw => by
             by_cases hwq : w = q; exact hwq ▸ mis _ _
             by_cases hwz : w = z0; exact mim (hwz ▸ mis _ _)
             rcases mump hw with h | h
             · rw [hUp1] at h; rcases mimp h with h1 | h1; exact absurd h1 hwq; exact absurd (msmp h1) hwz
             · exact mim (mim (msdr ⟨h, fun hm => hwq (msmp hm)⟩))
           have := clc hsub; have := cil q (insert z0 (U p c \ {q})); have := cil z0 (U p c \ {q}); omega
         let bad2 : Fin 7 -> (Finset (Fin 13)) := fun c => if c = c2 then {z2} else ∅
         let Up' : Fin 7 -> (Finset (Fin 13)) := fun c => U p c \ ({q} ∪ bad2 c)
         let Uq' : Fin 7 -> (Finset (Fin 13)) := fun c => U q c \ ({p} ∪ bad2 c)
         have hUp'_ge2 : ∀ c ∈ Cp', 2 <= (Up' c).card := fun c hc => by
           have h3 := hUp_ge3 c hc
           have hsub : U p c \ {q} ⊆ Up' c ∪ bad2 c := fun w hw => by
             by_cases hm : w ∈ bad2 c; exact mur_ _ hm
             exact mul_ _ (msdr ⟨(msdp hw).1, fun h => by
               rcases mump h with h1 | h1; exact (msdp hw).2 h1; exact hm h1⟩)
           have := clc hsub; have := cul (Up' c) (bad2 c)
           have hbc : (bad2 c).card <= 1 := by dsimp only [bad2]; split_ifs <;> simp
           omega
         have hmatch : ∃ (fp : ↑Cp' -> Fin 13) (fq : ↑Cq -> Fin 13),
             Function.Injective fp /\ (∀ c, fp c ∈ Up' c.1) /\
             Function.Injective fq /\ (∀ c, fq c ∈ Uq' c.1) /\
             ∀ (c : Fin 7) (hp' : c ∈ Cp') (hq' : c ∈ Cq), fp ⟨c, hp'⟩ ≠ fq ⟨c, hq'⟩ := by
           by_cases hc2q : c2 ∈ Cq
           · have hc2_np : c2 ∉ Cp' := fun h => hc2_nsh' (minr ⟨mme h, hc2q⟩)
             have hnLvq : ({v, q} : (Finset (Fin 13))) ∉ e.L := hc2q_nLvq hc2q
             have hW2_ge2 : 2 <= W2.card := by
               have hp_nU2 : p ∉ U v c2 := hnotU_of_notL hnLvp c2
               have hq_nU2 : q ∉ U v c2 := hnotU_of_notL hnLvq c2
               have hsub : (U v c2).erase z0 ⊆ W2 := fun w hw => msdr ⟨hw, fun hm => by
                 have hw' : w ∈ U v c2 := mme hw
                 rcases hCeq with ⟨rfl, rfl, _, _⟩ | ⟨rfl, rfl, _, _⟩
                 · rcases mimp hm with h | h; exact hp_nU2 (h ▸ hw'); exact hq_nU2 (msmp h ▸ hw')
                 · rcases mimp hm with h | h; exact hq_nU2 (h ▸ hw'); exact hp_nU2 (msmp h ▸ hw')⟩
               have := clc hsub; omega
             obtain ⟨fq, fp, h1, h2, h3, h4, h5⟩ := hall_two_vertex_match_slack2 Cq Cp' Uq' Up'
               (fun c hc => by
                 have h2 := hU_card2 hq2 c hc
                 by_cases h2c : c = c2
                 · rw [h2c] at h2 ⊢; by_contra h0; push_neg at h0
                   have hsub : U q c2 ⊆ {p, z2} := fun w hw => by
                     by_contra hn
                     have hm : w ∈ Uq' c2 := msdr ⟨hw, fun h => by
                       rcases mump h with h1 | h1
                       · exact hn (msmp h1 ▸ mis _ _)
                       · dsimp only [bad2] at h1; rw [if_pos rfl] at h1; exact hn (msmp h1 ▸ mim (mss _))⟩
                     have := cp_r ⟨w, hm⟩; omega
                   have := hz2_bq hc2q (eoscl hsub (by rw [cpair hz2p.symm]; omega)); omega
                 · dsimp only [Uq', bad2]; rw [if_neg h2c, union_empty]
                   have := csdi (U q c) {p}
                   have := clc (inter_subset_right : U q c ∩ {p} ⊆ {p}); rw [csing] at this; omega)
               (fun ca ha cb hb hne => by
                 have hu := hU_pair q ca cb (hCqR ha) (hCqR hb) hne
                 have hsub : U q ca ∪ U q cb ⊆ (Uq' ca ∪ Uq' cb) ∪ ({p, z2} : (Finset (Fin 13))) := fun w hw => by
                   by_cases hm : w ∈ ({p, z2} : (Finset (Fin 13))); exact mur_ _ hm
                   have hnb : ∀ c, w ∉ ({p} : (Finset (Fin 13))) ∪ bad2 c := fun c h => by
                     rcases mump h with h1 | h1; exact hm (msmp h1 ▸ mis _ _)
                     dsimp only [bad2] at h1; split_ifs at h1
                     · exact hm (msmp h1 ▸ mim (mss _))
                     · exact nme _ h1
                   rcases mump hw with h | h
                   · exact mul_ _ (mul_ _ (msdr ⟨h, hnb ca⟩))
                   · exact mul_ _ (mur_ _ (msdr ⟨h, hnb cb⟩))
                 have := clc hsub; have := cul (Uq' ca ∪ Uq' cb) ({p, z2} : (Finset (Fin 13))); have := cpair hz2p.symm; omega)
               (fun c hc => by have := hUp'_ge2 c hc; omega)
               (fun c hc => hUp'_ge2 c (minp hc).2)
               (fun ca ha cb hb hne => by
                 have hu := hU_pair p ca cb (hCpR (mme ha)) (hCpR (mme hb)) hne
                 have hca_ne : ca ≠ c2 := fun h => hc2_np (h ▸ ha)
                 have hcb_ne : cb ≠ c2 := fun h => hc2_np (h ▸ hb)
                 have hsub : U p ca ∪ U p cb ⊆ (Up' ca ∪ Up' cb) ∪ ({q} : (Finset (Fin 13))) := fun w hw => by
                   by_cases hwq : w = q; exact mur_ _ (hwq ▸ mss _)
                   rcases mump hw with h | h
                   · exact mul_ _ (mul_ _ (by dsimp only [Up', bad2]; rw [if_neg hca_ne, union_empty]; exact msdr ⟨h, fun hm => hwq (msmp hm)⟩))
                   · exact mul_ _ (mur_ _ (by dsimp only [Up', bad2]; rw [if_neg hcb_ne, union_empty]; exact msdr ⟨h, fun hm => hwq (msmp hm)⟩))
                 have := clc hsub; have := cul (Up' ca ∪ Up' cb) ({q} : (Finset (Fin 13))); rw [csing] at this; omega)
             exact ⟨fp, fq, h3, h4, h1, h2, fun c hp' hq' => (h5 c hq' hp').symm⟩
           · exact hall_two_general Cp' Cq Up' Uq'
               (fun c hc => by have := hUp'_ge2 c hc; omega)
               (fun ca ha cb hb hne => by
                 have hu := hU_pair p ca cb (hCpR (mme ha)) (hCpR (mme hb)) hne
                 have hsub : U p ca ∪ U p cb ⊆ (Up' ca ∪ Up' cb) ∪ ({q, z2} : (Finset (Fin 13))) := fun w hw => by
                   by_cases hm : w ∈ ({q, z2} : (Finset (Fin 13))); exact mur_ _ hm
                   have hnb : ∀ c, w ∉ ({q} : (Finset (Fin 13))) ∪ bad2 c := fun c h => by
                     rcases mump h with h1 | h1; exact hm (msmp h1 ▸ mis _ _)
                     dsimp only [bad2] at h1; split_ifs at h1
                     · exact hm (msmp h1 ▸ mim (mss _))
                     · exact nme _ h1
                   rcases mump hw with h | h
                   · exact mul_ _ (mul_ _ (msdr ⟨h, hnb ca⟩))
                   · exact mul_ _ (mur_ _ (msdr ⟨h, hnb cb⟩))
                 have := clc hsub; have := cul (Up' ca ∪ Up' cb) ({q, z2} : (Finset (Fin 13))); have := cpair hz2q.symm; omega)
               (fun c hc => by
                 have h2 := hU_card2 hq2 c hc
                 have hne2 : c ≠ c2 := fun h => hc2q (h ▸ hc)
                 dsimp only [Uq', bad2]; rw [if_neg hne2, union_empty]
                 have := csdi (U q c) {p}
                 have := clc (inter_subset_right : U q c ∩ {p} ⊆ {p}); rw [csing] at this; omega)
               (fun ca ha cb hb hne => by
                 have hu := hU_pair q ca cb (hCqR ha) (hCqR hb) hne
                 have hna : ca ≠ c2 := fun h => hc2q (h ▸ ha); have hnb : cb ≠ c2 := fun h => hc2q (h ▸ hb)
                 have hsub : U q ca ∪ U q cb ⊆ (Uq' ca ∪ Uq' cb) ∪ ({p} : (Finset (Fin 13))) := fun w hw => by
                   by_cases hwp : w = p; exact mur_ _ (hwp ▸ mss _)
                   rcases mump hw with h | h
                   · exact mul_ _ (mul_ _ (by dsimp only [Uq', bad2]; rw [if_neg hna, union_empty]; exact msdr ⟨h, fun hm => hwp (msmp hm)⟩))
                   · exact mul_ _ (mur_ _ (by dsimp only [Uq', bad2]; rw [if_neg hnb, union_empty]; exact msdr ⟨h, fun hm => hwp (msmp hm)⟩))
                 have := clc hsub; have := cul (Uq' ca ∪ Uq' cb) ({p} : (Finset (Fin 13))); rw [csing] at this; omega)
               (fun c hc ⟨_, h1⟩ => by have := hUp'_ge2 c (minp hc).1; omega)
         obtain ⟨fp, fq, hfp_inj, hfp_mem, hfq_inj, hfq_mem, hdj_pq⟩ := hmatch
         have hfp_U : ∀ c : ↑Cp', fp c ∈ U p c.1 := fun c => (msdp (hfp_mem c)).1
         have hfp_nq : ∀ c : ↑Cp', fp c ≠ q := fun c h => (msdp (hfp_mem c)).2 (mul_ _ (h ▸ mss _))
         have hfq_U : ∀ c : ↑Cq, fq c ∈ U q c.1 := fun c => (msdp (hfq_mem c)).1
         have hfq_np : ∀ c : ↑Cq, fq c ≠ p := fun c h => (msdp (hfq_mem c)).2 (mul_ _ (h ▸ mss _))
         obtain ⟨Nb0, a1, a2, a3, a4, a5, hm_c1, hcov_p0, hcov_q0, _, _, hmem0⟩ :=
           mk_nb_two e R hpq Cp' Cq (fun c hc => hCpR (mme hc)) hCqR
             (fun c hc => hpS c (mme hc)) hqS
             (some c1) (fun c h => by
               have hEq : c = c1 := Option.some.inj h.symm; subst hEq
               exact ⟨hc1R, hLpq, hdj_pqc1, nmer _ _, hc1_nq⟩)
             fp hfp_inj hfp_U hfp_nq fq hfq_inj hfq_U hfq_np hdj_pq
         have hadd : ∀ (hcp : ∀ c ∈ Cp, (c = c1 /\ z0 = p) \/ (c = c2 /\ z2 = p) \/ ∃ z ∈ Nb0 c, p ∈ z)
             (hcq : ∀ c ∈ Cq, (c = c1 /\ z0 = q) \/ (c = c2 /\ z2 = q) \/ ∃ z ∈ Nb0 c, q ∈ z)
             (hd1 : ∀ z ∈ Nb0 c1, Disjoint ({v, z0} : (Finset (Fin 13))) z)
             (hd2 : ∀ z ∈ Nb0 c2, Disjoint ({v, z2} : (Finset (Fin 13))) z)
             (hn1 : ∀ c, ({v, z0} : (Finset (Fin 13))) ∉ Nb0 c) (hn2 : ∀ c, ({v, z2} : (Finset (Fin 13))) ∉ Nb0 c),
             ∃ N_base : Fin 7 -> Finset (Finset (Fin 13)),
               (∀ c, N_base c ⊆ e.L.filter fun z => z.card = 2) /\
               (∀ c, ∀ e₁ ∈ N_base c, ∀ e₂ ∈ N_base c, e₁ ≠ e₂ -> Disjoint e₁ e₂) /\
               (∀ c, ∀ z ∈ N_base c, Disjoint z (e.S c)) /\
               (∀ c₁ c₂, c₁ ≠ c₂ -> Disjoint (N_base c₁) (N_base c₂)) /\
               (∀ c, c ∉ R -> N_base c = ∅) /\
               (∀ c ∈ R, ∀ w ∈ A c, ∃ z ∈ N_base c, w ∈ z) := by
           rcases hCeq with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
           · exact add_v_pair Nb0 z0 z2 hz2_nz0.symm hz0_U1 hz2_U2 a1 a2 a3 a4 a5
           · exact fun hcp hcq hd1 hd2 hn1 hn2 =>
               add_v_pair Nb0 z0 z2 hz2_nz0.symm hz0_U1 hz2_U2 a1 a2 a3 a4 a5 hcq hcp hd1 hd2 hn1 hn2
         refine hadd
           (fun c hc => by
             by_cases h1 : c = c1; exact Or.inr (Or.inr ⟨{p, q}, h1 ▸ hm_c1 c1 rfl, mis _ _⟩)
             exact Or.inr (Or.inr (hcov_p0 c (memr ⟨h1, hc⟩))))
           (fun c hc => Or.inr (Or.inr (hcov_q0 c hc)))
           (fun z hz => by
             rcases hmem0 c1 z hz with ⟨_, rfl⟩ | ⟨hp', _⟩ | ⟨hq', _⟩
             · refine dlp fun w hw1 hw2 => ?_
               rcases mimp hw1 with rfl | hw1'
               · rcases mimp hw2 with h | h; exact hvp h; exact hvq (msmp h)
               · rw [msmp hw1'] at hw2
                 rcases mimp hw2 with h | h; exact hz0p h; exact hz0q (msmp h)
             · exact absurd hp' (nmer _ _)
             · exact absurd hq' hc1_nq)
           (fun z hz => by
             rcases hmem0 c2 z hz with ⟨hc1', _⟩ | ⟨hp', rfl⟩ | ⟨hq', rfl⟩
             · exact absurd (Option.some.inj hc1'.symm).symm hc12
             · have hnv : fp ⟨c2, hp'⟩ ≠ v := fun h => hnotU_of_notL (by rw [pair_comm]; exact hnLvp) c2 (h ▸ hfp_U ⟨c2, hp'⟩)
               have hnz : fp ⟨c2, hp'⟩ ≠ z2 := fun h => (msdp (hfp_mem ⟨c2, hp'⟩)).2 (mur_ _ (by dsimp only [bad2]; rw [if_pos rfl, h]; exact mss _))
               refine dlp fun w hw1 hw2 => ?_
               rcases mimp hw1 with rfl | hw1'
               · rcases mimp hw2 with h | h; exact hvp h; exact hnv (msmp h).symm
               · rw [msmp hw1'] at hw2; rcases mimp hw2 with h | h; exact hz2p h; exact hnz (msmp h).symm
             · have hnv : fq ⟨c2, hq'⟩ ≠ v := fun h => hnotU_of_notL (by rw [pair_comm]; exact hc2q_nLvq hq') c2 (h ▸ hfq_U ⟨c2, hq'⟩)
               have hnz : fq ⟨c2, hq'⟩ ≠ z2 := fun h => (msdp (hfq_mem ⟨c2, hq'⟩)).2 (mur_ _ (by dsimp only [bad2]; rw [if_pos rfl, h]; exact mss _))
               refine dlp fun w hw1 hw2 => ?_
               rcases mimp hw1 with rfl | hw1'
               · rcases mimp hw2 with h | h; exact hvq h; exact hnv (msmp h).symm
               · rw [msmp hw1'] at hw2; rcases mimp hw2 with h | h; exact hz2q h; exact hnz (msmp h).symm)
           (fun c hm => by
             rcases hmem0 c {v, z0} hm with ⟨_, hEq⟩ | ⟨hp', hEq⟩ | ⟨hq', hEq⟩
             · have hv_in : v ∈ ({p, q} : (Finset (Fin 13))) := hEq.symm ▸ mis _ _
               rcases mimp hv_in with h | h; exact hvp h; exact hvq (msmp h)
             · have hp_in : p ∈ ({v, z0} : (Finset (Fin 13))) := hEq ▸ mis _ _
               rcases mimp hp_in with h | h; exact hvp h.symm; exact hz0p (msmp h).symm
             · have hq_in : q ∈ ({v, z0} : (Finset (Fin 13))) := hEq ▸ mis _ _
               rcases mimp hq_in with h | h; exact hvq h.symm; exact hz0q (msmp h).symm)
           (fun c hm => by
             rcases hmem0 c {v, z2} hm with ⟨_, hEq⟩ | ⟨hp', hEq⟩ | ⟨hq', hEq⟩
             · have hv_in : v ∈ ({p, q} : (Finset (Fin 13))) := hEq.symm ▸ mis _ _
               rcases mimp hv_in with h | h; exact hvp h; exact hvq (msmp h)
             · have hp_in : p ∈ ({v, z2} : (Finset (Fin 13))) := hEq ▸ mis _ _
               rcases mimp hp_in with h | h; exact hvp h.symm; exact hz2p (msmp h).symm
             · have hq_in : q ∈ ({v, z2} : (Finset (Fin 13))) := hEq ▸ mis _ _
               rcases mimp hq_in with h | h; exact hvq h.symm; exact hz2q (msmp h).symm)
     have solve_A3b_peel_c2 : ∀ (p q : Fin 13) (hvp : v ≠ p) (hvq : v ≠ q) (hpq : p ≠ q)
         (Cp Cq : Finset (Fin 7))
         (hCeq : (p = x /\ q = y /\ Cp = Cx /\ Cq = Cy) \/ (p = y /\ q = x /\ Cp = Cy /\ Cq = Cx)),
         c2 ∈ Cp -> ({p, q} : (Finset (Fin 13))) ∈ e.L -> U p c2 = {q, z2} ->
         ∃ N_base : Fin 7 -> Finset (Finset (Fin 13)),
           (∀ c, N_base c ⊆ e.L.filter fun z => z.card = 2) /\
           (∀ c, ∀ e₁ ∈ N_base c, ∀ e₂ ∈ N_base c, e₁ ≠ e₂ -> Disjoint e₁ e₂) /\
           (∀ c, ∀ z ∈ N_base c, Disjoint z (e.S c)) /\
           (∀ c₁ c₂, c₁ ≠ c₂ -> Disjoint (N_base c₁) (N_base c₂)) /\
           (∀ c, c ∉ R -> N_base c = ∅) /\
           (∀ c ∈ R, ∀ w ∈ A c, ∃ z ∈ N_base c, w ∈ z) :=
       fun p q hvp hvq hpq Cp Cq hCeq hc2p hLpq hUp2 => by
         have hCpR : Cp ⊆ R := by rcases hCeq with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩; exact hCxR; exact hCyR
         have hCqR : Cq ⊆ R := by rcases hCeq with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩; exact hCyR; exact hCxR
         have hpS : ∀ c ∈ Cp, p ∉ e.S c := by rcases hCeq with ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩; exact hxS; exact hyS
         have hqS : ∀ c ∈ Cq, q ∉ e.S c := by rcases hCeq with ⟨_, rfl, _, rfl⟩ | ⟨_, rfl, _, rfl⟩; exact hyS; exact hxS
         have hp2 : ∀ c ∈ Cp, 2 <= e.avail p c := by rcases hCeq with ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩; exact hx2; exact hy2
         have hq2 : ∀ c ∈ Cq, 2 <= e.avail q c := by rcases hCeq with ⟨_, rfl, _, rfl⟩ | ⟨_, rfl, _, rfl⟩; exact hy2; exact hx2
         have hCp_sl : Cp.card + 2 <= e.d2 p - 4 := by rcases hCeq with ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩; exact hCx_sl; exact hCy_sl
         have hCq_sl : Cq.card + 2 <= e.d2 q - 4 := by rcases hCeq with ⟨_, rfl, _, rfl⟩ | ⟨_, rfl, _, rfl⟩; exact hCy_sl; exact hCx_sl
         have hsh_pq : 2 <= (Cp ∩ Cq).card := by rcases hCeq with ⟨_, _, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩; exact hsh2; rw [inter_comm]; exact hsh2
         have hc2_nsh' : c2 ∉ Cp ∩ Cq := by rcases hCeq with ⟨_, _, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩; exact hc2_nsh; rw [inter_comm]; exact hc2_nsh
         have hz0p : z0 ≠ p := by rcases hCeq with ⟨rfl, _, _, _⟩ | ⟨rfl, _, _, _⟩; exact hz0x; exact hz0y
         have hz0q : z0 ≠ q := by rcases hCeq with ⟨_, rfl, _, _⟩ | ⟨_, rfl, _, _⟩; exact hz0y; exact hz0x
         have hz2p : z2 ≠ p := by rcases hCeq with ⟨rfl, _, _, _⟩ | ⟨rfl, _, _, _⟩; exact hz2_nx; exact hz2_ny
         have hz2q : z2 ≠ q := by rcases hCeq with ⟨_, rfl, _, _⟩ | ⟨_, rfl, _, _⟩; exact hz2_ny; exact hz2_nx
         have hW2_1 : W2.card = 1 := by
           rcases hCeq with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
           · exact hz2_bx ⟨hc2p, hLpq, hUp2⟩
           · exact hz2_by ⟨hc2p, by rw [pair_comm]; exact hLpq, hUp2⟩
         have hnLvp : ({v, p} : (Finset (Fin 13))) ∉ e.L := by
           rcases hCeq with ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩; exact hc2x_nL hc2p; exact hc2y_nL hc2p
         have hp_nU2 : p ∉ U v c2 := hnotU_of_notL hnLvp c2
         have hq_U2 : q ∈ U v c2 := by
           by_contra hnq
           have hsub : (U v c2).erase z0 ⊆ W2 := fun w hw => msdr ⟨hw, fun hm => by
             have hw' := mme hw
             rcases hCeq with ⟨rfl, rfl, _, _⟩ | ⟨rfl, rfl, _, _⟩
             · rcases mimp hm with h | h; exact hp_nU2 (h ▸ hw'); exact hnq (msmp h ▸ hw')
             · rcases mimp hm with h | h; exact hnq (h ▸ hw'); exact hp_nU2 (msmp h ▸ hw')⟩
           have := clc hsub; omega
         have hLvq : ({v, q} : (Finset (Fin 13))) ∈ e.L := (edge_of_N2 e.L e.hlin (msdp hq_U2).1).1
         have hc1_nq : c1 ∉ Cq := fun h => by
           rcases hCeq with ⟨_, rfl, _, rfl⟩ | ⟨_, rfl, _, rfl⟩
           · exact hc1y_nL h hLvq
           · exact hc1x_nL h hLvq
         have hc2_nq : c2 ∉ Cq := fun h => hc2_nsh' (minr ⟨hc2p, h⟩)
         have hCp_ge3 : 3 <= Cp.card := by
           have := clc (isub hc2p (inter_subset_left : Cp ∩ Cq ⊆ Cp)); rw [cinm hc2_nsh'] at this; omega
         have hdp9 : 9 <= e.d2 p := by omega
         have hq_nSc2 : q ∉ e.S c2 := (msdp (hUp2 ▸ mis q {z2} : q ∈ U p c2)).2
         have hdj_pqc2 : Disjoint ({p, q} : (Finset (Fin 13))) (e.S c2) := dlp fun w hw hwS => by
           rcases mimp hw with rfl | hw'; exact hpS c2 hc2p hwS; rw [msmp hw'] at hwS; exact hq_nSc2 hwS
         let Cp' := Cp.erase c2
         have hCp'_card : Cp'.card = Cp.card - 1 := ceom hc2p
         let bad1 : Fin 7 -> (Finset (Fin 13)) := fun c => if c = c1 then {z0} else ∅
         let Up' : Fin 7 -> (Finset (Fin 13)) := fun c => U p c \ ({q} ∪ bad1 c)
         let Uq' : Fin 7 -> (Finset (Fin 13)) := fun c => U q c \ {p}
         have hUp'_ge2 : ∀ c ∈ Cp', 2 <= (Up' c).card := fun c hc => by
           have hu := hU_pair p c2 c hc2R (hCpR (mme hc)) (memp hc).1.symm
           have hsub : U p c2 ∪ U p c ⊆ insert q (insert z2 (Up' c ∪ bad1 c)) := fun w hw => by
             by_cases hwq : w = q; exact hwq ▸ mis _ _
             by_cases hwz : w = z2; exact mim (hwz ▸ mis _ _)
             rcases mump hw with h | h
             · rw [hUp2] at h; rcases mimp h with h1 | h1; exact absurd h1 hwq; exact absurd (msmp h1) hwz
             · by_cases hmb : w ∈ bad1 c
               · exact mim (mim (mur_ _ hmb))
               · exact mim (mim (mul_ _ (msdr ⟨h, fun hm => by
                   rcases mump hm with h1 | h1; exact hwq (msmp h1); exact hmb h1⟩)))
           have := clc hsub; have := cil q (insert z2 (Up' c ∪ bad1 c))
           have := cil z2 (Up' c ∪ bad1 c); have := cul (Up' c) (bad1 c)
           have hbc : (bad1 c).card <= 1 := by dsimp only [bad1]; split_ifs <;> simp
           omega
         obtain ⟨fp, fq, hfp_inj, hfp_mem, hfq_inj, hfq_mem, hdj_pq⟩ :=
           hall_two_general Cp' Cq Up' Uq'
             (fun c hc => by have := hUp'_ge2 c hc; omega)
             (fun ca ha cb hb hne => by
               have hu := hU_pair p ca cb (hCpR (mme ha)) (hCpR (mme hb)) hne
               have hsub : U p ca ∪ U p cb ⊆ (Up' ca ∪ Up' cb) ∪ ({q, z0} : (Finset (Fin 13))) := fun w hw => by
                 by_cases hm : w ∈ ({q, z0} : (Finset (Fin 13))); exact mur_ _ hm
                 have hnb : ∀ c, w ∉ ({q} : (Finset (Fin 13))) ∪ bad1 c := fun c h => by
                   rcases mump h with h1 | h1; exact hm (msmp h1 ▸ mis _ _)
                   dsimp only [bad1] at h1; split_ifs at h1
                   · exact hm (msmp h1 ▸ mim (mss _))
                   · exact nme _ h1
                 rcases mump hw with h | h
                 · exact mul_ _ (mul_ _ (msdr ⟨h, hnb ca⟩))
                 · exact mul_ _ (mur_ _ (msdr ⟨h, hnb cb⟩))
               have := clc hsub; have := cul (Up' ca ∪ Up' cb) ({q, z0} : (Finset (Fin 13))); have := cpair hz0q.symm; omega)
             (fun c hc => by
               have h2 := hU_card2 hq2 c hc
               have := csdi (U q c) {p}
               have := clc (inter_subset_right : U q c ∩ {p} ⊆ {p}); rw [csing] at this; dsimp only [Uq']; omega)
             (fun ca ha cb hb hne => by
               have hu := hU_pair q ca cb (hCqR ha) (hCqR hb) hne
               have hsub : U q ca ∪ U q cb ⊆ (Uq' ca ∪ Uq' cb) ∪ ({p} : (Finset (Fin 13))) := fun w hw => by
                 by_cases hwp : w = p; exact mur_ _ (hwp ▸ mss _)
                 rcases mump hw with h | h
                 · exact mul_ _ (mul_ _ (msdr ⟨h, fun hm => hwp (msmp hm)⟩))
                 · exact mul_ _ (mur_ _ (msdr ⟨h, fun hm => hwp (msmp hm)⟩))
               have := clc hsub; have := cul (Uq' ca ∪ Uq' cb) ({p} : (Finset (Fin 13))); rw [csing] at this; omega)
             (fun c hc ⟨_, h1⟩ => by have := hUp'_ge2 c (minp hc).1; omega)
         have hfp_U : ∀ c : ↑Cp', fp c ∈ U p c.1 := fun c => (msdp (hfp_mem c)).1
         have hfp_nq : ∀ c : ↑Cp', fp c ≠ q := fun c h => (msdp (hfp_mem c)).2 (mul_ _ (h ▸ mss _))
         have hfq_U : ∀ c : ↑Cq, fq c ∈ U q c.1 := fun c => (msdp (hfq_mem c)).1
         have hfq_np : ∀ c : ↑Cq, fq c ≠ p := fun c h => (msdp (hfq_mem c)).2 (h ▸ mss _)
         obtain ⟨Nb0, a1, a2, a3, a4, a5, hm_c2, hcov_p0, hcov_q0, _, _, hmem0⟩ :=
           mk_nb_two e R hpq Cp' Cq (fun c hc => hCpR (mme hc)) hCqR
             (fun c hc => hpS c (mme hc)) hqS
             (some c2) (fun c h => by
               have hEq : c = c2 := Option.some.inj h.symm; subst hEq
               exact ⟨hc2R, hLpq, hdj_pqc2, nmer _ _, hc2_nq⟩)
             fp hfp_inj hfp_U hfp_nq fq hfq_inj hfq_U hfq_np hdj_pq
         have hadd : ∀ (hcp : ∀ c ∈ Cp, (c = c1 /\ z0 = p) \/ (c = c2 /\ z2 = p) \/ ∃ z ∈ Nb0 c, p ∈ z)
             (hcq : ∀ c ∈ Cq, (c = c1 /\ z0 = q) \/ (c = c2 /\ z2 = q) \/ ∃ z ∈ Nb0 c, q ∈ z)
             (hd1 : ∀ z ∈ Nb0 c1, Disjoint ({v, z0} : (Finset (Fin 13))) z)
             (hd2 : ∀ z ∈ Nb0 c2, Disjoint ({v, z2} : (Finset (Fin 13))) z)
             (hn1 : ∀ c, ({v, z0} : (Finset (Fin 13))) ∉ Nb0 c) (hn2 : ∀ c, ({v, z2} : (Finset (Fin 13))) ∉ Nb0 c),
             ∃ N_base : Fin 7 -> Finset (Finset (Fin 13)),
               (∀ c, N_base c ⊆ e.L.filter fun z => z.card = 2) /\
               (∀ c, ∀ e₁ ∈ N_base c, ∀ e₂ ∈ N_base c, e₁ ≠ e₂ -> Disjoint e₁ e₂) /\
               (∀ c, ∀ z ∈ N_base c, Disjoint z (e.S c)) /\
               (∀ c₁ c₂, c₁ ≠ c₂ -> Disjoint (N_base c₁) (N_base c₂)) /\
               (∀ c, c ∉ R -> N_base c = ∅) /\
               (∀ c ∈ R, ∀ w ∈ A c, ∃ z ∈ N_base c, w ∈ z) := by
           rcases hCeq with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
           · exact add_v_pair Nb0 z0 z2 hz2_nz0.symm hz0_U1 hz2_U2 a1 a2 a3 a4 a5
           · exact fun hcp hcq hd1 hd2 hn1 hn2 =>
               add_v_pair Nb0 z0 z2 hz2_nz0.symm hz0_U1 hz2_U2 a1 a2 a3 a4 a5 hcq hcp hd1 hd2 hn1 hn2
         refine hadd
           (fun c hc => by
             by_cases h2 : c = c2; exact Or.inr (Or.inr ⟨{p, q}, h2 ▸ hm_c2 c2 rfl, mis _ _⟩)
             exact Or.inr (Or.inr (hcov_p0 c (memr ⟨h2, hc⟩))))
           (fun c hc => Or.inr (Or.inr (hcov_q0 c hc)))
           (fun z hz => by
             rcases hmem0 c1 z hz with ⟨hc2', _⟩ | ⟨hp', rfl⟩ | ⟨hq', _⟩
             · exact absurd (Option.some.inj hc2'.symm) hc12
             · have hnv : fp ⟨c1, hp'⟩ ≠ v := fun h => hnotU_of_notL (by rw [pair_comm]; exact hnLvp) c1 (h ▸ hfp_U ⟨c1, hp'⟩)
               have hnz : fp ⟨c1, hp'⟩ ≠ z0 := fun h => (msdp (hfp_mem ⟨c1, hp'⟩)).2 (mur_ _ (by dsimp only [bad1]; rw [if_pos rfl, h]; exact mss _))
               refine dlp fun w hw1 hw2 => ?_
               rcases mimp hw1 with rfl | hw1'
               · rcases mimp hw2 with h | h; exact hvp h; exact hnv (msmp h).symm
               · rw [msmp hw1'] at hw2; rcases mimp hw2 with h | h; exact hz0p h; exact hnz (msmp h).symm
             · exact absurd hq' hc1_nq)
           (fun z hz => by
             rcases hmem0 c2 z hz with ⟨_, rfl⟩ | ⟨hp', _⟩ | ⟨hq', _⟩
             · refine dlp fun w hw1 hw2 => ?_
               rcases mimp hw1 with rfl | hw1'
               · rcases mimp hw2 with h | h; exact hvp h; exact hvq (msmp h)
               · rw [msmp hw1'] at hw2
                 rcases mimp hw2 with h | h; exact hz2p h; exact hz2q (msmp h)
             · exact absurd hp' (nmer _ _)
             · exact absurd hq' hc2_nq)
           (fun c hm => by
             rcases hmem0 c {v, z0} hm with ⟨_, hEq⟩ | ⟨hp', hEq⟩ | ⟨hq', hEq⟩
             · have hv_in : v ∈ ({p, q} : (Finset (Fin 13))) := hEq.symm ▸ mis _ _
               rcases mimp hv_in with h | h; exact hvp h; exact hvq (msmp h)
             · have hp_in : p ∈ ({v, z0} : (Finset (Fin 13))) := hEq ▸ mis _ _
               rcases mimp hp_in with h | h; exact hvp h.symm; exact hz0p (msmp h).symm
             · have hq_in : q ∈ ({v, z0} : (Finset (Fin 13))) := hEq ▸ mis _ _
               rcases mimp hq_in with h | h; exact hvq h.symm; exact hz0q (msmp h).symm)
           (fun c hm => by
             rcases hmem0 c {v, z2} hm with ⟨_, hEq⟩ | ⟨hp', hEq⟩ | ⟨hq', hEq⟩
             · have hv_in : v ∈ ({p, q} : (Finset (Fin 13))) := hEq.symm ▸ mis _ _
               rcases mimp hv_in with h | h; exact hvp h; exact hvq (msmp h)
             · have hp_in : p ∈ ({v, z2} : (Finset (Fin 13))) := hEq ▸ mis _ _
               rcases mimp hp_in with h | h; exact hvp h.symm; exact hz2p (msmp h).symm
             · have hq_in : q ∈ ({v, z2} : (Finset (Fin 13))) := hEq ▸ mis _ _
               rcases mimp hq_in with h | h; exact hvq h.symm; exact hz2q (msmp h).symm)
     by_cases h1x : c1 ∈ Cx /\ ({x, y} : (Finset (Fin 13))) ∈ e.L /\ U x c1 = {y, z0}
     · exact solve_A3b_peel_c1 x y hvx hvy hxy Cx Cy (Or.inl ⟨rfl, rfl, rfl, rfl⟩) h1x.1 h1x.2.1 h1x.2.2
     by_cases h1y : c1 ∈ Cy /\ ({x, y} : (Finset (Fin 13))) ∈ e.L /\ U y c1 = {x, z0}
     · exact solve_A3b_peel_c1 y x hvy hvx hxy.symm Cy Cx (Or.inr ⟨rfl, rfl, rfl, rfl⟩) h1y.1 (by rw [pair_comm]; exact h1y.2.1) h1y.2.2
     by_cases h2x : c2 ∈ Cx /\ ({x, y} : (Finset (Fin 13))) ∈ e.L /\ U x c2 = {y, z2}
     · exact solve_A3b_peel_c2 x y hvx hvy hxy Cx Cy (Or.inl ⟨rfl, rfl, rfl, rfl⟩) h2x.1 h2x.2.1 h2x.2.2
     by_cases h2y : c2 ∈ Cy /\ ({x, y} : (Finset (Fin 13))) ∈ e.L /\ U y c2 = {x, z2}
     · exact solve_A3b_peel_c2 y x hvy hvx hxy.symm Cy Cx (Or.inr ⟨rfl, rfl, rfl, rfl⟩) h2y.1 (by rw [pair_comm]; exact h2y.2.1) h2y.2.2
     let bad_v : Fin 7 -> (Finset (Fin 13)) := fun c => if c = c1 then {z0} else if c = c2 then {z2} else ∅
     have hbv_card : ∀ c, (bad_v c).card <= 1 := fun c => by dsimp only [bad_v]; split_ifs <;> simp
     have hbv_priv : ∀ c ∈ Cx ∩ Cy, bad_v c = ∅ := fun c hc => by
       dsimp only [bad_v]
       rw [if_neg (fun h => by rw [h] at hc; exact hc1_nsh hc), if_neg (fun h => by rw [h] at hc; exact hc2_nsh hc)]
     have hsum_A3b :
         ((Cx.filter fun c => (bad_v c).Nonempty).card + 0 <= 1 /\ (Cy.filter fun c => (bad_v c).Nonempty).card + 0 <= 1) \/
         ((Cx.filter fun c => (bad_v c).Nonempty).card + 0 <= 2 /\ (Cy.filter fun c => (bad_v c).Nonempty).card + 0 = 0) \/
         ((Cx.filter fun c => (bad_v c).Nonempty).card + 0 = 0 /\ (Cy.filter fun c => (bad_v c).Nonempty).card + 0 <= 2) := by
       let Fx' := Cx.filter fun c => (bad_v c).Nonempty
       let Fy' := Cy.filter fun c => (bad_v c).Nonempty
       have hdj : Disjoint Fx' Fy' := dlp fun c h1 h2 => by
         have hsh : c ∈ Cx ∩ Cy := minr ⟨(mfp h1).1, (mfp h2).1⟩
         have he := hbv_priv c hsh; exact absurd (mfp h1).2 (by rw [he]; simp)
       have hsub : Fx' ∪ Fy' ⊆ {c1, c2} := fun c hc => by
         have hne : (bad_v c).Nonempty := by rcases mump hc with h | h; exact (mfp h).2; exact (mfp h).2
         dsimp only [bad_v] at hne; by_cases h1 : c = c1; exact h1 ▸ mis _ _
         by_cases h2 : c = c2; exact h2 ▸ mim (mss _)
         rw [if_neg h1, if_neg h2] at hne; exact absurd hne (by simp)
       have htot : Fx'.card + Fy'.card <= 2 := by
         rw [← card_union_of_disjoint hdj]; exact (clc hsub).trans (by rw [cpair hc12])
       change (Fx'.card + 0 <= 1 /\ Fy'.card + 0 <= 1) \/ (Fx'.card + 0 <= 2 /\ Fy'.card + 0 = 0) \/ (Fx'.card + 0 = 0 /\ Fy'.card + 0 <= 2)
       omega
     obtain ⟨Nb0, a1, a2, a3, a4, a5, hcov_x0, hcov_y0, hxy_mem, _, _, hbdx, hbdy, hdom⟩ :=
       match_xy_T_pair e R hRm2 hvx hvy hxy hdx8 hdy8 Cx Cy hCxR hCyR hx2 hy2 hCx_sl hCy_sl hsh1
         false false bad_v bad_v (fun c _ => hbv_card c) (fun c _ => hbv_card c)
         (fun c _ h => by dsimp only [bad_v] at h; split_ifs at h; exact hz0x (msmp h).symm; exact hz2_nx (msmp h).symm; exact nme _ h)
         (fun c _ h => by dsimp only [bad_v] at h; split_ifs at h; exact hz0y (msmp h).symm; exact hz2_ny (msmp h).symm; exact nme _ h)
         hbv_priv hbv_priv
         (fun c hc => by
           have h2 := hU_card2 hx2 c hc
           change 1 <= (U x c \ ((if false = true then {v} else ∅) ∪ (if ({x, y} : (Finset (Fin 13))) ∈ e.L then {y} else ∅) ∪ bad_v c)).card
           rw [if_neg (by simp), empty_union]
           by_cases hLxy : ({x, y} : (Finset (Fin 13))) ∈ e.L
           · rw [if_pos hLxy]
             by_cases h1 : c = c1
             · rw [h1] at h2 hc ⊢; dsimp only [bad_v]; rw [if_pos rfl]
               by_contra h0; push_neg at h0
               have hsub : U x c1 ⊆ {y, z0} := fun w hw => by
                 by_contra hn
                 have hm : w ∈ U x c1 \ ({y} ∪ {z0}) := msdr ⟨hw, fun h => by
                   rcases mump h with h' | h'
                   · exact hn (msmp h' ▸ mis _ _)
                   · exact hn (msmp h' ▸ mim (mss _))⟩
                 have := cp_r ⟨w, hm⟩; omega
               exact h1x ⟨hc, hLxy, eoscl hsub (by rw [cpair hz0y.symm]; omega)⟩
             · by_cases h2' : c = c2
               · rw [h2'] at h2 hc ⊢; dsimp only [bad_v]; rw [if_neg hc12.symm, if_pos rfl]
                 by_contra h0; push_neg at h0
                 have hsub : U x c2 ⊆ {y, z2} := fun w hw => by
                   by_contra hn
                   have hm : w ∈ U x c2 \ ({y} ∪ {z2}) := msdr ⟨hw, fun h => by
                     rcases mump h with h' | h'
                     · exact hn (msmp h' ▸ mis _ _)
                     · exact hn (msmp h' ▸ mim (mss _))⟩
                   have := cp_r ⟨w, hm⟩; omega
                 exact h2x ⟨hc, hLxy, eoscl hsub (by rw [cpair hz2_ny.symm]; omega)⟩
               · dsimp only [bad_v]; rw [if_neg h1, if_neg h2', union_empty]
                 have := csdi (U x c) {y}
                 have := clc (inter_subset_right : U x c ∩ {y} ⊆ {y}); rw [csing] at this; omega
           · rw [if_neg hLxy, empty_union]
             have := csdi (U x c) (bad_v c)
             have := clc (inter_subset_right : U x c ∩ bad_v c ⊆ bad_v c); have := hbv_card c; omega)
         (fun c hc => by
           have h2 := hU_card2 hy2 c hc
           change 1 <= (U y c \ ((if false = true then {v} else ∅) ∪ (if ({x, y} : (Finset (Fin 13))) ∈ e.L then {x} else ∅) ∪ bad_v c)).card
           rw [if_neg (by simp), empty_union]
           by_cases hLxy : ({x, y} : (Finset (Fin 13))) ∈ e.L
           · rw [if_pos hLxy]
             by_cases h1 : c = c1
             · rw [h1] at h2 hc ⊢; dsimp only [bad_v]; rw [if_pos rfl]
               by_contra h0; push_neg at h0
               have hsub : U y c1 ⊆ {x, z0} := fun w hw => by
                 by_contra hn
                 have hm : w ∈ U y c1 \ ({x} ∪ {z0}) := msdr ⟨hw, fun h => by
                   rcases mump h with h' | h'
                   · exact hn (msmp h' ▸ mis _ _)
                   · exact hn (msmp h' ▸ mim (mss _))⟩
                 have := cp_r ⟨w, hm⟩; omega
               exact h1y ⟨hc, hLxy, eoscl hsub (by rw [cpair hz0x.symm]; omega)⟩
             · by_cases h2' : c = c2
               · rw [h2'] at h2 hc ⊢; dsimp only [bad_v]; rw [if_neg hc12.symm, if_pos rfl]
                 by_contra h0; push_neg at h0
                 have hsub : U y c2 ⊆ {x, z2} := fun w hw => by
                   by_contra hn
                   have hm : w ∈ U y c2 \ ({x} ∪ {z2}) := msdr ⟨hw, fun h => by
                     rcases mump h with h' | h'
                     · exact hn (msmp h' ▸ mis _ _)
                     · exact hn (msmp h' ▸ mim (mss _))⟩
                   have := cp_r ⟨w, hm⟩; omega
                 exact h2y ⟨hc, hLxy, eoscl hsub (by rw [cpair hz2_nx.symm]; omega)⟩
               · dsimp only [bad_v]; rw [if_neg h1, if_neg h2', union_empty]
                 have := csdi (U y c) {x}
                 have := clc (inter_subset_right : U y c ∩ {x} ⊆ {x}); rw [csing] at this; omega
           · rw [if_neg hLxy, empty_union]
             have := csdi (U y c) (bad_v c)
             have := clc (inter_subset_right : U y c ∩ bad_v c ⊆ bad_v c); have := hbv_card c; omega)
         (by simpa only [Bool.false_eq_true, ↓reduceIte] using hsum_A3b) (Or.inl rfl)
     refine add_v_pair Nb0 z0 z2 hz2_nz0.symm hz0_U1 hz2_U2 a1 a2 a3 a4 a5
       (fun c hc => Or.inr (Or.inr (hcov_x0 c hc))) (fun c hc => Or.inr (Or.inr (hcov_y0 c hc)))
       (fun z hz => by
         have hzL := mfp (a1 c1 hz)
         rcases hxy_mem c1 z hz with hx_in | hy_in
         · have hc1x : c1 ∈ Cx := (hdom c1 z hz).1 hx_in
           have hdj_z0 : Disjoint z {z0} := by have h := hbdx c1 hc1x z hz hx_in; dsimp only [bad_v] at h; rw [if_pos rfl] at h; exact h
           have hv_nz : v ∉ z := fun hvz => hc1x_nL hc1x (eoscl (isub hvz (ssir hx_in)) (by rw [cpair hvx, hzL.2]) ▸ hzL.1)
           refine dlp fun w hw1 hw2 => ?_
           rcases mimp hw1 with rfl | hw1'; exact hv_nz hw2; exact dl_p hdj_z0 hw2 (msmp hw1' ▸ mss _)
         · have hc1y : c1 ∈ Cy := (hdom c1 z hz).2 hy_in
           have hdj_z0 : Disjoint z {z0} := by have h := hbdy c1 hc1y z hz hy_in; dsimp only [bad_v] at h; rw [if_pos rfl] at h; exact h
           have hv_nz : v ∉ z := fun hvz => hc1y_nL hc1y (eoscl (isub hvz (ssir hy_in)) (by rw [cpair hvy, hzL.2]) ▸ hzL.1)
           refine dlp fun w hw1 hw2 => ?_
           rcases mimp hw1 with rfl | hw1'; exact hv_nz hw2; exact dl_p hdj_z0 hw2 (msmp hw1' ▸ mss _))
       (fun z hz => by
         have hzL := mfp (a1 c2 hz)
         rcases hxy_mem c2 z hz with hx_in | hy_in
         · have hc2x : c2 ∈ Cx := (hdom c2 z hz).1 hx_in
           have hdj_z2 : Disjoint z {z2} := by have h := hbdx c2 hc2x z hz hx_in; dsimp only [bad_v] at h; rw [if_neg hc12.symm, if_pos rfl] at h; exact h
           have hv_nz : v ∉ z := fun hvz => hc2x_nL hc2x (eoscl (isub hvz (ssir hx_in)) (by rw [cpair hvx, hzL.2]) ▸ hzL.1)
           refine dlp fun w hw1 hw2 => ?_
           rcases mimp hw1 with rfl | hw1'; exact hv_nz hw2; exact dl_p hdj_z2 hw2 (msmp hw1' ▸ mss _)
         · have hc2y : c2 ∈ Cy := (hdom c2 z hz).2 hy_in
           have hdj_z2 : Disjoint z {z2} := by have h := hbdy c2 hc2y z hz hy_in; dsimp only [bad_v] at h; rw [if_neg hc12.symm, if_pos rfl] at h; exact h
           have hv_nz : v ∉ z := fun hvz => hc2y_nL hc2y (eoscl (isub hvz (ssir hy_in)) (by rw [cpair hvy, hzL.2]) ▸ hzL.1)
           refine dlp fun w hw1 hw2 => ?_
           rcases mimp hw1 with rfl | hw1'; exact hv_nz hw2; exact dl_p hdj_z2 hw2 (msmp hw1' ▸ mss _))
       (fun c hm => by
         rcases hxy_mem c {v, z0} hm with h | h
         · rcases mimp h with h1 | h1; exact hvx h1.symm; exact hz0x (msmp h1).symm
         · rcases mimp h with h1 | h1; exact hvy h1.symm; exact hz0y (msmp h1).symm)
       (fun c hm => by
         rcases hxy_mem c {v, z2} hm with h | h
         · rcases mimp h with h1 | h1; exact hvx h1.symm; exact hz2_nx (msmp h1).symm
         · rcases mimp h with h1 | h1; exact hvy h1.symm; exact hz2_ny (msmp h1).symm)
 by_cases hz0x : z0 = x
 · exact branchB_match_three_deg2_av1_eq e hrest A hAsub hAcap hvx hvy hxy hPeq hc12 hc1R hc2R
     hvA1 hvA2 hCv_pair hvS1 hvS2 hx2 hy2 hCx_sl hCy_sl hdx8 hdy8 hsh2
     (hz0x ▸ hz0_eq) (hz0x ▸ hUv2_er_ge2)
 · by_cases hz0y : z0 = y
   · exact branchB_match_three_deg2_av1_eq e hrest A hAsub hAcap hvy hvx hxy.symm
       (by rw [hPeq]; ext w; simp only [mem_insert, mem_singleton]; exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl | rfl <;> simp⟩)
       hc12 hc1R hc2R hvA1 hvA2 hCv_pair hvS1 hvS2 hy2 hx2 hCy_sl hCx_sl hdy8 hdx8
       (by rw [inter_comm]; exact hsh2) (hz0y ▸ hz0_eq) (hz0y ▸ hUv2_er_ge2)
   · exact solve_z0_out hz0x hz0y
end E19H2H1P3BranchB

open E19H2H1P3 E19H2H1P3Main E19H2H1P3Final E19H2H1P3BranchB

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro L S cL s T A v0 v1 v2 E2 d2 P R av cap N2 hlin hcLw hrestS hpair hTP hsT hT_pure hAsub hAav hAdeg hAcap hAphi h01 h02 h12 hPeq hPR hdeg2 hav1_char ⟨c1, hc1R, hv0A1, hav1⟩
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

  have hav1_char' : ∀ c, c ≠ cL -> ∀ w ∈ A c,
      ((L.filter fun x => x.card = 2 /\ w ∈ x).filter fun x => Disjoint x (S c)).card = 1 ->
      (L.filter fun x => x.card = 2 /\ w ∈ x).card <= 8 /\
      ((univ.erase cL).filter fun k : Fin 7 => w ∈ A k).card <= 2 /\
      ((L.filter fun x => x.card = 2 /\ w ∈ x).card = 8 -> w ∉ S cL /\ w ∈ A cL) /\
      ((if w ∈ S cL then 5 else 4) - ((univ.erase cL).filter fun k : Fin 7 => w ∈ A k).card <=
        ((univ.erase cL).filter fun k : Fin 7 => w ∉ A k /\ (A k).card = 2).card) := fun c hc w hw hav => by
    have := hav1_char c hc w hw (by rw [hav_eq]; exact hav); rw [hd2_eq w] at this; exact this
  let e : P3Env := {
    L := L, hlin := hlin, S := S, w := fun c => (S c).card, hw_def := fun _ => rfl,
    s := s, hP3 := hP3_le, cL := cL, A0 := A, hcLw_eq := hcLw_eq, hpair := hpair', hav1_char := hav1_char'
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

  have hAeq : A = e.A0 := rfl
  exact branchB_match_three_deg2_av1 e hLg1 T hTP_e hsT hT_spec A hAsub_e hAav_e hAdeg_e hAcap_e hAphi_e hcLw hrest_e
    h01 h02 h12 hPR hdeg2 hc1R hv0A1 (by change ((L.filter fun x => x.card = 2 /\ v0 ∈ x).filter fun x => Disjoint x (S c1)).card = 1; rw [← hav_eq]; exact hav1) hAeq

end
