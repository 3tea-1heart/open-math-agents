import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1

/-! Eliminating the twenty-four-pair four-high case via low-point structure and greedy 12-coloring. -/

open private Block Space Frame CriticalCore E2 neighbors deg inc IsProper
  CriticalCore.sub CriticalCore.uncolorable CriticalCore.erase_colorable
  CriticalCore.volume_le CriticalCore.degree_le volume highPoints
  CriticalCore.two_degree_lower
  Frame.linear Frame.size Frame.size_le Frame.has_four Frame.card_le Frame.cover counts L3 Colorable
  g2_nbr_card_eq_deg deg_eq_E2_add_L3
  from OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1

open private used free used_inj card_used mem_used free_spec pair_mem_of_neighbor
  spoke_mem
  from OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1

open private kempe_color_hits_partner_12 IsLinSpace IsLinSpace.mk sum_inc_card_sub_one_eq_11
  from OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1

open private E19FourHighProfiles.Obstruction E19FourHighProfiles.Obstruction.frame
  E19FourHighProfiles.Obstruction.core E19FourHighProfiles.Obstruction.four
  E19FourHighProfiles.quads E19FourHighQuad.incident_sum E19FourHighPairs.frame_degree
  from OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1

namespace E19FourHighNoEight

open Finset
open scoped Classical

private lemma free_size {M : Space} {c : Block → Fin 12} (hp : IsProper M c) (x : Fin 12) :
    (free M c x).card + deg M x = 12 := by
  change (univ \ used M c x).card + deg M x = 12
  rw [← card_used hp, card_sdiff_add_card_eq_card (subset_univ _), card_univ, Fintype.card_fin]

private lemma erase_degree {S : Space} {e : Block} (he : e ∈ S) {x : Fin 12} (hx : x ∈ e) :
    deg (S.erase e) x + 1 = deg S x := by
  have heq : inc (S.erase e) x = (inc S x).erase e := by
    ext b
    simp only [inc, mem_erase, mem_filter]
    tauto
  unfold deg
  rw [heq]
  exact card_erase_add_one (mem_filter.mpr ⟨he, hx⟩)

private lemma used_cover {L S : Space} (hc : CriticalCore L S)
    {x y : Fin 12} (hy : y ∈ neighbors S x) {c : Block → Fin 12}
    (hp : IsProper (S.erase {x,y}) c) :
    used (S.erase {x,y}) c x ∪ used (S.erase {x,y}) c y = univ := by
  let e : Block := {x,y}
  let M := S.erase e
  have he : e ∈ S := (pair_mem_of_neighbor hy).2
  have hn : ¬ ∃ f : Block → Fin 12, IsProper (insert e M) f := by
    rw [show insert e M = S from insert_erase he]
    exact CriticalCore.uncolorable hc
  ext i
  simp only [mem_union,mem_univ,iff_true]
  by_contra! h
  have hx' : i ∈ free M c x := mem_sdiff.mpr ⟨mem_univ _,h.1⟩
  have hy' : i ∈ free M c y := mem_sdiff.mpr ⟨mem_univ _,h.2⟩
  exact (kempe_color_hits_partner_12 (pair_mem_of_neighbor hy).1.symm
    (notMem_erase _ _) hn hp (fun _ => free_spec hx') (fun _ => free_spec hy')).1 rfl

private lemma one_shared {L S : Space} (hc : CriticalCore L S)
    {x y : Fin 12} (hy : y ∈ neighbors S x) (hdeg : deg S x + deg S y = 15)
    {c : Block → Fin 12} (hp : IsProper (S.erase {x,y}) c) :
    ∃ k : Fin 12, used (S.erase {x,y}) c x ∩ used (S.erase {x,y}) c y = {k} := by
  let M := S.erase ({x,y} : Block)
  have he := (pair_mem_of_neighbor hy).2
  have hh := card_union_add_card_inter (used M c x) (used M c y)
  rw [used_cover hc hy hp,card_univ,Fintype.card_fin,card_used hp,card_used hp] at hh
  have hdx : deg M x + 1 = deg S x := erase_degree he (mem_insert_self _ _)
  have hdy : deg M y + 1 = deg S y := erase_degree he (mem_insert_of_mem (mem_singleton_self _))
  change 12 + (used M c x ∩ used M c y).card = deg M x + deg M y at hh
  apply card_eq_one.mp
  change (used M c x ∩ used M c y).card = 1
  omega

private def support (M : Space) (c : Block → Fin 12) (i : Fin 12) : Block :=
  (M.filter fun b => c b = i).biUnion id

private lemma support_iff {M : Space} {c : Block → Fin 12} {z i : Fin 12} :
    z ∈ support M c i ↔ i ∈ used M c z := by
  simp only [support,mem_biUnion,mem_filter,id_eq,used,mem_image,inc]
  tauto

private lemma support_card {M : Space} {c : Block → Fin 12} (hp : IsProper M c)
    (i : Fin 12) : (support M c i).card = ∑ b ∈ M.filter (fun b => c b = i), b.card := by
  apply card_biUnion
  intro a ha b hb hab
  rw [Function.onFun,disjoint_left]
  intro z hza hzb
  obtain ⟨haM,hai⟩ := mem_filter.mp (mem_coe.mp ha)
  obtain ⟨hbM,hbi⟩ := mem_filter.mp (mem_coe.mp hb)
  exact hp a haM b hbM hab ⟨z,mem_inter.mpr ⟨hza,hzb⟩⟩ (hai.trans hbi.symm)

private lemma sum_support_card {M : Space} {c : Block → Fin 12} (hp : IsProper M c) :
    ∑ i : Fin 12, (support M c i).card = ∑ b ∈ M, b.card := by
  simp only [support_card hp]
  exact sum_fiberwise_of_maps_to (t := univ) (fun _ _ => mem_univ _) _

private lemma frame_unique {L : Space} (h : Frame L) {a b : Block}
    (ha : a ∈ L) (hb : b ∈ L) {x z : Fin 12} (hxz : x ≠ z)
    (hxa : x ∈ a) (hza : z ∈ a) (hxb : x ∈ b) (hzb : z ∈ b) : a = b := by
  by_contra hn
  have hs : ({x,z} : Block) ⊆ a ∩ b := by
    intro w hw
    rcases mem_insert.mp hw with rfl | hw
    · exact mem_inter.mpr ⟨hxa,hxb⟩
    · obtain rfl := mem_singleton.mp hw
      exact mem_inter.mpr ⟨hza,hzb⟩
  have hc := card_le_card hs
  rw [card_pair hxz] at hc
  have hl := Frame.linear h a ha b hb hn
  omega

set_option maxHeartbeats 800000 in
/-- A color needs a distinct point for every block it hits through the
center, in addition to its point at the other endpoint. -/
theorem support_load {L S : Space} (h : Frame L) (hc : CriticalCore L S)
    {x y : Fin 12} (hy : y ∈ neighbors S x) {c : Block → Fin 12}
    {i : Fin 12} (hi : i ∈ used (S.erase {x,y}) c y)
    (P : Space) (hP : P ⊆ inc (S.erase {x,y}) x)
    (hHit : ∀ b ∈ P, ∃ z ∈ b.erase x, i ∈ used (S.erase {x,y}) c z) :
    P.card + 1 ≤ (support (S.erase {x,y}) c i).card := by
  classical
  let M := S.erase ({x,y} : Block)
  let U := support M c i
  have he := (pair_mem_of_neighbor hy).2
  have hxy := (pair_mem_of_neighbor hy).1.symm
  have hyU : y ∈ U := support_iff.mpr hi
  choose p hp hp' using hHit
  let f : Block → Fin 12 := fun b => if hb : b ∈ P then p b hb else x
  have hpt (b : Block) (hb : b ∈ P) :
      f b ∈ b.erase x ∧ f b ∈ U := by
    simpa only [f,dif_pos hb] using And.intro (hp b hb) (support_iff.mpr (hp' b hb))
  have hsub : P.image f ⊆ U.erase y := by
    intro z hz
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hz
    obtain ⟨hbM,hxb⟩ := mem_filter.mp (hP hb)
    obtain ⟨hzb,hzU⟩ := hpt b hb
    refine mem_erase.mpr ⟨fun heq => ?_,hzU⟩
    have he' : b = ({x,y} : Block) := frame_unique h
      (CriticalCore.sub hc (mem_of_mem_erase hbM)) (CriticalCore.sub hc he) hxy
      hxb (heq ▸ mem_of_mem_erase hzb) (mem_insert_self _ _)
      (mem_insert_of_mem (mem_singleton_self _))
    exact (mem_erase.mp hbM).1 he'
  have hfi : Set.InjOn f (P : Set Block) := by
    intro b hb a ha hba
    have hb' := mem_coe.mp hb
    have ha' := mem_coe.mp ha
    obtain ⟨hbM,hxb⟩ := mem_filter.mp (hP hb')
    obtain ⟨haM,hxa⟩ := mem_filter.mp (hP ha')
    have hzb := (hpt b hb').1
    have hza := (hpt a ha').1
    exact frame_unique h (CriticalCore.sub hc (mem_of_mem_erase hbM))
      (CriticalCore.sub hc (mem_of_mem_erase haM)) (mem_erase.mp hzb).1.symm hxb
      (mem_of_mem_erase hzb) hxa (hba.symm ▸ mem_of_mem_erase hza)
  have hcard := card_le_card hsub
  rw [card_image_of_injOn hfi] at hcard
  have heq := card_erase_add_one hyU
  change P.card + 1 ≤ U.card
  omega


private lemma neighbor_rev {S : Space} {x y : Fin 12} (h : y ∈ neighbors S x) :
    x ∈ neighbors S y := by
  obtain ⟨_,hyx,he⟩ := mem_filter.mp h
  rw [pair_comm x y] at he
  exact mem_filter.mpr ⟨mem_univ _,hyx.symm,he⟩

private lemma hit {L S : Space} (hc : CriticalCore L S)
    {x y : Fin 12} (hy : y ∈ neighbors S x) {c : Block → Fin 12}
    (hp : IsProper (S.erase {x,y}) c) {b : Block}
    (hb : b ∈ S.erase {x,y}) (hx : x ∈ b)
    {i : Fin 12} (hi : i ∈ free (S.erase {x,y}) c x)
    (hj : c b ∈ free (S.erase {x,y}) c y) :
    ∃ z ∈ b.erase x, i ∈ used (S.erase {x,y}) c z := by
  have hn : ¬ ∃ f : Block → Fin 12, IsProper (insert {x,y} (S.erase {x,y})) f := by
    rw [insert_erase (pair_mem_of_neighbor hy).2]
    exact CriticalCore.uncolorable hc
  obtain ⟨_,X,hXM,hcX,hxX,_,_,_,_,z,hzX,Z,hZM,hcZ,hzZ⟩ :=
    kempe_color_hits_partner_12 (pair_mem_of_neighbor hy).1.symm (notMem_erase _ _) hn hp
      (fun _ => free_spec hi) (fun _ => free_spec hj)
  have hX : X = b := used_inj hp x
    (mem_coe.mpr (mem_filter.mpr ⟨hXM,hxX⟩))
    (mem_coe.mpr (mem_filter.mpr ⟨hb,hx⟩)) hcX
  exact ⟨z,hX ▸ hzX,hcZ ▸ mem_used hZM hzZ⟩

private lemma unique_shared {M : Space} {c : Block → Fin 12} {x y k : Fin 12}
    (hC : used M c x ∩ used M c y = {k}) {b : Block} (hb : b ∈ M)
    (hx : x ∈ b) (hn : c b ≠ k) : c b ∈ free M c y := by
  refine mem_sdiff.mpr ⟨mem_univ _,fun hy => ?_⟩
  exact hn (mem_singleton.mp (hC ▸ mem_inter.mpr ⟨mem_used hb hx,hy⟩))

private lemma mem_pair_other {x z w : Fin 12} (h : w ∈ ({x,z} : Block)) (hne : w ≠ x) :
    w = z := mem_singleton.mp ((mem_insert.mp h).resolve_left hne)

private def Hits (M : Space) (c : Block → Fin 12) (x : Fin 12)
    (b : Block) (i : Fin 12) : Prop :=
  ∃ z ∈ b.erase x, i ∈ used M c z

private lemma hits_reverse {L S : Space} (hc : CriticalCore L S)
    {x y : Fin 12} (hy : y ∈ neighbors S x) {c : Block → Fin 12}
    (hp : IsProper (S.erase {x,y}) c) {b : Block}
    (hb : b ∈ S.erase {x,y}) (hyb : y ∈ b)
    {i : Fin 12} (hi : i ∈ free (S.erase {x,y}) c y)
    (hj : c b ∈ free (S.erase {x,y}) c x) :
    Hits (S.erase {x,y}) c y b i := by
  rw [← pair_comm y x] at hp hb hi hj ⊢
  exact hit hc (neighbor_rev hy) hp hb hyb hi hj

private lemma update_proper {M : Space} {c : Block → Fin 12} (hp : IsProper M c)
    {X : Block} {i : Fin 12} (hi : ∀ z ∈ X, i ∈ free M c z) :
    IsProper M (fun b => if b = X then i else c b) := by
  classical
  have havoid (b : Block) (hb : b ∈ M) (h : (X ∩ b).Nonempty) : c b ≠ i := by
    obtain ⟨v,hv⟩ := h
    exact free_spec (hi v (mem_inter.mp hv).1) hb (mem_inter.mp hv).2
  intro a ha b hb hab hint
  change (if a = X then i else c a) ≠ (if b = X then i else c b)
  by_cases haX : a = X
  · rw [if_pos haX, if_neg (haX ▸ hab).symm]
    exact (havoid b hb (haX ▸ hint)).symm
  · by_cases hbX : b = X
    · rw [if_neg haX, if_pos hbX]
      rw [inter_comm, hbX] at hint
      exact havoid a ha hint
    · simpa only [if_neg haX, if_neg hbX] using hp a ha b hb hab hint

private lemma endpoint_separate {L S : Space} (h : Frame L) (hc : CriticalCore L S)
    {x y : Fin 12} (hy : y ∈ neighbors S x) {b : Block}
    (hb : b ∈ S.erase {x,y}) (hx : x ∈ b) : y ∉ b := by
  intro hyb
  have he := (pair_mem_of_neighbor hy).2
  have hxy := (pair_mem_of_neighbor hy).1.symm
  exact (mem_erase.mp hb).1 (frame_unique h
    (CriticalCore.sub hc (mem_of_mem_erase hb)) (CriticalCore.sub hc he) hxy
    hx hyb (mem_insert_self _ _) (mem_insert_of_mem (mem_singleton_self _)))

/- If the shared block at the first endpoint can take a missing color, the
other shared block meets every color missing at its endpoint. The old shared
color also covers the first block in addition to its new first-step targets. -/
set_option maxHeartbeats 1000000 in
private lemma deficit_transfer {L S : Space} (h : Frame L) (hc : CriticalCore L S)
    {x y : Fin 12} (hy : y ∈ neighbors S x) {c : Block → Fin 12}
    {k : Fin 12} {X Y : Block} (hp : IsProper (S.erase {x,y}) c)
    (hxM : X ∈ S.erase {x,y}) (hyM : Y ∈ S.erase {x,y})
    (hxX : x ∈ X) (hyY : y ∈ Y) (hxk : c X = k) (hyk : c Y = k)
    (hk : used (S.erase {x,y}) c x ∩ used (S.erase {x,y}) c y = {k})
    {i : Fin 12} (hi : i ∈ free (S.erase {x,y}) c x)
    (hmiss : ¬ Hits (S.erase {x,y}) c x X i) :
    (∀ j ∈ free (S.erase {x,y}) c y, Hits (S.erase {x,y}) c y Y j) ∧
      deg (S.erase {x,y}) x + X.card ≤ (support (S.erase {x,y}) c k).card := by
  classical
  let M := S.erase ({x,y} : Block)
  have hik : i ≠ k := fun hh => free_spec hi hxM hxX (hxk.trans hh.symm)
  have hnY : Y ≠ X := fun hh => endpoint_separate h hc hy hxM hxX (hh ▸ hyY)
  let f : Block → Fin 12 := fun b => if b = X then i else c b
  have hfX : f X = i := if_pos rfl
  have hfY : f Y = k := (if_neg hnY).trans hyk
  have hf : IsProper M f := update_proper hp (fun z hz => by
    by_cases hzx : z = x
    · exact hzx.symm ▸ hi
    · exact mem_sdiff.mpr ⟨mem_univ _,fun hh => hmiss ⟨z,mem_erase.mpr ⟨hzx,hz⟩,hh⟩⟩)
  have hkfree : k ∈ free M f x := by
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    intro hused
    obtain ⟨b,hb,hbk⟩ := mem_image.mp hused
    by_cases hbX : b = X
    · exact hik (hfX.symm.trans (hbX ▸ hbk))
    · have hbc : c b = k := (if_neg hbX).symm.trans hbk
      exact hbX (used_inj hp x (mem_coe.mpr hb)
        (mem_coe.mpr (mem_filter.mpr ⟨hxM,hxX⟩)) (hbc.trans hxk.symm))
  have hjne (j : Fin 12) (hj : j ∈ free M c y) : j ≠ i ∧ j ≠ k := by
    refine ⟨fun hji => ?_, fun hjk => free_spec hj hyM hyY (hyk.trans hjk.symm)⟩
    rcases mem_union.mp (used_cover hc hy hp ▸ mem_univ i) with hu | hu
    · exact (mem_sdiff.mp hi).2 hu
    · exact (mem_sdiff.mp hj).2 (hji.symm ▸ hu)
  have hpres (z j : Fin 12) (hji : j ≠ i) (hjk : j ≠ k) :
      j ∈ used M f z ↔ j ∈ used M c z := by
    simp only [used,mem_image]
    constructor <;> rintro ⟨b,hb,hcol⟩ <;> refine ⟨b,hb,?_⟩
    · have hbX : b ≠ X := fun hh => hji ((hh ▸ hcol).symm.trans hfX)
      exact (if_neg hbX).symm.trans hcol
    · have hbX : b ≠ X := fun hh => hjk ((hh ▸ hcol).symm.trans hxk)
      exact (if_neg hbX).trans hcol
  constructor
  · intro j hj
    have hh := hjne j hj
    have hjf : j ∈ free M f y := mem_sdiff.mpr
      ⟨mem_univ _,fun hh' => (mem_sdiff.mp hj).2 ((hpres y j hh.1 hh.2).mp hh')⟩
    obtain ⟨z,hz,hu⟩ := hits_reverse hc hy hf hyM hyY hjf (hfY.symm ▸ hkfree)
    exact ⟨z,hz,(hpres z j hh.1 hh.2).mp hu⟩
  · let P := (inc M x).erase X
    have hhit (b : Block) (hb : b ∈ P) : Hits M f x b k := by
      obtain ⟨hbX,hb⟩ := mem_erase.mp hb
      obtain ⟨hbM,hxb⟩ := mem_filter.mp hb
      have hbk : c b ≠ k := fun hh => hbX (used_inj hp x (mem_coe.mpr hb)
        (mem_coe.mpr (mem_filter.mpr ⟨hxM,hxX⟩)) (hh.trans hxk.symm))
      have hbi : c b ≠ i := free_spec hi hbM hxb
      have hfree := unique_shared hk hbM hxb hbk
      have hfb : f b ∈ free M f y := by
        rw [show f b = c b from if_neg hbX]
        exact mem_sdiff.mpr ⟨mem_univ _,fun hh => (mem_sdiff.mp hfree).2
          ((hpres y (c b) hbi hbk).mp hh)⟩
      exact hit hc hy hf hbM hxb hkfree hfb
    have hload := support_load h hc hy (hfY ▸ mem_used (c := f) hyM hyY)
      P (erase_subset _ _) hhit
    have hPc : P.card + 1 = deg M x :=
      card_erase_add_one (mem_filter.mpr ⟨hxM,hxX⟩)
    have hsub : support M f k ⊆ support M c k := by
      intro z hz
      obtain ⟨b,hb,hfbk⟩ := mem_image.mp (support_iff.mp hz)
      have hbX : b ≠ X := fun hh => hik (hfX.symm.trans (hh ▸ hfbk))
      exact support_iff.mpr (mem_image.mpr ⟨b,hb,(if_neg hbX).symm.trans hfbk⟩)
    have hXS : X ⊆ support M c k := fun z hz => support_iff.mpr (hxk ▸ mem_used hxM hz)
    have hdis : Disjoint X (support M f k) := by
      rw [disjoint_left]
      intro z hz hs
      obtain ⟨b,hb,hbk⟩ := mem_image.mp (support_iff.mp hs)
      obtain ⟨hbM,hzb⟩ := mem_filter.mp hb
      have hbX : b ≠ X := fun hh => hik (hfX.symm.trans (hh ▸ hbk))
      exact hp b hbM X hxM hbX ⟨z,mem_inter.mpr ⟨hzb,hz⟩⟩
        ((if_neg hbX).symm.trans (hbk.trans hxk.symm))
    have hh := card_le_card (union_subset hXS hsub)
    rw [card_union_of_disjoint hdis] at hh
    change P.card + 1 ≤ (support M f k).card at hload
    change deg M x + X.card ≤ (support M c k).card
    omega

set_option maxHeartbeats 1200000 in
private lemma shared_volume {L S : Space} (h : Frame L) (hc : CriticalCore L S)
    {x y : Fin 12} (hy : y ∈ neighbors S x) (hdeg : deg S x + deg S y = 15)
    {c : Block → Fin 12} {k : Fin 12} {X Y : Block}
    (hp : IsProper (S.erase {x,y}) c)
    (hxM : X ∈ S.erase {x,y}) (hyM : Y ∈ S.erase {x,y})
    (hxX : x ∈ X) (hyY : y ∈ Y) (hxk : c X = k) (hyk : c Y = k)
    (hk : used (S.erase {x,y}) c x ∩ used (S.erase {x,y}) c y = {k})
    (extra : ℕ) (hext : extra ≤ 1)
    (hsatX : extra = 1 → ∀ i ∈ free (S.erase {x,y}) c x, Hits (S.erase {x,y}) c x X i)
    (hsatY : ∀ j ∈ free (S.erase {x,y}) c y, Hits (S.erase {x,y}) c y Y j) :
    let M := S.erase ({x,y} : Block)
    (free M c x).card * (deg M x + extra) +
      (free M c y).card * (deg M y + 1) + (support M c k).card + 2 ≤ volume S := by
  classical
  let e : Block := {x,y}
  let M := S.erase e
  let A := free M c x
  let B := free M c y
  let K : Block := {k}
  let P := (inc M x).erase X
  have he := (pair_mem_of_neighbor hy).2
  have hxy := (pair_mem_of_neighbor hy).1.symm
  have hdx := erase_degree he (mem_insert_self x {y})
  have hdy := erase_degree he (mem_insert_of_mem (mem_singleton_self y))
  have hxsize := free_size hp x
  have hysize := free_size hp y
  have hxk' := hxk ▸ mem_used (c := c) hxM hxX
  have hyk' := hyk ▸ mem_used (c := c) hyM hyY
  have hcov := used_cover hc hy hp
  have hAB : Disjoint A B := disjoint_left.mpr fun i hi hj => by
    rcases mem_union.mp (hcov.symm ▸ mem_univ i) with hx | hy
    · exact (mem_sdiff.mp hi).2 hx
    · exact (mem_sdiff.mp hj).2 hy
  have hABK : Disjoint (A ∪ B) K := disjoint_left.mpr fun i hab hik => by
    obtain rfl := mem_singleton.mp hik
    rcases mem_union.mp hab with hx | hy
    · exact (mem_sdiff.mp hx).2 hxk'
    · exact (mem_sdiff.mp hy).2 hyk'
  have hall : A ∪ B ∪ K = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_union_of_disjoint hABK,card_union_of_disjoint hAB,
      show K.card = 1 from card_singleton _,card_univ,Fintype.card_fin]
    change A.card + deg M x = 12 at hxsize
    change B.card + deg M y = 12 at hysize
    change deg M x + 1 = deg S x at hdx
    change deg M y + 1 = deg S y at hdy
    omega
  have hA (i : Fin 12) (hi : i ∈ A) : deg M x + extra ≤ (support M c i).card := by
    have hiY := (mem_union.mp (hcov.symm ▸ mem_univ i)).resolve_left (mem_sdiff.mp hi).2
    have hh (b : Block) (hb : b ∈ inc M x) (hbX : b ≠ X) : Hits M c x b i := by
      obtain ⟨hbM,hxb⟩ := mem_filter.mp hb
      have hbk : c b ≠ k := fun hbc => hbX (used_inj hp x (mem_coe.mpr hb)
        (mem_coe.mpr (mem_filter.mpr ⟨hxM,hxX⟩)) (hbc.trans hxk.symm))
      exact hit hc hy hp hbM hxb hi (unique_shared hk hbM hxb hbk)
    by_cases hzero : extra = 0
    · rw [hzero,add_zero]
      have hload := support_load h hc hy hiY P (erase_subset _ _) (fun b hb =>
        hh b (mem_of_mem_erase hb) (mem_erase.mp hb).1)
      have hPc : P.card + 1 = deg M x := card_erase_add_one (mem_filter.mpr ⟨hxM,hxX⟩)
      change P.card + 1 ≤ (support M c i).card at hload
      rwa [hPc] at hload
    · have hone : extra = 1 := by omega
      rw [hone]
      exact support_load h hc hy hiY (inc M x) (Subset.rfl) (fun b hb => by
        by_cases heq : b = X
        · exact heq ▸ hsatX hone i hi
        · exact hh b hb heq)
  have hB (i : Fin 12) (hi : i ∈ B) : deg M y + 1 ≤ (support M c i).card := by
    have hiX := (mem_union.mp (hcov.symm ▸ mem_univ i)).resolve_right (mem_sdiff.mp hi).2
    have hrev := neighbor_rev hy
    rw [← pair_comm y x] at hiX
    have hload := support_load h hc hrev hiX (inc M y) (by rw [pair_comm y x]) (fun b hb => by
      rw [pair_comm y x]
      obtain ⟨hbM,hyb⟩ := mem_filter.mp hb
      by_cases hbk : c b = k
      · have heq := used_inj hp y (mem_coe.mpr hb)
          (mem_coe.mpr (mem_filter.mpr ⟨hyM,hyY⟩)) (hbk.trans hyk.symm)
        exact heq ▸ hsatY i hi
      · exact hits_reverse hc hy hp hbM hyb hi (unique_shared
          (show used M c y ∩ used M c x = {k} by rwa [inter_comm]) hbM hyb hbk))
    rwa [pair_comm y x] at hload
  have hAs := sum_le_sum (s := A) (fun i hi => hA i hi)
  have hBs := sum_le_sum (s := B) (fun i hi => hB i hi)
  rw [sum_const,smul_eq_mul] at hAs hBs
  have hs := sum_support_card hp
  rw [← hall,sum_union hABK,sum_union hAB,show K = {k} from rfl,sum_singleton] at hs
  have hvol := add_sum_erase S (fun b => b.card) he
  rw [card_pair hxy] at hvol
  change 2 + ∑ b ∈ M, b.card = volume S at hvol
  change (∑ i ∈ A, (support M c i).card) + (∑ i ∈ B, (support M c i).card) +
    (support M c k).card = ∑ b ∈ M, b.card at hs
  change A.card * (deg M x + extra) + B.card * (deg M y + 1) + (support M c k).card + 2 ≤ _
  omega

set_option maxHeartbeats 1000000 in
private lemma deficit_impossible {L S : Space} (h : Frame L) (hc : CriticalCore L S)
    {x y : Fin 12} (hy : y ∈ neighbors S x)
    (hdeg : (deg S x = 8 ∧ deg S y = 7) ∨ (deg S x = 7 ∧ deg S y = 8))
    {c : Block → Fin 12} {k : Fin 12} {X Y : Block}
    (hp : IsProper (S.erase {x,y}) c)
    (hxM : X ∈ S.erase {x,y}) (hyM : Y ∈ S.erase {x,y})
    (hxX : x ∈ X) (hyY : y ∈ Y) (hxk : c X = k) (hyk : c Y = k)
    (hk : used (S.erase {x,y}) c x ∩ used (S.erase {x,y}) c y = {k})
    {i : Fin 12} (hi : i ∈ free (S.erase {x,y}) c x)
    (hmiss : ¬ Hits (S.erase {x,y}) c x X i) : False := by
  let M := S.erase ({x,y} : Block)
  obtain ⟨hsat,hload⟩ := deficit_transfer h hc hy hp hxM hyM hxX hyY hxk hyk hk hi hmiss
  have hsum : deg S x + deg S y = 15 := by rcases hdeg with hdeg | hdeg <;> omega
  have hvol := shared_volume h hc hy hsum hp hxM hyM hxX hyY hxk hyk hk 0 (by decide)
    (by omega) hsat
  have he := (pair_mem_of_neighbor hy).2
  have hdx : deg M x + 1 = deg S x := erase_degree he (mem_insert_self x {y})
  have hdy : deg M y + 1 = deg S y :=
    erase_degree he (mem_insert_of_mem (mem_singleton_self y))
  have ha : (free M c x).card + deg M x = 12 := free_size hp x
  have hb : (free M c y).card + deg M y = 12 := free_size hp y
  have hX := Frame.size h X (CriticalCore.sub hc (mem_of_mem_erase hxM))
  have hcap := CriticalCore.volume_le hc
  change (free M c x).card * (deg M x + 0) +
    (free M c y).card * (deg M y + 1) + (support M c k).card + 2 ≤ _ at hvol
  change deg M x + X.card ≤ (support M c k).card at hload
  rcases hdeg with ⟨hx,hy⟩ | ⟨hx,hy⟩
  · have h1 : (free M c x).card = 5 := by omega
    have h2 : (free M c y).card = 6 := by omega
    rw [h1,h2] at hvol
    omega
  · have h1 : (free M c x).card = 6 := by omega
    have h2 : (free M c y).card = 5 := by omega
    rw [h1,h2] at hvol
    omega

set_option maxHeartbeats 1100000 in
theorem no_eight_seven {L S : Space} (h : Frame L) (hc : CriticalCore L S)
    {x y : Fin 12} (hy : y ∈ neighbors S x) (hx : deg S x = 8) (hy7 : deg S y = 7) :
    False := by
  classical
  let e : Block := {x,y}
  let M := S.erase e
  have he := (pair_mem_of_neighbor hy).2
  obtain ⟨c,hp⟩ := CriticalCore.erase_colorable hc e he
  obtain ⟨k,hk⟩ := one_shared hc hy (by omega : deg S x + deg S y = 15) hp
  have hkm : k ∈ used M c x ∩ used M c y := hk.symm ▸ mem_singleton_self k
  obtain ⟨hkx,hky⟩ := mem_inter.mp hkm
  obtain ⟨X,hX,hxk⟩ := mem_image.mp hkx
  obtain ⟨Y,hY,hyk⟩ := mem_image.mp hky
  obtain ⟨hxM,hxX⟩ := mem_filter.mp hX
  obtain ⟨hyM,hyY⟩ := mem_filter.mp hY
  have hsatX (i : Fin 12) (hi : i ∈ free M c x) : Hits M c x X i := by
    by_contra hf
    exact deficit_impossible h hc hy (Or.inl ⟨hx,hy7⟩) hp hxM hyM hxX hyY hxk hyk hk hi hf
  have hsatY (i : Fin 12) (hi : i ∈ free M c y) : Hits M c y Y i := by
    by_contra hf
    have hrev := neighbor_rev hy
    refine deficit_impossible h hc hrev (Or.inr ⟨hy7,hx⟩) (by rwa [pair_comm y x])
      (by rwa [pair_comm y x]) (by rwa [pair_comm y x]) hyY hxX hyk hxk ?_ (i := i) ?_ ?_
    · rw [pair_comm y x, inter_comm]
      exact hk
    · rwa [pair_comm y x]
    · rwa [pair_comm y x]
  have hvol := shared_volume h hc hy (by omega : deg S x + deg S y = 15)
    hp hxM hyM hxX hyY hxk hyk hk 1 (by decide) (fun _ => hsatX) hsatY
  have hdx : deg M x + 1 = deg S x := erase_degree he (mem_insert_self x {y})
  have hdy : deg M y + 1 = deg S y :=
    erase_degree he (mem_insert_of_mem (mem_singleton_self y))
  have ha : (free M c x).card + deg M x = 12 := free_size hp x
  have hb : (free M c y).card + deg M y = 12 := free_size hp y
  have h1 : (free M c x).card = 5 := by omega
  have h2 : (free M c y).card = 6 := by omega
  have h3 : 2 ≤ (support M c k).card := by
    have hs : X ⊆ support M c k := fun z hz => support_iff.mpr (hxk ▸ mem_used hxM hz)
    exact (Frame.size h X (CriticalCore.sub hc (mem_of_mem_erase hxM))).trans (card_le_card hs)
  have hcap := CriticalCore.volume_le hc
  change (free M c x).card * (deg M x + 1) +
    (free M c y).card * (deg M y + 1) + (support M c k).card + 2 ≤ _ at hvol
  rw [h1,h2] at hvol
  omega


/-- A color with minimum support meets each required block at exactly one point
away from the first endpoint. -/
private lemma no_double_hit {L S : Space} (h : Frame L) (hc : CriticalCore L S)
    {x y : Fin 12} (hy : y ∈ neighbors S x) {c : Block → Fin 12}
    {i : Fin 12} (hi : i ∈ used (S.erase {x,y}) c y)
    (hh : ∀ b ∈ inc (S.erase {x,y}) x, Hits (S.erase {x,y}) c x b i)
    (hcard : (support (S.erase {x,y}) c i).card = deg (S.erase {x,y}) x + 1)
    {b : Block} (hb : b ∈ inc (S.erase {x,y}) x)
    {z w : Fin 12} (hz : z ∈ b.erase x) (hw : w ∈ b.erase x)
    (hzi : i ∈ used (S.erase {x,y}) c z) (hwi : i ∈ used (S.erase {x,y}) c w) : z = w := by
  classical
  let M := S.erase ({x,y} : Block)
  let U := support M c i
  let I := inc M x
  by_contra hne
  have hpt (a : Block) (ha : a ∈ I) : ∃ v ∈ a.erase x, v ∈ U ∧ v ≠ w := by
    by_cases hab : a = b
    · exact ⟨z,hab.symm ▸ hz,support_iff.mpr hzi,hne⟩
    · obtain ⟨v,hv,hvi⟩ := hh a ha
      refine ⟨v,hv,support_iff.mpr hvi,fun hvw => ?_⟩
      have ha' := mem_filter.mp ha
      have hb' := mem_filter.mp hb
      exact hab (frame_unique h (CriticalCore.sub hc (mem_of_mem_erase ha'.1))
        (CriticalCore.sub hc (mem_of_mem_erase hb'.1)) (mem_erase.mp hv).1.symm
        ha'.2 (mem_of_mem_erase hv) hb'.2 (hvw.symm ▸ mem_of_mem_erase hw))
  choose f hf hf' using hpt
  let g : Block → Fin 12 := fun a => if ha : a ∈ I then f a ha else x
  have hg (a : Block) (ha : a ∈ I) : g a ∈ a.erase x ∧ g a ∈ U ∧ g a ≠ w := by
    simpa only [g,dif_pos ha] using And.intro (hf a ha) (hf' a ha)
  have hfi : Set.InjOn g (I : Set Block) := by
    intro a ha b hb hab
    have ha' := mem_filter.mp (mem_coe.mp ha)
    have hb' := mem_filter.mp (mem_coe.mp hb)
    have hga := (hg a (mem_coe.mp ha)).1
    have hgb := (hg b (mem_coe.mp hb)).1
    exact frame_unique h (CriticalCore.sub hc (mem_of_mem_erase ha'.1))
      (CriticalCore.sub hc (mem_of_mem_erase hb'.1)) (mem_erase.mp hga).1.symm
      ha'.2 (mem_of_mem_erase hga) hb'.2 (hab.symm ▸ mem_of_mem_erase hgb)
  have hwy : w ≠ y := fun heq => endpoint_separate h hc hy (mem_filter.mp hb).1
    (mem_filter.mp hb).2 (heq ▸ mem_of_mem_erase hw)
  have hsub : I.image g ⊆ (U.erase y).erase w := by
    intro v hv
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
    obtain ⟨hga,hgu,hgw⟩ := hg a ha
    have ha' := mem_filter.mp ha
    exact mem_erase.mpr ⟨hgw,mem_erase.mpr ⟨fun heq =>
      endpoint_separate h hc hy ha'.1 ha'.2 (heq ▸ mem_of_mem_erase hga),hgu⟩⟩
  have hle := card_le_card hsub
  rw [card_image_of_injOn hfi,card_erase_of_mem
    (mem_erase.mpr ⟨hwy,support_iff.mpr hwi⟩),card_erase_of_mem (support_iff.mpr hi)] at hle
  change deg M x ≤ U.card - 1 - 1 at hle
  change U.card = deg M x + 1 at hcard
  have hi0 : 0 < deg M x := card_pos.mpr ⟨b,hb⟩
  omega

private lemma pair_swap {M : Space} {c : Block → Fin 12} (hp : IsProper M c)
    {X Y : Block} (_hX : X ∈ M) (_hY : Y ∈ M) (hXY : X ≠ Y)
    (hcolor : c X ≠ c Y)
    (hAX : ∀ b ∈ M, c b = c Y → (X ∩ b).Nonempty → b = Y)
    (hBY : ∀ b ∈ M, c b = c X → (Y ∩ b).Nonempty → b = X) :
    IsProper M (fun b => if b = X then c Y else if b = Y then c X else c b) := by
  classical
  intro a ha b hb hab hint
  change (if a = X then c Y else if a = Y then c X else c a) ≠
    (if b = X then c Y else if b = Y then c X else c b)
  by_cases haX : a = X
  · subst a
    rw [if_pos rfl,if_neg hab.symm]
    by_cases hbY : b = Y
    · rwa [if_pos hbY, ne_comm]
    · rw [if_neg hbY]
      exact fun heq => hbY (hAX b hb heq.symm hint)
  · by_cases haY : a = Y
    · subst a
      rw [if_neg hXY.symm,if_pos rfl]
      by_cases hbX : b = X
      · rwa [if_pos hbX]
      · rw [if_neg hbX,if_neg hab.symm]
        exact fun heq => hbX (hBY b hb heq.symm hint)
    · rw [if_neg haX,if_neg haY]
      by_cases hbX : b = X
      · subst b
        rw [if_pos rfl]
        exact fun heq => haY (hAX a ha heq (inter_comm a X ▸ hint))
      · by_cases hbY : b = Y
        · subst b
          rw [if_neg hXY.symm,if_pos rfl]
          exact fun heq => haX (hBY a ha heq (inter_comm a Y ▸ hint))
        · rw [if_neg hbX,if_neg hbY]
          exact hp a ha b hb hab hint

private lemma support_swap {M : Space} {c : Block → Fin 12} {X Y : Block}
    (hX : X ∈ M) (hY : Y ∈ M) (hXY : X ≠ Y) (hcolor : c X ≠ c Y)
    (hp : IsProper M c)
    (hf : IsProper M (fun b => if b = X then c Y else if b = Y then c X else c b)) :
    (support M (fun b => if b = X then c Y else if b = Y then c X else c b) (c X)).card +
      X.card = (support M c (c X)).card + Y.card := by
  classical
  let T := (M.filter fun b => c b = c X).erase X
  let f : Block → Fin 12 := fun b => if b = X then c Y else if b = Y then c X else c b
  have hfib : M.filter (fun b => f b = c X) = insert Y T := by
    ext b
    by_cases hbX : b = X
    · subst b
      simp [f,T,hXY,hcolor.symm]
    · by_cases hbY : b = Y
      · subst b
        simp [f,hY,hXY.symm]
      · simp [f,T,hbX,hbY]
  have hcold : M.filter (fun b => c b = c X) = insert X T :=
    (insert_erase (mem_filter.mpr ⟨hX,rfl⟩ : X ∈ M.filter (fun b => c b = c X))).symm
  change (support M f (c X)).card + X.card = _
  rw [support_card hp, support_card (show IsProper M f from hf), hcold, hfib,
    sum_insert (show X ∉ T from notMem_erase _ _),
    sum_insert (show Y ∉ T from fun hn => hcolor ((mem_filter.mp (mem_of_mem_erase hn)).2.symm))]
  omega

private lemma tight_palettes {L S : Space} (hc : CriticalCore L S)
    {x y : Fin 12} (hy : y ∈ neighbors S x) (hx8 : deg S x = 8) (hy6 : deg S y = 6)
    {c : Block → Fin 12} (hp : IsProper (S.erase {x,y}) c) :
    let M := S.erase ({x,y} : Block)
    let A := used M c y
    let B := used M c x
    A ∪ B = univ ∧ Disjoint A B ∧ A.card = 5 ∧ B.card = 7 ∧
      A = free M c x ∧ B = free M c y := by
  let M := S.erase ({x,y} : Block)
  let A := used M c y
  let B := used M c x
  have hcov : A ∪ B = univ := by rw [union_comm]; exact used_cover hc hy hp
  have he := (pair_mem_of_neighbor hy).2
  have ha : A.card = 5 := by
    have hd := erase_degree he (mem_insert_of_mem (mem_singleton_self y))
    change deg M y + 1 = _ at hd
    rw [show A.card = deg M y from card_used hp y]
    omega
  have hb : B.card = 7 := by
    have hd := erase_degree he (mem_insert_self x {y})
    change deg M x + 1 = _ at hd
    rw [show B.card = deg M x from card_used hp x]
    omega
  have hdis : Disjoint A B := by
    have h := card_union_add_card_inter A B
    rw [hcov, card_univ,Fintype.card_fin,ha,hb] at h
    exact disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
  refine ⟨hcov,hdis,ha,hb,?_,?_⟩
  · ext j
    change j ∈ A ↔ j ∈ univ \ B
    simp only [mem_sdiff,mem_univ,true_and]
    exact ⟨fun h => fun hj => disjoint_left.mp hdis h hj,
      fun h => (mem_union.mp (hcov.symm ▸ mem_univ j)).resolve_right h⟩
  · ext j
    change j ∈ B ↔ j ∈ univ \ A
    simp only [mem_sdiff,mem_univ,true_and]
    exact ⟨fun h => fun hj => disjoint_left.mp hdis hj h,
      fun h => (mem_union.mp (hcov.symm ▸ mem_univ j)).resolve_left h⟩

private lemma tight_hits {L S : Space} (hc : CriticalCore L S)
    {x y : Fin 12} (hy : y ∈ neighbors S x) {c : Block → Fin 12}
    (hp : IsProper (S.erase {x,y}) c)
    (ha : used (S.erase {x,y}) c y = free (S.erase {x,y}) c x)
    (hb : used (S.erase {x,y}) c x = free (S.erase {x,y}) c y) :
    (∀ i ∈ used (S.erase {x,y}) c y, ∀ b ∈ inc (S.erase {x,y}) x, Hits (S.erase {x,y}) c x b i) ∧
    (∀ i ∈ used (S.erase {x,y}) c x, ∀ b ∈ inc (S.erase {x,y}) y, Hits (S.erase {x,y}) c y b i) := by
  constructor
  · intro i hi b h
    exact hit hc hy hp (mem_filter.mp h).1 (mem_filter.mp h).2
      (ha ▸ hi) (hb ▸ mem_used (mem_filter.mp h).1 (mem_filter.mp h).2)
  · intro i hi b h
    exact hits_reverse hc hy hp (mem_filter.mp h).1 (mem_filter.mp h).2
      (hb ▸ hi) (ha ▸ mem_used (mem_filter.mp h).1 (mem_filter.mp h).2)

private lemma tight_loads {L S : Space} (h : Frame L) (hc : CriticalCore L S)
    {x y : Fin 12} (hy : y ∈ neighbors S x) (hx8 : deg S x = 8) (hy6 : deg S y = 6)
    {c : Block → Fin 12} (hp : IsProper (S.erase {x,y}) c) :
    (∀ i ∈ used (S.erase {x,y}) c y, 8 ≤ (support (S.erase {x,y}) c i).card) ∧
    (∀ i ∈ used (S.erase {x,y}) c x, 6 ≤ (support (S.erase {x,y}) c i).card) := by
  let M := S.erase ({x,y} : Block)
  obtain ⟨_,_,ha,hb,heqa,heqb⟩ := tight_palettes hc hy hx8 hy6 hp
  obtain ⟨hha,hhb⟩ := tight_hits hc hy hp heqa heqb
  have hdx : deg M x + 1 = 8 := by rw [← card_used hp x, hb]
  have hdy : deg M y + 1 = 6 := by rw [← card_used hp y, ha]
  constructor
  · intro i hi
    have hl := support_load h hc hy hi (inc M x) (Subset.rfl) (hha i hi)
    exact hdx ▸ hl
  · intro i hi
    have hrev := neighbor_rev hy
    have hi' : i ∈ used (S.erase {y,x}) c x := by rwa [pair_comm y x]
    have hl := support_load h hc hrev hi' (inc M y) (by rw [pair_comm y x]) (fun b hb => by
      rw [pair_comm y x]
      exact hhb i hi b hb)
    rw [pair_comm y x] at hl
    exact hdy ▸ hl

/- Two minimum-support colors that meet on their endpoint blocks can exchange
colors on those blocks. The new support bound requires a size difference of two. -/
set_option maxHeartbeats 850000 in
private lemma tight_meeting {L S : Space} (h : Frame L) (hc : CriticalCore L S)
    {x y : Fin 12} (hy : y ∈ neighbors S x) (hx8 : deg S x = 8) (hy6 : deg S y = 6)
    {c : Block → Fin 12} (hp : IsProper (S.erase {x,y}) c) {X Y : Block}
    (hx : X ∈ inc (S.erase {x,y}) x) (hy' : Y ∈ inc (S.erase {x,y}) y)
    (hint : (X ∩ Y).Nonempty)
    (hXmass : (support (S.erase {x,y}) c (c X)).card = 6)
    (hYmass : (support (S.erase {x,y}) c (c Y)).card = 8) :
    X.card + 2 ≤ Y.card := by
  classical
  let M := S.erase ({x,y} : Block)
  obtain ⟨_,hd,ha,hb,heqa,heqb⟩ := tight_palettes hc hy hx8 hy6 hp
  obtain ⟨hha,hhb⟩ := tight_hits hc hy hp heqa heqb
  have hdx : deg M x + 1 = 8 := by rw [← card_used hp x, hb]
  have hdy : deg M y + 1 = 6 := by rw [← card_used hp y, ha]
  obtain ⟨hXM,hxX⟩ := mem_filter.mp hx
  obtain ⟨hYM,hyY⟩ := mem_filter.mp hy'
  have hyX := endpoint_separate h hc hy hXM hxX
  have hxY : x ∉ Y := endpoint_separate h hc (neighbor_rev hy)
    (by rwa [pair_comm y x]) hyY
  have hXY : X ≠ Y := fun he => hxY (he ▸ hxX)
  have hcX := mem_used (c := c) hXM hxX
  have hcY := mem_used (c := c) hYM hyY
  have hdif : c X ≠ c Y := fun he => disjoint_left.mp hd hcY (he ▸ hcX)
  obtain ⟨z,hz⟩ := hint
  obtain ⟨hzX,hzY⟩ := mem_inter.mp hz
  have hAX (b : Block) (hb : b ∈ M) (hbc : c b = c Y) (hm : (X ∩ b).Nonempty) : b = Y := by
    obtain ⟨w,hw⟩ := hm
    obtain ⟨hwX,hwb⟩ := mem_inter.mp hw
    have hwx : w ≠ x := fun he =>
      free_spec (heqa ▸ hcY) hb (he ▸ hwb) hbc
    have hwz := no_double_hit h hc hy hcY (hha _ hcY) (by rw [hYmass]; exact hdx.symm)
      hx (mem_erase.mpr ⟨hwx,hwX⟩) (mem_erase.mpr ⟨fun he => hxY (he ▸ hzY),hzX⟩)
      (hbc ▸ mem_used hb hwb) (mem_used hYM hzY)
    by_contra hn
    exact hp b hb Y hYM hn ⟨z,mem_inter.mpr ⟨hwz ▸ hwb,hzY⟩⟩ hbc
  have hBY (b : Block) (hb : b ∈ M) (hbc : c b = c X) (hm : (Y ∩ b).Nonempty) : b = X := by
    obtain ⟨w,hw⟩ := hm
    obtain ⟨hwY,hwb⟩ := mem_inter.mp hw
    have hwy : w ≠ y := fun he => free_spec (heqb ▸ hcX) hb (he ▸ hwb) hbc
    have hrev := neighbor_rev hy
    have hrevM : S.erase ({y,x} : Block) = M := by rw [pair_comm y x]
    have hwz := no_double_hit (c := c) (i := c X) h hc hrev
      (hrevM.symm ▸ hcX) (hrevM.symm ▸ hhb _ hcX)
      (by rw [hrevM,hXmass]; exact hdy.symm)
      (hrevM.symm ▸ hy') (mem_erase.mpr ⟨hwy,hwY⟩)
      (mem_erase.mpr ⟨fun he => hyX (he ▸ hzX),hzY⟩)
      (hrevM.symm ▸ (hbc ▸ mem_used hb hwb)) (hrevM.symm ▸ mem_used hXM hzX)
    by_contra hn
    exact hp b hb X hXM hn ⟨z,mem_inter.mpr ⟨hwz ▸ hwb,hzX⟩⟩ hbc
  let f : Block → Fin 12 := fun b => if b = X then c Y else if b = Y then c X else c b
  have hf : IsProper M f := pair_swap hp hXM hYM hXY hdif hAX hBY
  have hfY : f Y = c X := by simp [f,hXY.symm]
  have hfload := (tight_loads h hc hy hx8 hy6 hf).1 (c X) (hfY ▸ mem_used (c := f) hYM hyY)
  have hmass := support_swap hXM hYM hXY hdif hp hf
  change (support M f (c X)).card + X.card = (support M c (c X)).card + Y.card at hmass
  change 8 ≤ (support M f (c X)).card at hfload
  change (support M c (c X)).card = 6 at hXmass
  omega

set_option maxHeartbeats 900000 in
private lemma tight_excess {L S : Space} (h : Frame L) (hc : CriticalCore L S)
    {x y : Fin 12} (hy : y ∈ neighbors S x) (hx8 : deg S x = 8) (hy6 : deg S y = 6)
    {c : Block → Fin 12} (hp : IsProper (S.erase {x,y}) c) :
    let M := S.erase ({x,y} : Block)
    let A := used M c y
    let D := univ.filter fun i => (if i ∈ A then 8 else 6) < (support M c i).card
    84 + D.card ≤ volume S := by
  classical
  let e : Block := {x,y}
  let M := S.erase e
  let A := used M c y
  let B := used M c x
  let base : Fin 12 → ℕ := fun i => if i ∈ A then 8 else 6
  let D : Block := univ.filter fun i => base i < (support M c i).card
  obtain ⟨hcovers,hdis,ha,hb,_,_⟩ := tight_palettes hc hy hx8 hy6 hp
  obtain ⟨hla,hlb⟩ := tight_loads h hc hy hx8 hy6 hp
  have hbase : ∑ i : Fin 12, base i = 82 := by
    rw [← hcovers,sum_union hdis]
    have h1 : ∑ i ∈ A, base i = 8 * A.card := by
      calc
        _ = ∑ _i ∈ A, 8 := sum_congr rfl fun i hi => if_pos hi
        _ = _ := by simp [Nat.mul_comm]
    have h2 : ∑ i ∈ B, base i = 6 * B.card := by
      calc
        _ = ∑ _i ∈ B, 6 :=
          sum_congr rfl fun i hi => if_neg fun hj => disjoint_left.mp hdis hj hi
        _ = _ := by simp [Nat.mul_comm]
    rw [h1,h2,ha,hb]
  have hpoint (i : Fin 12) : base i + (if i ∈ D then 1 else 0) ≤ (support M c i).card := by
    have hl : base i ≤ (support M c i).card := by
      by_cases ha' : i ∈ A
      · simpa only [base,if_pos ha'] using hla i ha'
      · have hb' := (mem_union.mp (hcovers.symm ▸ mem_univ i)).resolve_left ha'
        simpa only [base,if_neg ha'] using hlb i hb'
    by_cases hd : i ∈ D
    · rw [if_pos hd]
      exact (mem_filter.mp hd).2
    · simpa only [if_neg hd,add_zero] using hl
  have hsum := sum_le_sum (s := (univ : Block)) (fun i _ => hpoint i)
  rw [sum_add_distrib,hbase,sum_boole,sum_support_card hp] at hsum
  simp only [filter_mem_eq_inter,univ_inter,Nat.cast_id] at hsum
  have hvol := add_sum_erase S (fun b => b.card) (pair_mem_of_neighbor hy).2
  rw [card_pair (pair_mem_of_neighbor hy).1.symm] at hvol
  change 2 + (∑ i ∈ M, i.card) = volume S at hvol
  change 82 + D.card ≤ (∑ i ∈ M, i.card) at hsum
  change 84 + D.card ≤ volume S
  omega

private def quads (L : Space) : Space := L.filter fun b => b.card = 4

private lemma dense_full {L S : Space} (h : Frame L) (hc : CriticalCore L S)
    (hv : 84 ≤ volume S) : S = L ∧ (85 ≤ volume S → (quads L).card ≤ 1) := by
  have hq : 1 ≤ (quads L).card := by
    obtain ⟨b,hb,h4⟩ := Frame.has_four h
    exact card_pos.mpr ⟨b,mem_filter.mpr ⟨hb,h4⟩⟩
  have hcount := (counts h).2.2
  change 2 * volume L + (quads L).card = 3 * L.card + 66 at hcount
  have hcard := Frame.card_le h
  have hmono : volume S ≤ volume L :=
    sum_le_sum_of_subset_of_nonneg (CriticalCore.sub hc) fun _ _ _ => Nat.zero_le _
  refine ⟨?_,by omega⟩
  by_contra heq
  obtain ⟨b,hbL,hbS⟩ := not_subset.mp
    (fun hSL : L ⊆ S => heq (Subset.antisymm (CriticalCore.sub hc) hSL))
  have hvol : (∑ b ∈ insert b S, b.card) ≤ volume L :=
    sum_le_sum_of_subset_of_nonneg (insert_subset hbL (CriticalCore.sub hc))
      fun _ _ _ => Nat.zero_le _
  rw [sum_insert hbS] at hvol
  change b.card + volume S ≤ volume L at hvol
  have hb2 := Frame.size h b hbL
  omega

private lemma pair_degree_full {L : Space} (h : Frame L) (y : Fin 12) :
    11 + (inc (E2 L) y).card = 2 * deg L y + (inc (quads L) y).card := by
  have hL : IsLinSpace L := IsLinSpace.mk (Frame.size h) (Frame.linear h) (Frame.cover h)
  have hsum : ∑ b ∈ inc L y, (b.card - 1) = 11 := sum_inc_card_sub_one_eq_11 hL y
  have heq (b : Block) (hb : b ∈ inc L y) :
      (b.card - 1) + (if b.card = 2 then 1 else 0) =
        2 + (if b.card = 4 then 1 else 0) := by
    have hbL := (mem_filter.mp hb).1
    have := Frame.size h b hbL
    have := Frame.size_le h b hbL
    interval_cases b.card <;> decide
  have hh := sum_congr rfl heq
  simp only [sum_add_distrib,sum_const,smul_eq_mul,sum_boole,hsum] at hh
  have h2 : (inc L y).filter (fun b => b.card = 2) = inc (E2 L) y := by
    ext b
    simp only [inc,E2,mem_filter]
    tauto
  have h4 : (inc L y).filter (fun b => b.card = 4) = inc (quads L) y := by
    ext b
    simp only [inc,quads,mem_filter]
    tauto
  rw [h2,h4] at hh
  change 11 + (inc (E2 L) y).card = deg L y * 2 + (inc (quads L) y).card at hh
  omega

private lemma crossing_block {L : Space} (h : Frame L) {x y u : Fin 12}
    (hxu : x ≠ u) (hyu : y ≠ u) :
    ∃ b ∈ inc (L.erase {x,y}) y, u ∈ b := by
  obtain ⟨b,hb,hyb,hub⟩ := Frame.cover h y u hyu
  have hbe : b ≠ ({x,y} : Block) := by
    intro heq
    exact hyu (mem_pair_other (heq ▸ hub) hxu.symm).symm
  exact ⟨b,mem_filter.mpr ⟨mem_erase.mpr ⟨hbe,hb⟩,hyb⟩,hub⟩

/- There is room for at most one color above its minimum support. Four or more
pair partners at the degree-eight point force incompatible uses of this color
or more space on four-point blocks than the frame allows. -/
set_option maxHeartbeats 1800000 in
theorem no_eight_six {L S : Space} (h : Frame L) (hc : CriticalCore L S)
    {x y : Fin 12} (hy : y ∈ neighbors S x) (hx8 : deg S x = 8) (hy6 : deg S y = 6) :
    False := by
  classical
  obtain ⟨c₀,hp₀⟩ := CriticalCore.erase_colorable hc _ (pair_mem_of_neighbor hy).2
  have hv₀ := tight_excess h hc hy hx8 hy6 hp₀
  have ⟨hf,hqcap⟩ := dense_full h hc (by omega : 84 ≤ volume S)
  subst S
  let e : Block := {x,y}
  let M := L.erase e
  let N := (neighbors L x).erase y
  let A := used M c₀ y
  let B := used M c₀ x
  let D : Block := univ.filter fun i => (if i ∈ A then 8 else 6) < (support M c₀ i).card
  have hp : IsProper M c₀ := hp₀
  have he := (pair_mem_of_neighbor hy).2
  have hxy := (pair_mem_of_neighbor hy).1.symm
  obtain ⟨_,hdis,_,_,_,_⟩ := tight_palettes hc hy hx8 hy6 hp
  obtain ⟨hla,hlb⟩ := tight_loads h hc hy hx8 hy6 hp
  have hcap := CriticalCore.volume_le hc
  have hv : 84 + D.card ≤ volume L := hv₀
  have hD : D.card ≤ 1 := by omega
  have eq_bad (i j : Fin 12) (hi : i ∈ D) (hj : j ∈ D) : i = j :=
    card_le_one.mp hD i hi j hj
  have hqone (i : Fin 12) (hi : i ∈ D) : (quads L).card ≤ 1 := by
    have hh := card_pos.mpr ⟨i,hi⟩
    exact hqcap (by omega)
  have hN : 4 ≤ N.card := by
    change 4 ≤ ((neighbors L x).erase y).card
    rw [card_erase_of_mem hy, show (neighbors L x).card = deg (E2 L) x from g2_nbr_card_eq_deg x]
    have hh := CriticalCore.two_degree_lower hc x
    omega
  have hcommon (u : Fin 12) (hu : u ∈ N) : u ∉ neighbors L y := by
    intro h'
    exact E19H4CommonKempe.tight_triangle hc hxy he
      (mem_inter.mpr ⟨mem_of_mem_erase hu,h'⟩) (by omega : deg L x + deg L y = 14)
  have hn' (u : Fin 12) (hu : u ∈ N) : u ≠ x ∧ u ≠ y :=
    ⟨(pair_mem_of_neighbor (mem_of_mem_erase hu)).1,(mem_erase.mp hu).1⟩
  have hsp (u : Fin 12) (hu : u ∈ N) : ({x,u} : Block) ∈ inc M x :=
    mem_filter.mpr ⟨spoke_mem (mem_of_mem_erase hu) (hn' u hu).2,mem_insert_self _ _⟩
  have hiA (Y : Block) (hY : Y ∈ inc M y) : c₀ Y ∈ A :=
    mem_used (mem_filter.mp hY).1 (mem_filter.mp hY).2
  have hiB (X : Block) (hX : X ∈ inc M x) : c₀ X ∈ B :=
    mem_used (mem_filter.mp hX).1 (mem_filter.mp hX).2
  have hbad (X Y : Block) (hX : X ∈ inc M x) (hY : Y ∈ inc M y)
      (hm : (X ∩ Y).Nonempty) (hsize : Y.card < X.card + 2) :
      c₀ X ∈ D ∨ c₀ Y ∈ D := by
    by_contra! hh
    have hAX : c₀ X ∉ A := fun ha => disjoint_left.mp hdis ha (hiB X hX)
    have hBex : ¬ 6 < (support M c₀ (c₀ X)).card := by
      intro hn
      exact hh.1 (mem_filter.mpr ⟨mem_univ _,(if_neg hAX).symm ▸ hn⟩)
    have hAex : ¬ 8 < (support M c₀ (c₀ Y)).card := by
      intro hn
      exact hh.2 (mem_filter.mpr ⟨mem_univ _,(if_pos (hiA Y hY)).symm ▸ hn⟩)
    have hXmass := le_antisymm (Nat.le_of_not_gt hBex) (hlb _ (hiB X hX))
    have hYmass := le_antisymm (Nat.le_of_not_gt hAex) (hla _ (hiA Y hY))
    exact (not_lt_of_ge (tight_meeting h hc hy hx8 hy6 hp hX hY hm hXmass hYmass)) hsize
  have hcross (u : Fin 12) (hu : u ∈ N) : ∃ Y ∈ inc M y, u ∈ Y :=
    crossing_block h (hn' u hu).1.symm (hn' u hu).2.symm
  have hbad_cross (u : Fin 12) (hu : u ∈ N)
      (Y : Block) (hY : Y ∈ inc M y) (huY : u ∈ Y) (hlt : Y.card < 4) :
      c₀ {x,u} ∈ D ∨ c₀ Y ∈ D := by
    have hh : ({x,u} : Block).card = 2 := card_pair (hn' u hu).1.symm
    exact hbad {x,u} Y (hsp u hu) hY
      ⟨u,mem_inter.mpr ⟨mem_insert_of_mem (mem_singleton_self _),huY⟩⟩ (by omega)
  have hYbound (Y : Block) (hY : Y ∈ inc M y) : Y.card ≤ 4 :=
    Frame.size_le h Y (mem_of_mem_erase (mem_filter.mp hY).1)
  by_cases hyQ : (inc (quads L) y).Nonempty
  · obtain ⟨Q,hQ⟩ := hyQ
    obtain ⟨hQq,hyQ⟩ := mem_filter.mp hQ
    have hQ4 : Q.card = 4 := (mem_filter.mp hQq).2
    have hqpos : 1 ≤ (inc (quads L) y).card := card_pos.mpr ⟨Q,hQ⟩
    have hP := pair_degree_full h y
    have hcard : 2 ≤ (neighbors L y).card := by
      rw [show (neighbors L y).card = deg (E2 L) y from g2_nbr_card_eq_deg y]
      change 2 ≤ (inc (E2 L) y).card
      omega
    have hrem : 0 < ((neighbors L y).erase x).card := by
      rw [card_erase_of_mem (neighbor_rev hy)]
      omega
    obtain ⟨w,hw⟩ := card_pos.mp hrem
    obtain ⟨hwx,hwn⟩ := mem_erase.mp hw
    have hwy := (pair_mem_of_neighbor hwn).1
    let Yw : Block := {y,w}
    have hyw : Yw ∈ inc M y := by
      refine mem_filter.mpr ⟨?_,mem_insert_self _ _⟩
      change ({y,w} : Block) ∈ L.erase {x,y}
      rw [pair_comm x y]
      exact spoke_mem hwn hwx
    obtain ⟨Xw,hXw,hwX⟩ := crossing_block (x := y) (y := x) h hwy.symm hwx.symm
    rw [pair_comm y x] at hXw
    have hXw2 := Frame.size h Xw (mem_of_mem_erase (mem_filter.mp hXw).1)
    have hYw2 : Yw.card = 2 := card_pair hwy.symm
    have hbady := hbad Xw Yw hXw hyw
      ⟨w,mem_inter.mpr ⟨hwX,mem_insert_of_mem (mem_singleton_self _)⟩⟩ (by omega)
    have hqcap' : (quads L).card ≤ 1 :=
      hbady.elim (hqone _) (hqone _)
    have hnQ : N ⊆ Q.erase y := by
      intro u hu
      obtain ⟨Y,hY,huY⟩ := hcross u hu
      have hY4 : Y.card = 4 := by
        by_contra hn
        have hle := hYbound Y hY
        have hbadx := hbad_cross u hu Y hY huY (by omega)
        have hb (hbX : c₀ Xw ∈ D) (hbU : c₀ {x,u} ∈ D) : False := by
          have hcol := eq_bad _ _ hbX hbU
          have heq := used_inj hp x (mem_coe.mpr hXw) (mem_coe.mpr (hsp u hu)) hcol
          have hwu := mem_pair_other (heq ▸ hwX) hwx
          exact hcommon u hu (hwu ▸ hwn)
        have ha (hbY : c₀ Yw ∈ D) (hbU : c₀ Y ∈ D) : False := by
          have hcol := eq_bad _ _ hbU hbY
          have heq := used_inj hp y (mem_coe.mpr hY) (mem_coe.mpr hyw) hcol
          have huw := mem_pair_other (heq ▸ huY) (hn' u hu).2
          exact hcommon u hu (huw.symm ▸ hwn)
        rcases hbady with hwD | hwD <;> rcases hbadx with huD | huD
        · exact hb hwD huD
        · exact disjoint_left.mp hdis (hiA Y hY) (eq_bad _ _ hwD huD ▸ hiB Xw hXw)
        · exact disjoint_left.mp hdis (hiA Yw hyw) (eq_bad _ _ huD hwD ▸ hiB _ (hsp u hu))
        · exact ha hwD huD
      have hYq : Y ∈ quads L := mem_filter.mpr
        ⟨mem_of_mem_erase (mem_filter.mp hY).1,hY4⟩
      have heq := card_le_one.mp hqcap' Y hYq Q hQq
      exact mem_erase.mpr ⟨(hn' u hu).2,heq ▸ huY⟩
    have hl := card_le_card hnQ
    rw [card_erase_of_mem hyQ,hQ4] at hl
    omega
  · have hcY (u : Fin 12) (hu : u ∈ N) :
        ∃ Y ∈ inc M y, u ∈ Y ∧ (c₀ {x,u} ∈ D ∨ c₀ Y ∈ D) := by
      obtain ⟨Y,hY,huY⟩ := hcross u hu
      have hlt : Y.card < 4 := by
        have hle := hYbound Y hY
        by_contra! hn
        exact hyQ ⟨Y,mem_filter.mpr
          ⟨mem_filter.mpr ⟨mem_of_mem_erase (mem_filter.mp hY).1,by omega⟩,(mem_filter.mp hY).2⟩⟩
      exact ⟨Y,hY,huY,hbad_cross u hu Y hY huY hlt⟩
    obtain ⟨u,hu⟩ := card_pos.mp (show 0 < N.card by omega)
    obtain ⟨Y,hY,huY,hbU | hbY⟩ := hcY u hu
    · have hsub : N ⊆ ({u} : Block) := by
        intro v hv
        obtain ⟨Z,hZ,_,hz | hz⟩ := hcY v hv
        · have hcol := eq_bad _ _ hz hbU
          have heq := used_inj hp x (mem_coe.mpr (hsp v hv)) (mem_coe.mpr (hsp u hu)) hcol
          exact mem_singleton.mpr (mem_pair_other
            (heq ▸ mem_insert_of_mem (mem_singleton_self _)) (hn' v hv).1)
        · exact (disjoint_left.mp hdis (hiA Z hZ)
            (eq_bad _ _ hbU hz ▸ hiB _ (hsp u hu))).elim
      have hl := card_le_card hsub
      rw [card_singleton] at hl
      omega
    · have hsub : N ⊆ Y.erase y := by
        intro v hv
        obtain ⟨Z,hZ,hvZ,hz | hz⟩ := hcY v hv
        · exact (disjoint_left.mp hdis (hiA Y hY)
            (eq_bad _ _ hz hbY ▸ hiB _ (hsp v hv))).elim
        · have hcol := eq_bad _ _ hz hbY
          have heq := used_inj hp y (mem_coe.mpr hZ) (mem_coe.mpr hY) hcol
          exact mem_erase.mpr ⟨(hn' v hv).2,heq ▸ hvZ⟩
      have hl := card_le_card hsub
      rw [card_erase_of_mem (mem_filter.mp hY).2] at hl
      have hYle := hYbound Y hY
      omega


private lemma edge_degree_sum {L S : Space} (hc : CriticalCore L S)
    {x y : Fin 12} (hy : y ∈ neighbors S x) : 14 ≤ deg S x + deg S y := by
  let M := S.erase ({x,y} : Block)
  have he := (pair_mem_of_neighbor hy).2
  obtain ⟨c,hp⟩ := CriticalCore.erase_colorable hc _ he
  have hh := card_union_le (used M c x) (used M c y)
  rw [used_cover hc hy hp, card_univ, Fintype.card_fin, card_used hp, card_used hp] at hh
  change 12 ≤ deg M x + deg M y at hh
  have hdx : deg M x + 1 = deg S x := erase_degree he (mem_insert_self _ _)
  have hdy : deg M y + 1 = deg S y := erase_degree he (mem_insert_of_mem (mem_singleton_self _))
  omega
theorem no_eight_in_high {L S : Space} (h : Frame L) (hc : CriticalCore L S)
    (h4 : (highPoints S).card = 4) : ∀ x ∈ highPoints S, 9 ≤ deg S x := by
  intro x hxH
  have h8 : 8 ≤ deg S x := (mem_filter.mp hxH).2
  by_contra! hlt
  have hx8 : deg S x = 8 := by omega
  have hsub : neighbors S x ⊆ (highPoints S).erase x := by
    intro y hy
    refine mem_erase.mpr ⟨(pair_mem_of_neighbor hy).1, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    have hh := edge_degree_sum hc hy
    by_contra hn
    have hc' : deg S y = 6 ∨ deg S y = 7 := by omega
    exact hc'.elim (no_eight_six h hc hy hx8) (no_eight_seven h hc hy hx8)
  have hle := card_le_card hsub
  rw [card_erase_of_mem hxH, h4,
    show (neighbors S x).card = deg (E2 S) x from g2_nbr_card_eq_deg x] at hle
  have htwo := CriticalCore.two_degree_lower hc x
  omega

end E19FourHighNoEight

namespace E19TwentyFour

open Finset

private abbrev P := Fin 12

private def points : List P := List.finRange 12

private def edges : List (P × P) :=
  points.flatMap fun i => (points.filter fun j => i < j).map fun j => (i, j)

private lemma edge_mem {i j : P} : (i, j) ∈ edges ↔ i < j := by
  simp [edges, points]

private def m2 (a b : Nat) : Nat := (2 ^ a) ||| (2 ^ b)
private def m3 (a b c : Nat) : Nat := (2 ^ a) ||| (2 ^ b) ||| (2 ^ c)
private def m4 (a b c d : Nat) : Nat := (2 ^ a) ||| (2 ^ b) ||| (2 ^ c) ||| (2 ^ d)

private def edgeMasks : List Nat :=
  edges.map fun (i, j) => m2 i.val j.val

private def uncoveredPairs (large : List Nat) : List Nat :=
  edgeMasks.filter fun em => !(large.any fun m => (m &&& em) == em)

private def completeMasks (large : List Nat) : List Nat :=
  large ++ uncoveredPairs large

/- Unboxed 48-bit-lane greedy verifier (3 x 48-bit words for 12 colors x 12 vertices, < 2^63). -/
private def laneMask (m : Nat) (c : P) : Nat :=
  m <<< (12 * (c.val % 4))

private def paintSafe3 (a0 a1 a2 : Nat) : List (Nat × P) → Bool
  | [] => true
  | (m, c) :: xs =>
    let k := c.val / 4
    let lm := laneMask m c
    if k == 0 then
      (a0 &&& lm == 0) && paintSafe3 (a0 ||| lm) a1 a2 xs
    else if k == 1 then
      (a1 &&& lm == 0) && paintSafe3 a0 (a1 ||| lm) a2 xs
    else
      (a2 &&& lm == 0) && paintSafe3 a0 a1 (a2 ||| lm) xs

private def paintCheckM (ms : List Nat) (cs : List P) : Bool :=
  ms.length == cs.length && paintSafe3 0 0 0 (ms.zip cs)

private def greedyGo (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 : Nat) : List Nat → List P
  | [] => []
  | m :: ms =>
    if c0 &&& m == 0 then 0 :: greedyGo (c0 ||| m) c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 ms
    else if c1 &&& m == 0 then 1 :: greedyGo c0 (c1 ||| m) c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 ms
    else if c2 &&& m == 0 then 2 :: greedyGo c0 c1 (c2 ||| m) c3 c4 c5 c6 c7 c8 c9 c10 c11 ms
    else if c3 &&& m == 0 then 3 :: greedyGo c0 c1 c2 (c3 ||| m) c4 c5 c6 c7 c8 c9 c10 c11 ms
    else if c4 &&& m == 0 then 4 :: greedyGo c0 c1 c2 c3 (c4 ||| m) c5 c6 c7 c8 c9 c10 c11 ms
    else if c5 &&& m == 0 then 5 :: greedyGo c0 c1 c2 c3 c4 (c5 ||| m) c6 c7 c8 c9 c10 c11 ms
    else if c6 &&& m == 0 then 6 :: greedyGo c0 c1 c2 c3 c4 c5 (c6 ||| m) c7 c8 c9 c10 c11 ms
    else if c7 &&& m == 0 then 7 :: greedyGo c0 c1 c2 c3 c4 c5 c6 (c7 ||| m) c8 c9 c10 c11 ms
    else if c8 &&& m == 0 then 8 :: greedyGo c0 c1 c2 c3 c4 c5 c6 c7 (c8 ||| m) c9 c10 c11 ms
    else if c9 &&& m == 0 then 9 :: greedyGo c0 c1 c2 c3 c4 c5 c6 c7 c8 (c9 ||| m) c10 c11 ms
    else if c10 &&& m == 0 then 10 :: greedyGo c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 (c10 ||| m) c11 ms
    else if c11 &&& m == 0 then 11 :: greedyGo c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 (c11 ||| m) ms
    else []

private def greedyM (ms : List Nat) : Bool :=
  paintCheckM ms (greedyGo 0 0 0 0 0 0 0 0 0 0 0 0 ms)

/- Zero-table enumeration and kernel verification of Profile alpha (240) and Profile beta (120). -/

private def pairLt (a b : P × P) : Bool :=
  decide (12 * a.1.val + a.2.val < 12 * b.1.val + b.2.val)

private def pairDisj (a b : P × P) : Bool :=
  (m2 a.1.val a.2.val &&& m2 b.1.val b.2.val) == 0

private def alphaRem7 : List (P × P) :=
  [(4, 11), (5, 9), (5, 10), (6, 8), (6, 10), (7, 8), (7, 9)]

private def alphaBase5 : List Nat :=
  [m4 4 5 6 7, m4 4 8 9 10, m4 0 5 8 11, m3 6 9 11, m3 7 10 11]

private def alphaList : List (List Nat) :=
  alphaRem7.flatMap fun p0 =>
    let r6 := alphaRem7.erase p0
    r6.flatMap fun a1 =>
      (r6.filter fun b1 => pairLt a1 b1 && pairDisj a1 b1).flatMap fun b1 =>
        let r4 := (r6.erase a1).erase b1
        r4.flatMap fun a2 =>
          (r4.filter fun b2 => pairLt a2 b2 && pairDisj a2 b2).flatMap fun b2 =>
            let r2 := (r4.erase a2).erase b2
            match r2 with
            | [a3, b3] =>
              if pairDisj a3 b3 then
                [alphaBase5 ++ [m3 1 a1.1.val a1.2.val, m3 1 b1.1.val b1.2.val,
                  m3 2 a2.1.val a2.2.val, m3 2 b2.1.val b2.2.val,
                  m3 3 a3.1.val a3.2.val, m3 3 b3.1.val b3.2.val]]
              else []
            | _ => []

private def betaBase6 : List (P × P × P) :=
  [(4, 8, 9), (4, 10, 11), (5, 8, 10), (5, 9, 11), (6, 8, 11), (7, 9, 10)]

private def betaBase7 : List Nat :=
  m4 4 5 6 7 :: betaBase6.map fun t => m3 t.1.val t.2.1.val t.2.2.val

private def betaRem4 : List (P × P) :=
  [(6, 9), (6, 10), (7, 8), (7, 11)]

private def betaT1Splits : List ((P × P) × (P × P) × (P × P) × (P × P)) :=
  [((6, 9), (7, 8), (6, 10), (7, 11)),
   ((6, 9), (7, 11), (6, 10), (7, 8)),
   ((6, 10), (7, 8), (6, 9), (7, 11)),
   ((6, 10), (7, 11), (6, 9), (7, 8))]

private def betaLarge (i0 i1 : Fin 6)
    (sp : (P × P) × (P × P) × (P × P) × (P × P)) : List Nat :=
  let b0 := betaBase6[i0.val]
  let b1 := betaBase6[i1.val]
  let t0s := ((List.finRange 6).filter fun k => k != i0 && k != i1).map fun k =>
    let t := betaBase6[k.val]
    m3 t.1.val t.2.1.val t.2.2.val
  [m4 4 5 6 7,
   m4 0 b0.1.val b0.2.1.val b0.2.2.val,
   m4 1 b1.1.val b1.2.1.val b1.2.2.val] ++ t0s ++
  [m3 2 sp.1.1.val sp.1.2.val, m3 2 sp.2.1.1.val sp.2.1.2.val,
   m3 3 sp.2.2.1.1.val sp.2.2.1.2.val, m3 3 sp.2.2.2.1.val sp.2.2.2.2.val]

private def betaList : List (List Nat) :=
  (List.finRange 6).flatMap fun i0 =>
    ((List.finRange 6).filter fun i1 => i1 != i0).flatMap fun i1 =>
      betaT1Splits.map fun sp => betaLarge i0 i1 sp

set_option maxRecDepth 60000 in
set_option maxHeartbeats 4000000 in
private theorem alpha_ok : alphaList.all (fun lg => greedyM (completeMasks lg)) = true := by
  decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 4000000 in
private theorem beta_ok : betaList.all (fun lg => greedyM (completeMasks lg)) = true := by
  decide +kernel

private theorem alphaRem7_nodup : alphaRem7.Nodup := by decide +kernel

private theorem alphaRem7_ord :
    alphaRem7.Pairwise (fun x y => pairLt x y = true) := by decide +kernel

private theorem alphaRem7_bounds_bool :
    alphaRem7.all (fun r => decide (r.1 < r.2) && decide (4 ≤ r.1.val) && decide (4 ≤ r.2.val)) = true := by
  decide +kernel

private theorem alphaRem7_spec {r : P × P} (hr : r ∈ alphaRem7) :
    r.1 < r.2 ∧ 4 ≤ r.1.val ∧ 4 ≤ r.2.val := by
  have h := List.all_eq_true.mp alphaRem7_bounds_bool r hr
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

private theorem betaRem4_bounds_bool :
    betaRem4.all (fun r => decide (r.1 < r.2) && decide (4 ≤ r.1.val) && decide (4 ≤ r.2.val)) = true := by
  decide +kernel

private theorem betaRem4_spec {r : P × P} (hr : r ∈ betaRem4) :
    r.1 < r.2 ∧ 4 ≤ r.1.val ∧ 4 ≤ r.2.val := by
  have h := List.all_eq_true.mp betaRem4_bounds_bool r hr
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

private theorem alphaBase5_no_hi_bool :
    ([(1 : P), 2, 3].all fun i => alphaBase5.all fun m => !(m.testBit i.val)) = true := by
  decide +kernel

private theorem alphaBase5_no_hi {i : P} (hi : i = 1 ∨ i = 2 ∨ i = 3) {m : Nat}
    (hm : m ∈ alphaBase5) : m.testBit i.val = false := by
  have h1 := List.all_eq_true.mp alphaBase5_no_hi_bool i (by rcases hi with rfl | rfl | rfl <;> simp)
  have h2 := List.all_eq_true.mp h1 m hm
  simpa using h2

private theorem alpha_uncovered_edges :
    (edges.all fun p =>
      if p.1.val < 4 || alphaBase5.any (fun m => m.testBit p.1.val && m.testBit p.2.val)
      then true else alphaRem7.contains p) = true := by
  decide +kernel

private lemma alpha_uncovered_in_rem7 (u v : P) (hu : 4 ≤ u.val) (huv : u < v)
    (hcov : ∀ m ∈ alphaBase5, !(m.testBit u.val && m.testBit v.val) = true) :
    (u, v) ∈ alphaRem7 := by
  have h := List.all_eq_true.mp alpha_uncovered_edges (u, v) (edge_mem.mpr huv)
  have hnot4 : decide (u.val < 4) = false := decide_eq_false (by omega)
  have hany : (alphaBase5.any fun m => m.testBit u.val && m.testBit v.val) = false := by
    rw [List.any_eq_false]
    intro m hm
    have h1 := hcov m hm
    cases h2 : (m.testBit u.val && m.testBit v.val) <;> simp_all
  simp only [hnot4, hany, Bool.or_self, Bool.false_eq_true, ↓reduceIte, List.contains_eq_mem,
    decide_eq_true_eq] at h
  exact h

private theorem beta_uncovered_edges :
    (edges.all fun p =>
      if p.1.val < 4 || betaBase7.any (fun m => m.testBit p.1.val && m.testBit p.2.val)
      then true else betaRem4.contains p) = true := by
  decide +kernel

private lemma beta_uncovered_in_rem4 (u v : P) (hu : 4 ≤ u.val) (huv : u < v)
    (hcov : ∀ m ∈ betaBase7, !(m.testBit u.val && m.testBit v.val) = true) :
    (u, v) ∈ betaRem4 := by
  have h := List.all_eq_true.mp beta_uncovered_edges (u, v) (edge_mem.mpr huv)
  have hnot4 : decide (u.val < 4) = false := decide_eq_false (by omega)
  have hany : (betaBase7.any fun m => m.testBit u.val && m.testBit v.val) = false := by
    rw [List.any_eq_false]
    intro m hm
    have h1 := hcov m hm
    cases h2 : (m.testBit u.val && m.testBit v.val) <;> simp_all
  simp only [hnot4, hany, Bool.or_self, Bool.false_eq_true, ↓reduceIte, List.contains_eq_mem,
    decide_eq_true_eq] at h
  exact h

private def samePairSet (a b c d : P × P) : Bool :=
  (a == c && b == d) || (a == d && b == c)

private theorem beta_t1_classify_bool :
    (betaRem4.all fun u1 =>
      betaRem4.all fun u2 =>
        betaRem4.all fun v1 =>
          betaRem4.all fun v2 =>
            if (u1 != u2) && (v1 != v2) && (u1 != v1) && (u1 != v2) && (u2 != v1) && (u2 != v2) &&
               pairDisj u1 u2 && pairDisj v1 v2
            then betaT1Splits.any fun sp =>
              samePairSet u1 u2 sp.1 sp.2.1 && samePairSet v1 v2 sp.2.2.1 sp.2.2.2
            else true) = true := by
  decide +kernel

private theorem betaBase6_disj_bool :
    ((List.finRange 6).all fun k1 =>
      (List.finRange 6).all fun k2 =>
        if k1 == k2 then true else
          let a := betaBase6[k1.val]
          let b := betaBase6[k2.val]
          m3 a.1.val a.2.1.val a.2.2.val != m3 b.1.val b.2.1.val b.2.2.val) = true := by
  decide +kernel

open scoped Classical

private def encode (A : Block) : Nat :=
  A.fold (· ||| ·) 0 (fun i => 2 ^ i.val)

private lemma encode_bit (A : Block) (j : Nat) :
    (encode A).testBit j = true ↔ ∃ i ∈ A, i.val = j := by
  induction A using Finset.induction_on with
  | empty => simp [encode]
  | @insert a A ha ih =>
    rw [show encode (insert a A) = 2 ^ a.val ||| encode A from fold_insert ha,
      Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq, ih]
    simp

private def decode (m : Nat) : Block :=
  univ.filter (fun i => m.testBit i.val = true)

private lemma decode_encode (A : Block) : decode (encode A) = A := by
  ext i
  simp only [decode, mem_filter, mem_univ, true_and, encode_bit]
  exact ⟨fun ⟨x, hx, he⟩ => Fin.ext he ▸ hx, fun hi => ⟨i, hi, rfl⟩⟩

private lemma encode_pair (a b : P) : encode ({a, b} : Block) = m2 a.val b.val := by
  apply Nat.eq_of_testBit_eq
  intro k
  apply Bool.eq_iff_iff.mpr
  rw [encode_bit]
  simp only [m2, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq,
    mem_insert, mem_singleton]
  constructor
  · rintro ⟨x, rfl | rfl, rfl⟩ <;> simp
  · rintro (rfl | rfl)
    · exact ⟨a, Or.inl rfl, rfl⟩
    · exact ⟨b, Or.inr rfl, rfl⟩

private lemma encode_triple (a b c : P) :
    encode ({a, b, c} : Block) = m3 a.val b.val c.val := by
  apply Nat.eq_of_testBit_eq
  intro k
  apply Bool.eq_iff_iff.mpr
  rw [encode_bit]
  simp only [m3, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq,
    mem_insert, mem_singleton]
  constructor
  · rintro ⟨x, rfl | rfl | rfl, rfl⟩ <;> simp
  · rintro ((rfl | rfl) | rfl)
    · exact ⟨a, Or.inl rfl, rfl⟩
    · exact ⟨b, Or.inr (Or.inl rfl), rfl⟩
    · exact ⟨c, Or.inr (Or.inr rfl), rfl⟩

private lemma encode_quad (a b c d : P) :
    encode ({a, b, c, d} : Block) = m4 a.val b.val c.val d.val := by
  apply Nat.eq_of_testBit_eq
  intro k
  apply Bool.eq_iff_iff.mpr
  rw [encode_bit]
  simp only [m4, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq,
    mem_insert, mem_singleton]
  constructor
  · rintro ⟨x, rfl | rfl | rfl | rfl, rfl⟩ <;> simp
  · rintro (((rfl | rfl) | rfl) | rfl)
    · exact ⟨a, Or.inl rfl, rfl⟩
    · exact ⟨b, Or.inr (Or.inl rfl), rfl⟩
    · exact ⟨c, Or.inr (Or.inr (Or.inl rfl)), rfl⟩
    · exact ⟨d, Or.inr (Or.inr (Or.inr rfl)), rfl⟩

private lemma encode_inj {A B : Block} (h : encode A = encode B) : A = B := by
  ext x
  have hbit := congrArg (fun n => n.testBit x.val) h
  constructor
  · intro hx
    have h1 : (encode A).testBit x.val = true := (encode_bit A x.val).mpr ⟨x, hx, rfl⟩
    rw [hbit] at h1
    obtain ⟨y, hy, hyx⟩ := (encode_bit B x.val).mp h1
    exact Fin.ext hyx ▸ hy
  · intro hx
    have h1 : (encode B).testBit x.val = true := (encode_bit B x.val).mpr ⟨x, hx, rfl⟩
    rw [← hbit] at h1
    obtain ⟨y, hy, hyx⟩ := (encode_bit A x.val).mp h1
    exact Fin.ext hyx ▸ hy

private lemma disjoint_of_encode_and_zero {A B : Block} (h : encode A &&& encode B = 0) :
    Disjoint A B := by
  rw [disjoint_left]
  intro x hxA hxB
  have h1 : (encode A).testBit x.val = true := (encode_bit A x.val).mpr ⟨x, hxA, rfl⟩
  have h2 : (encode B).testBit x.val = true := (encode_bit B x.val).mpr ⟨x, hxB, rfl⟩
  have he := congrArg (fun n => n.testBit x.val) h
  simp [Nat.testBit_and, h1, h2] at he

private lemma painted3 {xs : List (Nat × P)} {a0 a1 a2 : Nat}
    (h : paintSafe3 a0 a1 a2 xs = true) :
    (∀ p ∈ xs,
      (p.2.val / 4 = 0 → a0 &&& laneMask p.1 p.2 = 0) ∧
      (p.2.val / 4 = 1 → a1 &&& laneMask p.1 p.2 = 0) ∧
      (p.2.val / 4 ≠ 0 → p.2.val / 4 ≠ 1 → a2 &&& laneMask p.1 p.2 = 0)) ∧
      xs.Pairwise (fun a b => a.2 = b.2 → a.1 &&& b.1 = 0) := by
  induction xs generalizing a0 a1 a2 with
  | nil => simp
  | cons p xs ih =>
    rcases p with ⟨m, c⟩
    have hkill (u v w : Nat) (hu : (u ||| v) &&& w = 0) : u &&& w = 0 ∧ v &&& w = 0 := by
      constructor <;>
        (apply Nat.eq_of_testBit_eq; intro k
         have he := congrArg (fun n => n.testBit k) hu
         simp only [Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit] at he ⊢
         cases hu' : u.testBit k <;> cases hv' : v.testBit k <;> cases hw' : w.testBit k <;> simp_all)
    have hdisj_of (m1 m2' : Nat) (c' : P) (h0 : laneMask m1 c' &&& laneMask m2' c' = 0) :
        m1 &&& m2' = 0 := by
      apply Nat.eq_of_testBit_eq
      intro k
      have he := congrArg (fun n => n.testBit (12 * (c'.val % 4) + k)) h0
      have hge : 12 * (c'.val % 4) ≤ 12 * (c'.val % 4) + k := Nat.le_add_right _ k
      simp only [laneMask, Nat.testBit_and, Nat.testBit_shiftLeft, Nat.zero_testBit,
        hge, decide_true, Bool.true_and, Nat.add_sub_cancel_left] at he
      simpa [Nat.testBit_and] using he
    by_cases hk0 : c.val / 4 = 0
    · simp only [paintSafe3, hk0, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨ha, hp⟩ := ih h.2
      refine ⟨?_, List.pairwise_cons.mpr ⟨?_, hp⟩⟩
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact ⟨fun _ => h.1, fun h1 => by dsimp at h1; omega, fun h0 _ => (h0 hk0).elim⟩
        · obtain ⟨h0, h1, h2⟩ := ha q hq
          exact ⟨fun hc0 => (hkill _ _ _ (h0 hc0)).1, h1, h2⟩
      · intro q hq hceq
        dsimp at hceq
        have h0 := (ha q hq).1 (hceq ▸ hk0)
        have h0' := (hkill _ _ _ h0).2
        rw [← hceq] at h0'
        exact hdisj_of m q.1 c h0'
    · have h0f : (c.val / 4 == 0) = false := beq_false_of_ne hk0
      by_cases hk1 : c.val / 4 = 1
      · rw [paintSafe3] at h
        simp only [hk1] at h
        rw [show ((1 : Nat) == 0) = false from rfl] at h
        simp only [beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
          Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨ha, hp⟩ := ih h.2
        refine ⟨?_, List.pairwise_cons.mpr ⟨?_, hp⟩⟩
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | hq
          · exact ⟨fun h0 => (hk0 h0).elim, fun _ => h.1, fun _ h1 => (h1 hk1).elim⟩
          · obtain ⟨h0, h1, h2⟩ := ha q hq
            exact ⟨h0, fun hc1 => (hkill _ _ _ (h1 hc1)).1, h2⟩
        · intro q hq hceq
          dsimp at hceq
          have h1 := (ha q hq).2.1 (hceq ▸ hk1)
          have h1' := (hkill _ _ _ h1).2
          rw [← hceq] at h1'
          exact hdisj_of m q.1 c h1'
      · have h1f : (c.val / 4 == 1) = false := beq_false_of_ne hk1
        rw [paintSafe3] at h
        simp only [h0f, h1f, Bool.false_eq_true, ↓reduceIte,
          Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨ha, hp⟩ := ih h.2
        refine ⟨?_, List.pairwise_cons.mpr ⟨?_, hp⟩⟩
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | hq
          · exact ⟨fun h0 => (hk0 h0).elim, fun h1 => (hk1 h1).elim, fun _ _ => h.1⟩
          · obtain ⟨h0, h1, h2⟩ := ha q hq
            exact ⟨h0, h1, fun hc0 hc1 => (hkill _ _ _ (h2 hc0 hc1)).1⟩
        · intro q hq hceq
          dsimp at hceq
          have h2 := (ha q hq).2.2 (hceq ▸ hk0) (hceq ▸ hk1)
          have h2' := (hkill _ _ _ h2).2
          rw [← hceq] at h2'
          exact hdisj_of m q.1 c h2'

private lemma pickZip {α β : Type} {xs : List α} {ys : List β}
    (hlen : xs.length = ys.length) {x : α} (hx : x ∈ xs) :
    ∃ y, (x, y) ∈ xs.zip ys := by
  induction xs generalizing ys with
  | nil => simp at hx
  | cons a as ih =>
    cases ys with
    | nil => simp at hlen
    | cons b bs =>
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨b, by simp⟩
      · obtain ⟨c, hc⟩ := ih (by simpa using hlen) hx
        exact ⟨c, by simp [hc]⟩

private lemma paintedM_mem {xs : List (Nat × P)}
    (h : xs.Pairwise (fun a b => a.2 = b.2 → a.1 &&& b.1 = 0))
    {a b : Nat × P} (ha : a ∈ xs) (hb : b ∈ xs) (hne : a ≠ b) (hc : a.2 = b.2) :
    a.1 &&& b.1 = 0 := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp ha with hax | haTail
    · subst a
      rcases List.mem_cons.mp hb with hbx | hbTail
      · exact (hne hbx.symm).elim
      · exact hhead _ hbTail hc
    · rcases List.mem_cons.mp hb with hbx | hbTail
      · subst b
        rw [Nat.and_comm]
        exact hhead _ haTail hc.symm
      · exact ih htail haTail hbTail

private lemma paintM_sound {L' : Space} {ms : List Nat} {cs : List P}
    (h : paintCheckM ms cs = true) (hsub : ∀ b ∈ L', encode b ∈ ms) : Colorable L' := by
  simp only [paintCheckM, Bool.and_eq_true, beq_iff_eq] at h
  have hp := (painted3 h.2).2
  have ex (b : Block) (hb : b ∈ L') := pickZip h.1 (hsub b hb)
  let c (b : Block) : P := if hb : b ∈ L' then (ex b hb).choose else 0
  refine ⟨c, ?_⟩
  intro a ha b hb hne hint he
  have hpa : (encode a, c a) ∈ ms.zip cs := by
    dsimp only [c]; rw [dif_pos ha]; exact (ex a ha).choose_spec
  have hpb : (encode b, c b) ∈ ms.zip cs := by
    dsimp only [c]; rw [dif_pos hb]; exact (ex b hb).choose_spec
  have hne' : (encode a, c a) ≠ (encode b, c b) := fun eq =>
    hne (encode_inj (congrArg Prod.fst eq))
  have hand : encode a &&& encode b = 0 := paintedM_mem hp hpa hpb hne' he
  have hd : Disjoint a b := disjoint_of_encode_and_zero hand
  obtain ⟨x, hx⟩ := hint
  exact disjoint_left.mp hd (mem_inter.mp hx).1 (mem_inter.mp hx).2

private def renamed (e : P ≃ P) (L : Space) : Space :=
  L.map (Finset.mapEmbedding e.symm.toEmbedding).toEmbedding

private lemma rename_mem (e : P ≃ P) (L : Space) (b : Block) :
    b ∈ renamed e L ↔ b.map e.toEmbedding ∈ L := by
  unfold renamed
  rw [mem_map]
  constructor
  · rintro ⟨a, ha, he⟩
    change a.map e.symm.toEmbedding = b at he
    rw [← he, map_map]
    simpa using ha
  · intro h
    refine ⟨b.map e.toEmbedding, h, ?_⟩
    change (b.map e.toEmbedding).map e.symm.toEmbedding = b
    simp [map_map]

private lemma rename_linear (e : P ≃ P) {L : Space} (h : Frame L) :
    ∀ a ∈ renamed e L, ∀ b ∈ renamed e L, a ≠ b → (a ∩ b).card ≤ 1 := by
  intro a ha b hb hne
  have hl := Frame.linear h _ ((rename_mem e L a).mp ha) _
    ((rename_mem e L b).mp hb) (fun he => hne (map_injective _ he))
  rwa [← map_inter, card_map] at hl

private lemma rename_size (e : P ≃ P) {L : Space} (h : Frame L) :
    ∀ b ∈ renamed e L, 2 ≤ b.card := by
  intro b hb
  have hl := Frame.size h _ ((rename_mem e L b).mp hb)
  simpa using hl

private lemma rename_color (e : P ≃ P) {L : Space} (hc : Colorable (renamed e L)) :
    Colorable L := by
  obtain ⟨c, hc⟩ := hc
  refine ⟨fun b => c (b.map e.symm.toEmbedding), ?_⟩
  intro a ha b hb hn hi
  obtain ⟨z, hz⟩ := hi
  apply hc
  · exact (rename_mem e L _).mpr (by simpa [map_map] using ha)
  · exact (rename_mem e L _).mpr (by simpa [map_map] using hb)
  · exact fun he => hn (map_injective _ he)
  · exact ⟨e.symm z, mem_inter.mpr ⟨by simpa [mem_map_equiv] using (mem_inter.mp hz).1,
      by simpa [mem_map_equiv] using (mem_inter.mp hz).2⟩⟩

private lemma completeMasks_sound {L : Space} (h : Frame L) (e : P ≃ P)
    {large : List Nat}
    (hL3 : ∀ b ∈ renamed e L, 3 ≤ b.card → encode b ∈ large)
    (hBack : ∀ m ∈ large, decode m ∈ renamed e L ∧ 3 ≤ (decode m).card)
    (hg : greedyM (completeMasks large) = true) : Colorable L := by
  apply rename_color e
  apply paintM_sound hg
  intro b hb
  by_cases h3 : 3 ≤ b.card
  · exact List.mem_append_left _ (hL3 b hb h3)
  · have hb2 : b.card = 2 := by
      have := rename_size e h b hb
      omega
    obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp hb2
    have hlt : ∃ i j : P, i < j ∧ ({u, v} : Block) = {i, j} := by
      rcases lt_or_gt_of_ne huv with h1 | h1
      · exact ⟨u, v, h1, rfl⟩
      · exact ⟨v, u, h1, pair_comm u v⟩
    obtain ⟨i, j, hij, heq⟩ := hlt
    rw [heq] at hb ⊢
    apply List.mem_append_right
    unfold uncoveredPairs
    rw [encode_pair]
    refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨(i, j), edge_mem.mpr hij, rfl⟩, ?_⟩
    simp only [Bool.not_eq_true', List.any_eq_false, beq_iff_eq]
    intro m hm hland
    have hbi : m.testBit i.val = true := by
      have ht := congrArg (fun n => n.testBit i.val) hland
      simp [m2, Nat.testBit_and, Nat.testBit_or, Nat.testBit_two_pow] at ht
      exact ht
    have hbj : m.testBit j.val = true := by
      have ht := congrArg (fun n => n.testBit j.val) hland
      simp [m2, Nat.testBit_and, Nat.testBit_or, Nat.testBit_two_pow] at ht
      exact ht
    have hi : i ∈ decode m := mem_filter.mpr ⟨mem_univ _, hbi⟩
    have hj : j ∈ decode m := mem_filter.mpr ⟨mem_univ _, hbj⟩
    have ⟨hmL, hm3⟩ := hBack m hm
    have hne : ({i, j} : Block) ≠ decode m := by
      intro eq
      rw [← eq, card_pair hij.ne] at hm3
      omega
    have hsub : ({i, j} : Block) ⊆ ({i, j} : Block) ∩ decode m :=
      subset_inter Subset.rfl (insert_subset hi (singleton_subset_iff.mpr hj))
    have hc := card_le_card hsub
    rw [card_pair hij.ne] at hc
    have hl := rename_linear e h _ hb _ hmL hne
    omega

private lemma close_of_colorable {L S : Space} (hc : CriticalCore L S) (hcol : Colorable L) :
    False := by
  obtain ⟨c, hp⟩ := hcol
  exact CriticalCore.uncolorable hc ⟨c, fun a ha b hb =>
    hp a (CriticalCore.sub hc ha) b (CriticalCore.sub hc hb)⟩

private lemma classify_beta_t1 {u₁ u₂ v₁ v₂ : P × P}
    (hu1r : u₁ ∈ betaRem4) (hu2r : u₂ ∈ betaRem4)
    (hv1r : v₁ ∈ betaRem4) (hv2r : v₂ ∈ betaRem4)
    (hu12 : u₁ ≠ u₂) (hv12 : v₁ ≠ v₂)
    (huv11 : u₁ ≠ v₁) (huv12 : u₁ ≠ v₂) (huv21 : u₂ ≠ v₁) (huv22 : u₂ ≠ v₂)
    (hud : pairDisj u₁ u₂ = true) (hvd : pairDisj v₁ v₂ = true) :
    ∃ sp ∈ betaT1Splits,
      ({u₁, u₂} : Finset (P × P)) = {sp.1, sp.2.1} ∧
      ({v₁, v₂} : Finset (P × P)) = {sp.2.2.1, sp.2.2.2} := by
  have h1 := List.all_eq_true.mp beta_t1_classify_bool u₁ hu1r
  have h2 := List.all_eq_true.mp h1 u₂ hu2r
  have h3 := List.all_eq_true.mp h2 v₁ hv1r
  have h4 := List.all_eq_true.mp h3 v₂ hv2r
  have hcond : ((u₁ != u₂) && (v₁ != v₂) && (u₁ != v₁) && (u₁ != v₂) &&
      (u₂ != v₁) && (u₂ != v₂) && pairDisj u₁ u₂ && pairDisj v₁ v₂) = true := by
    simp [hu12, hv12, huv11, huv12, huv21, huv22, hud, hvd]
  rw [hcond, if_pos rfl] at h4
  obtain ⟨sp, hsp, hmatch⟩ := List.any_eq_true.mp h4
  simp only [Bool.and_eq_true, samePairSet, Bool.or_eq_true, beq_iff_eq] at hmatch
  refine ⟨sp, hsp, ?_, ?_⟩
  · rcases hmatch.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact pair_comm _ _
  · rcases hmatch.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact pair_comm _ _

/- Low-point and high-point counting lemmas (adapted from E19FiveQuads). -/

private lemma pieces (H b : Block) :
    (b \ H).card + (b ∩ H).card = b.card := card_sdiff_add_card_inter _ _

private lemma low_disjoint {L : Space} (h : Frame L) (H : Block) (v : P)
    {R : Space} (hR : R ⊆ L) (hv : ∀ b ∈ R, v ∈ b) :
    (R : Set Block).PairwiseDisjoint (fun b => (b \ H).erase v) := by
  intro a ha b hb hab
  change Disjoint ((a \ H).erase v) ((b \ H).erase v)
  rw [Finset.disjoint_left]
  intro w hwa hwb
  have hva := hv a (mem_coe.mp ha)
  have hvb := hv b (mem_coe.mp hb)
  have hne := (mem_erase.mp hwa).1
  have hsub : ({w, v} : Block) ⊆ a ∩ b :=
    insert_subset (mem_inter.mpr ⟨(mem_sdiff.mp (mem_of_mem_erase hwa)).1,
      (mem_sdiff.mp (mem_of_mem_erase hwb)).1⟩)
      (singleton_subset_iff.mpr (mem_inter.mpr ⟨hva, hvb⟩))
  have hl := Frame.linear h a (hR (mem_coe.mp ha)) b (hR (mem_coe.mp hb)) hab
  have hp := card_le_card hsub
  rw [card_pair hne] at hp
  omega

private lemma low_budget {L : Space} (h : Frame L) {H : Block} {v : P}
    (hv : v ∉ H) {R : Space} (hR : R ⊆ L) (hi : ∀ b ∈ R, v ∈ b) :
    ∑ b ∈ R, ((b \ H).card - 1) ≤ (univ \ H : Block).card - 1 := by
  have he (b : Block) (hb : b ∈ R) :
      ((b \ H).erase v).card = (b \ H).card - 1 :=
    card_erase_of_mem (mem_sdiff.mpr ⟨hi b hb, hv⟩)
  rw [← sum_congr rfl he, ← card_biUnion (low_disjoint h H v hR hi), ←
    card_erase_of_mem (mem_sdiff.mpr ⟨mem_univ v, hv⟩)]
  apply card_le_card
  intro w hw
  obtain ⟨b, _, hw⟩ := mem_biUnion.mp hw
  exact mem_erase.mpr ⟨(mem_erase.mp hw).1,
    mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp (mem_of_mem_erase hw)).2⟩⟩

private lemma outside {L : Space} (h : Frame L) {H A B b : Block}
    (hA : A ∈ L) (hB : B ∈ L) (hb : b ∈ L) (ha : b ≠ A) (hb' : b ≠ B) :
    (((b \ H) \ (A ∪ B)).card) + 2 ≥ (b \ H).card := by
  have hs : (b \ H) ∩ (A ∪ B) ⊆ (b ∩ A) ∪ (b ∩ B) := by
    intro x hx
    obtain ⟨hx, hx'⟩ := mem_inter.mp hx
    have hxb := (mem_sdiff.mp hx).1
    exact mem_union.mpr ((mem_union.mp hx').imp (fun hm => mem_inter.mpr ⟨hxb, hm⟩)
      (fun hm => mem_inter.mpr ⟨hxb, hm⟩))
  have hc := (card_le_card hs).trans (card_union_le _ _)
  have h1 := Frame.linear h b hb A hA ha
  have h2 := Frame.linear h b hb B hB hb'
  have hp := pieces (A ∪ B) (b \ H)
  omega

private lemma high_budget {L S : Space} (h : Frame L) (hc : CriticalCore L S)
    {v : P} (hv : 9 ≤ deg S v) :
    deg L v + deg (L3 L) v + deg (E19FourHighProfiles.quads L) v = 11 ∧
      deg (E19FourHighProfiles.quads L) v ≤ 1 ∧
      deg (E2 L) v + 2 * deg (L3 L) v + deg (E19FourHighProfiles.quads L) v = 11 := by
  have hm : deg S v ≤ deg L v := card_le_card (filter_subset_filter _ (CriticalCore.sub hc))
  have he := E19FourHighPairs.frame_degree h v
  change 2 * deg L v + deg (E19FourHighProfiles.quads L) v = 11 + deg (E2 L) v at he
  have hs := deg_eq_E2_add_L3 (Frame.size h) v
  have hq : deg (E19FourHighProfiles.quads L) v ≤ deg (L3 L) v := by
    apply card_le_card
    intro b hb
    obtain ⟨hb, hv'⟩ := mem_filter.mp hb
    obtain ⟨hb, hb4⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hb, by omega⟩, hv'⟩
  omega

private lemma singleton_hits {Q : Space} {H : Block} (N : Space)
    (hN : N ⊆ Q) (hp : ∀ b ∈ N, 1 ≤ (b ∩ H).card) :
    N.card + (N \ (N.filter fun b => (b ∩ H).card = 1)).card ≤
      ∑ b ∈ Q, (b ∩ H).card := by
  have hterm (b : Block) (hb : b ∈ N) :
      1 + (if (b ∩ H).card ≠ 1 then 1 else 0) ≤ (b ∩ H).card := by
    have := hp b hb
    split_ifs <;> omega
  have hs := sum_le_sum hterm
  simp only [sum_add_distrib, sum_const, smul_eq_mul, mul_one, sum_boole, Nat.cast_id] at hs
  have he : N.filter (fun b => (b ∩ H).card ≠ 1) =
      N \ (N.filter fun b => (b ∩ H).card = 1) := by
    ext b
    simp only [mem_filter, mem_sdiff]
    tauto
  rw [he] at hs
  exact hs.trans (sum_le_sum_of_subset hN)

private lemma in_low_part {H b : Block} (hb : (b ∩ H).card = 0) :
    b ⊆ (univ \ H : Block) := by
  intro v hv
  apply mem_sdiff.mpr
  refine ⟨mem_univ _, fun h => ?_⟩
  have hp := card_pos.mpr (show (b ∩ H).Nonempty from ⟨v, mem_inter.mpr ⟨hv, h⟩⟩)
  omega

private lemma two_empty_quads {L Q N J T₀ : Space} {H : Block} (h : Frame L)
    (hQ : Q ⊆ L) (hN : N ⊆ Q) (hJ : J ⊆ N) (hT : T₀ ⊆ L)
    (h4 : ∀ b ∈ Q, b.card = 4)
    (hJ1 : ∀ b ∈ J, (b ∩ H).card = 1)
    (ht3 : ∀ b ∈ T₀, b.card = 3) (ht0 : ∀ b ∈ T₀, (b ∩ H).card = 0)
    (hW : (univ \ H : Block).card = 8)
    {A B : Block} (hA : A ∈ Q) (hB : B ∈ Q) (hAB : A ≠ B)
    (ha0 : (A ∩ H).card = 0) (hb0 : (B ∩ H).card = 0) :
    (∀ b ∈ Q, (b ∩ H).card = 0 → b = A ∨ b = B) ∧ J.card + T₀.card ≤ 3 ∧
      ((J ∪ T₀).Nonempty →
        ((univ \ H) \ (A ∪ B)).card = 1 ∧
        ∀ b ∈ J ∪ T₀, ((univ \ H) \ (A ∪ B)) ⊆ b) := by
  let R : Block := (univ \ H) \ (A ∪ B)
  have hsub : A ∪ B ⊆ (univ \ H : Block) :=
    union_subset (in_low_part ha0) (in_low_part hb0)
  have hrc := card_sdiff_of_subset hsub
  change R.card = _ at hrc
  rw [hW] at hrc
  have hU := card_union_add_card_inter A B
  have hi := Frame.linear h A (hQ hA) B (hQ hB) hAB
  have ha4 := h4 A hA
  have hb4 := h4 B hB
  have hr1 : R.card ≤ 1 := by omega
  have hbound (b : Block) (hb : b ∈ L) (ha : b ≠ A) (hb' : b ≠ B) :
      (b \ H).card ≤ R.card + 2 := by
    have hs : (b \ H) \ (A ∪ B) ⊆ R := by
      intro x hx
      obtain ⟨hx, hx'⟩ := mem_sdiff.mp hx
      exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hx).2⟩, hx'⟩
    have := card_le_card hs
    have := outside h (H := H) (hQ hA) (hQ hB) hb ha hb'
    omega
  have hcontain (b : Block) (hb : b ∈ L) (ha : b ≠ A) (hb' : b ≠ B)
      (hlo : (b \ H).card = 3) : R ⊆ b ∧ R.card = 1 := by
    have hs : (b \ H) \ (A ∪ B) ⊆ R := by
      intro x hx
      obtain ⟨hx, hx'⟩ := mem_sdiff.mp hx
      exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hx).2⟩, hx'⟩
    have hf := outside h (H := H) (hQ hA) (hQ hB) hb ha hb'
    have hcard := card_le_card hs
    have he := eq_of_subset_of_card_le hs (by omega)
    exact ⟨fun x hx => (mem_sdiff.mp (mem_sdiff.mp (he.symm ▸ hx)).1).1, by omega⟩
  have hrem (b : Block) (hb : b ∈ J) : R ⊆ b ∧ R.card = 1 := by
    have hH1 := hJ1 b hb
    have hb4 := h4 b (hN (hJ hb))
    have hp := pieces H b
    apply hcontain b (hQ (hN (hJ hb)))
    · intro he; rw [he, ha0] at hH1; omega
    · intro he; rw [he, hb0] at hH1; omega
    · omega
  have hno (b : Block) (hb : b ∈ Q) (hz : (b ∩ H).card = 0) : b = A ∨ b = B := by
    by_contra! hn
    have hp := pieces H b
    rw [h4 b hb, hz] at hp
    have := hbound b (hQ hb) hn.1 hn.2
    omega
  have hTpart (b : Block) (hb : b ∈ T₀) : (b \ H).card = 3 := by
    have hp := pieces H b
    rw [ht3 b hb, ht0 b hb] at hp
    omega
  have hjpart (b : Block) (hb : b ∈ J) : (b \ H).card = 3 := by
    have hp := pieces H b
    rw [h4 b (hN (hJ hb)), hJ1 b hb] at hp
    omega
  have hTrem (b : Block) (hb : b ∈ T₀) : R ⊆ b ∧ R.card = 1 := by
    have hneA : b ≠ A := by intro he; have := ht3 b hb; rw [he, ha4] at this; omega
    have hneB : b ≠ B := by intro he; have := ht3 b hb; rw [he, hb4] at this; omega
    exact hcontain b (hT hb) hneA hneB (hTpart b hb)
  have hone (b : Block) (hb : b ∈ J ∪ T₀) : R ⊆ b ∧ R.card = 1 :=
    (mem_union.mp hb).elim (hrem b) (hTrem b)
  refine ⟨hno, ?_, ?_⟩
  · by_cases hEmpty : (J ∪ T₀).Nonempty
    · obtain ⟨b, hb⟩ := hEmpty
      obtain ⟨r, hr⟩ := card_pos.mp (show 0 < R.card by rw [(hone b hb).2]; decide)
      have hrl := (mem_sdiff.mp (mem_sdiff.mp hr).1).2
      have hsum := low_budget h hrl
        (union_subset (hJ.trans (hN.trans hQ)) hT) (fun b hb => (hone b hb).1 hr)
      have hd : Disjoint J T₀ := by
        rw [Finset.disjoint_left]
        intro b hb ht
        have ha := h4 b (hN (hJ hb))
        have hb := ht3 b ht
        omega
      have hterm (b : Block) (hb : b ∈ J ∪ T₀) : (b \ H).card - 1 = 2 := by
        have := (mem_union.mp hb).elim (hjpart b) (hTpart b)
        omega
      rw [sum_congr rfl hterm, sum_const, smul_eq_mul, card_union_of_disjoint hd, hW] at hsum
      omega
    · rw [not_nonempty_iff_eq_empty] at hEmpty
      obtain ⟨hJ, hT⟩ := union_eq_empty.mp hEmpty
      simp [hJ, hT]
  · intro ⟨b, hb⟩
    exact ⟨(hone b hb).2, fun a ha => (hone a ha).1⟩

private lemma pair_sum_bound {L : Space} (H : Block) (hH : H.card = 4) (he : (E2 L).card = 24) :
    (∑ v ∈ H, deg (E2 L) v) + ((E2 L).filter fun b => (b ∩ H).card = 0).card ≤
      24 + ((E2 L).filter fun b => b ⊆ H).card ∧
      ((E2 L).filter fun b => b ⊆ H).card ≤ 6 := by
  let I := (E2 L).filter fun b => b ⊆ H
  have hI : I ⊆ H.powersetCard 2 := by
    intro b hb
    obtain ⟨hb, hsub⟩ := mem_filter.mp hb
    exact mem_powersetCard.mpr ⟨hsub, (mem_filter.mp hb).2⟩
  have hi := card_le_card hI
  rw [card_powersetCard, hH] at hi
  change I.card ≤ 6 at hi
  have hterm (b : Block) (hb : b ∈ E2 L) :
      (b ∩ H).card + (if (b ∩ H).card = 0 then 1 else 0) ≤
        1 + (if b ⊆ H then 1 else 0) := by
    have hb2 : b.card = 2 := (mem_filter.mp hb).2
    have hh := card_le_card (inter_subset_left : b ∩ H ⊆ b)
    by_cases hs : b ⊆ H
    · rw [inter_eq_left.mpr hs, hb2]
      simp [hs]
    · have hne : (b ∩ H).card ≠ b.card := by
        intro heq
        have he' := eq_of_subset_of_card_le (inter_subset_left : b ∩ H ⊆ b) heq.ge
        exact hs (he' ▸ inter_subset_right)
      simp only [hs, if_false, add_zero]
      split_ifs <;> omega
  have hs := sum_le_sum hterm
  simp only [sum_add_distrib, sum_boole, Nat.cast_id, sum_const, smul_eq_mul, mul_one, he] at hs
  rw [← E19FourHighQuad.incident_sum (E2 L) H] at hs
  exact ⟨hs, hi⟩

private lemma equiv_of_list (vs : List P) (hlen : vs.length = 12) (hnd : vs.Nodup) :
    ∃ e : P ≃ P, ∀ i : P, e i = vs[i.val]'(by omega) := by
  let f : P → P := fun i => vs[i.val]'(by omega)
  have hinj : Function.Injective f := by
    intro i j hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hij)
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj), fun _ => rfl⟩

private lemma card_eq_three_ex {s : Block} (hs : s.card = 3) :
    ∃ a b c : P, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ s = {a, b, c} := by
  obtain ⟨a, ha⟩ := card_pos.mp (show 0 < s.card by omega)
  have he : (s.erase a).card = 2 := by rw [card_erase_of_mem ha, hs]
  obtain ⟨b, c, hbc, hpair⟩ := card_eq_two.mp he
  have hba : a ≠ b := by
    intro rfl
    have : a ∈ s.erase a := hpair.symm ▸ mem_insert_self a {c}
    exact (mem_erase.mp this).1 rfl
  have hca : a ≠ c := by
    intro rfl
    have : a ∈ s.erase a := hpair.symm ▸ mem_insert_of_mem (mem_singleton_self a)
    exact (mem_erase.mp this).1 rfl
  refine ⟨a, b, c, hba, hca, hbc, ?_⟩
  rw [← insert_erase ha, hpair]

private lemma card_eq_four_ex {s : Block} (hs : s.card = 4) :
    ∃ a b c d : P, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ s = {a, b, c, d} := by
  obtain ⟨a, ha⟩ := card_pos.mp (show 0 < s.card by omega)
  have he : (s.erase a).card = 3 := by rw [card_erase_of_mem ha, hs]
  obtain ⟨b, c, d, hbc, hbd, hcd, htri⟩ := card_eq_three_ex he
  have hne (x : P) (hx : x ∈ s.erase a) : a ≠ x := Ne.symm (mem_erase.mp hx).1
  have hab : a ≠ b := hne b (htri.symm ▸ by simp)
  have hac : a ≠ c := hne c (htri.symm ▸ by simp)
  have had : a ≠ d := hne d (htri.symm ▸ by simp)
  refine ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, ?_⟩
  rw [← insert_erase ha, htri]

private lemma mem_alphaList_of {p0 a1 b1 a2 b2 a3 b3 : P × P}
    (hp0 : p0 ∈ alphaRem7) (ha1 : a1 ∈ alphaRem7) (hb1 : b1 ∈ alphaRem7)
    (ha2 : a2 ∈ alphaRem7) (hb2 : b2 ∈ alphaRem7) (ha3 : a3 ∈ alphaRem7) (hb3 : b3 ∈ alphaRem7)
    (hnd : [p0, a1, b1, a2, b2, a3, b3].Nodup)
    (h1lt : pairLt a1 b1 = true) (h1d : pairDisj a1 b1 = true)
    (h2lt : pairLt a2 b2 = true) (h2d : pairDisj a2 b2 = true)
    (h3lt : pairLt a3 b3 = true) (h3d : pairDisj a3 b3 = true) :
    alphaBase5 ++ [m3 1 a1.1.val a1.2.val, m3 1 b1.1.val b1.2.val,
      m3 2 a2.1.val a2.2.val, m3 2 b2.1.val b2.2.val,
      m3 3 a3.1.val a3.2.val, m3 3 b3.1.val b3.2.val] ∈ alphaList := by
  have hne : ∀ {x y : P × P}, x ≠ y → (x ∈ alphaRem7.erase y ↔ x ∈ alphaRem7) := by
    intro x y hxy
    exact List.mem_erase_of_ne hxy
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  obtain ⟨⟨hp0a1, hp0b1, hp0a2, hp0b2, hp0a3, hp0b3⟩,
          ⟨ha1b1, ha1a2, ha1b2, ha1a3, ha1b3⟩,
          ⟨hb1a2, hb1b2, hb1a3, hb1b3⟩,
          ⟨ha2b2, ha2a3, ha2b3⟩,
          ⟨hb2a3, hb2b3⟩,
          ha3b3, _⟩ := hnd
  let r6 := alphaRem7.erase p0
  have ha1_r6 : a1 ∈ r6 := (hne (Ne.symm hp0a1)).mpr ha1
  have hb1_r6 : b1 ∈ r6 := (hne (Ne.symm hp0b1)).mpr hb1
  let r4 := (r6.erase a1).erase b1
  have ha2_r4 : a2 ∈ r4 :=
    (List.mem_erase_of_ne (Ne.symm hb1a2)).mpr ((List.mem_erase_of_ne (Ne.symm ha1a2)).mpr
      ((hne (Ne.symm hp0a2)).mpr ha2))
  have hb2_r4 : b2 ∈ r4 :=
    (List.mem_erase_of_ne (Ne.symm hb1b2)).mpr ((List.mem_erase_of_ne (Ne.symm ha1b2)).mpr
      ((hne (Ne.symm hp0b2)).mpr hb2))
  let r2 := (r4.erase a2).erase b2
  have ha3_r2 : a3 ∈ r2 :=
    (List.mem_erase_of_ne (Ne.symm hb2a3)).mpr ((List.mem_erase_of_ne (Ne.symm ha2a3)).mpr
      ((List.mem_erase_of_ne (Ne.symm hb1a3)).mpr ((List.mem_erase_of_ne (Ne.symm ha1a3)).mpr
        ((hne (Ne.symm hp0a3)).mpr ha3))))
  have hb3_r2 : b3 ∈ r2 :=
    (List.mem_erase_of_ne (Ne.symm hb2b3)).mpr ((List.mem_erase_of_ne (Ne.symm ha2b3)).mpr
      ((List.mem_erase_of_ne (Ne.symm hb1b3)).mpr ((List.mem_erase_of_ne (Ne.symm ha1b3)).mpr
        ((hne (Ne.symm hp0b3)).mpr hb3))))
  have hlen_r2 : r2.length = 2 := by
    have h1 : r6.length = 6 := by rw [List.length_erase_of_mem hp0]; rfl
    have h2 : (r6.erase a1).length = 5 := by rw [List.length_erase_of_mem ha1_r6, h1]
    have hb1' : b1 ∈ r6.erase a1 := (List.mem_erase_of_ne (Ne.symm ha1b1)).mpr hb1_r6
    have h3 : r4.length = 4 := by rw [List.length_erase_of_mem hb1', h2]
    have h4 : (r4.erase a2).length = 3 := by rw [List.length_erase_of_mem ha2_r4, h3]
    have hb2' : b2 ∈ r4.erase a2 := (List.mem_erase_of_ne (Ne.symm ha2b2)).mpr hb2_r4
    rw [List.length_erase_of_mem hb2', h4]
  have hr2_sub : r2.Sublist alphaRem7 :=
    (((((List.erase_sublist.trans List.erase_sublist).trans List.erase_sublist).trans
      List.erase_sublist).trans List.erase_sublist))
  have hr2_ord : r2.Pairwise (fun x y => pairLt x y = true) := alphaRem7_ord.sublist hr2_sub
  have hr2_eq : r2 = [a3, b3] := by
    rcases r2 with _ | ⟨x, _ | ⟨y, _ | _⟩⟩ <;> simp at hlen_r2
    have hxy : pairLt x y = true := (List.pairwise_cons.mp hr2_ord).1 y (by simp)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha3_r2 hb3_r2
    rcases ha3_r2 with rfl | rfl <;> rcases hb3_r2 with rfl | rfl
    · exact (ha3b3 rfl).elim
    · rfl
    · simp only [pairLt, decide_eq_true_eq] at hxy h3lt
      omega
    · exact (ha3b3 rfl).elim
  unfold alphaList
  refine List.mem_flatMap.mpr ⟨p0, hp0, ?_⟩
  refine List.mem_flatMap.mpr ⟨a1, ha1_r6, ?_⟩
  refine List.mem_flatMap.mpr ⟨b1, List.mem_filter.mpr ⟨hb1_r6, by simp [h1lt, h1d]⟩, ?_⟩
  refine List.mem_flatMap.mpr ⟨a2, ha2_r4, ?_⟩
  refine List.mem_flatMap.mpr ⟨b2, List.mem_filter.mpr ⟨hb2_r4, by simp [h2lt, h2d]⟩, ?_⟩
  change _ ∈ match r2 with | [a3, b3] => _ | _ => []
  rw [hr2_eq]
  simp [h3d]

private lemma mem_betaList_of (i0 i1 : Fin 6) (hne : i0 ≠ i1)
    (sp : (P × P) × (P × P) × (P × P) × (P × P)) (hsp : sp ∈ betaT1Splits) :
    betaLarge i0 i1 sp ∈ betaList := by
  unfold betaList
  refine List.mem_flatMap.mpr ⟨i0, List.mem_finRange i0, ?_⟩
  refine List.mem_flatMap.mpr ⟨i1, List.mem_filter.mpr ⟨List.mem_finRange i1, by simp [hne.symm]⟩, ?_⟩
  exact List.mem_map.mpr ⟨sp, hsp, rfl⟩

/- Case alpha: Z.card = 2, Q.card = 3, T.card = 8. -/

set_option maxHeartbeats 4000000 in
private theorem case_alpha {L S : Space} (h : Frame L) (hc : CriticalCore L S)
    (hH : (highPoints S).card = 4) (hq : (E19FourHighProfiles.quads L).card = 3)
    (hk : (L3 L).card = 11)
    (h9 : ∀ v ∈ highPoints S, 9 ≤ deg S v)
    (hz2 : ((E19FourHighProfiles.quads L).filter fun b => (b ∩ highPoints S).card = 0).card = 2) :
    False := by
  let H := highPoints S
  let W : Block := univ \ H
  let Q := E19FourHighProfiles.quads L
  let K := L3 L
  let T := K \ Q
  let Z := Q.filter fun b => (b ∩ H).card = 0
  let N := Q \ Z
  let J := N.filter fun b => (b ∩ H).card = 1
  let T₀ := T.filter fun b => (b ∩ H).card = 0
  let T₁ := T \ T₀
  let mQ := ∑ b ∈ Q, (b ∩ H).card
  let mT := ∑ b ∈ T, (b ∩ H).card
  have hW : W.card = 8 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hH]
  have hQL : Q ⊆ L := filter_subset _ _
  have hQ4 (b : Block) (hb : b ∈ Q) : b.card = 4 := (mem_filter.mp hb).2
  have hQK : Q ⊆ K := fun b hb => mem_filter.mpr ⟨hQL hb, by have := hQ4 b hb; omega⟩
  have hTL : T ⊆ L := sdiff_subset.trans (filter_subset _ _)
  have hT3 (b : Block) (hb : b ∈ T) : b.card = 3 := by
    obtain ⟨hbK, hbQ⟩ := mem_sdiff.mp hb
    have hbL := hTL hb
    have hlo : 3 ≤ b.card := (mem_filter.mp hbK).2
    have hhi := Frame.size_le h b hbL
    have hn : b.card ≠ 4 := fun eq => hbQ (mem_filter.mpr ⟨hbL, eq⟩)
    omega
  have ht : T.card = 8 := by
    change (K \ Q).card = 8
    rw [card_sdiff_of_subset hQK, hk, hq]
  have hNcard : N.card = 1 := by
    change (Q \ Z).card = 1
    rw [card_sdiff_of_subset (filter_subset _ _), hq, hz2]
  have hdegSplit (v : P) : deg T v + deg Q v = deg K v := by
    have hs : inc Q v ⊆ inc K v := filter_subset_filter _ hQK
    have hi : inc T v = inc K v \ inc Q v := by
      ext b; simp only [inc, mem_filter, mem_sdiff, T]; tauto
    change (inc T v).card + (inc Q v).card = (inc K v).card
    rw [hi, card_sdiff_of_subset hs]
    exact Nat.sub_add_cancel (card_le_card hs)
  have hvBud (v : P) (hv : v ∈ H) : deg T v + 2 * deg Q v ≤ 2 ∧ deg Q v ≤ 1 := by
    have hb := high_budget h hc (h9 v hv)
    change deg L v + deg K v + deg Q v = 11 ∧ deg Q v ≤ 1 ∧
      deg (E2 L) v + 2 * deg K v + deg Q v = 11 at hb
    have hm : deg S v ≤ deg L v := card_le_card (filter_subset_filter _ (CriticalCore.sub hc))
    have hs := hdegSplit v
    have := h9 v hv
    omega
  have hmQ_eq : (∑ v ∈ H, deg Q v) = mQ := E19FourHighQuad.incident_sum Q H
  have hmT_eq : (∑ v ∈ H, deg T v) = mT := E19FourHighQuad.incident_sum T H
  have hSumBud : mT + 2 * mQ ≤ 8 := by
    rw [← hmT_eq, ← hmQ_eq, mul_sum, ← sum_add_distrib]
    calc
      ∑ v ∈ H, (deg T v + 2 * deg Q v) ≤ ∑ _v ∈ H, 2 := sum_le_sum fun v hv => (hvBud v hv).1
      _ = 8 := by rw [sum_const, smul_eq_mul, hH]
  have hnpos (b : Block) (hb : b ∈ N) : 1 ≤ (b ∩ H).card := by
    have hx := mem_sdiff.mp hb
    by_contra! hh
    exact hx.2 (mem_filter.mpr ⟨hx.1, by omega⟩)
  have hNJ := singleton_hits N (show N ⊆ Q from sdiff_subset) hnpos
  change N.card + (N \ J).card ≤ mQ at hNJ
  have hT1pos (b : Block) (hb : b ∈ T₁) : 1 ≤ (b ∩ H).card := by
    have hx := mem_sdiff.mp hb
    by_contra! hh
    exact hx.2 (mem_filter.mpr ⟨hx.1, by omega⟩)
  have hT1hit := singleton_hits T₁ (show T₁ ⊆ T from sdiff_subset) hT1pos
  have hT1card : T₁.card = 8 - T₀.card := by
    change (T \ T₀).card = 8 - T₀.card
    rw [card_sdiff_of_subset (filter_subset _ _), ht]
  change Z.card = 2 at hz2
  obtain ⟨A, B, hAB, hZeq⟩ := card_eq_two.mp hz2
  have hAZ : A ∈ Z := hZeq.symm ▸ mem_insert_self A {B}
  have hBZ : B ∈ Z := hZeq.symm ▸ mem_insert_of_mem (mem_singleton_self B)
  obtain ⟨hAQ, ha0⟩ := mem_filter.mp hAZ
  obtain ⟨hBQ, hb0⟩ := mem_filter.mp hBZ
  have ⟨_, hJTlim, hRspec⟩ := two_empty_quads h hQL
    (show N ⊆ Q from sdiff_subset) (show J ⊆ N from filter_subset _ _)
    ((show T₀ ⊆ T from filter_subset _ _).trans hTL) hQ4
    (fun b hb => (mem_filter.mp hb).2)
    (fun b hb => hT3 b (mem_filter.mp hb).1)
    (fun b hb => (mem_filter.mp hb).2) hW hAQ hBQ hAB ha0 hb0
  have hT0le : T₀.card ≤ 8 := (card_le_card (filter_subset _ _ : T₀ ⊆ T)).trans_eq ht
  have hJle : J.card ≤ 1 := (card_le_card (filter_subset _ _ : J ⊆ N)).trans_eq hNcard
  have hJdiff : (N \ J).card = 1 - J.card := by
    rw [card_sdiff_of_subset (filter_subset _ _), hNcard]
  have hmQ1 : mQ = 1 := by omega
  have hJ1 : J.card = 1 := by omega
  have hT0_2 : T₀.card = 2 := by omega
  have hmT6 : mT = 6 := by omega
  have hT1_6 : T₁.card = 6 := by omega
  have hT1_hit1 (b : Block) (hb : b ∈ T₁) : (b ∩ H).card = 1 := by
    by_contra hne
    have hmem : b ∈ T₁ \ (T₁.filter fun x => (x ∩ H).card = 1) :=
      mem_sdiff.mpr ⟨hb, fun hf => hne (mem_filter.mp hf).2⟩
    have hpos := card_pos.mpr ⟨b, hmem⟩
    omega
  have hvEq (v : P) (hv : v ∈ H) : deg T v + 2 * deg Q v = 2 := by
    by_contra hne
    have hlt : deg T v + 2 * deg Q v < 2 := by have := (hvBud v hv).1; omega
    have hs := sum_erase_add H (fun w => deg T w + 2 * deg Q w) hv
    have hr : ∑ w ∈ H.erase v, (deg T w + 2 * deg Q w) ≤ 6 := by
      calc
        _ ≤ ∑ _w ∈ H.erase v, 2 := sum_le_sum fun w hw => (hvBud w (mem_of_mem_erase hw)).1
        _ = 6 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hv, hH]
    conv_rhs at hs => rw [sum_add_distrib, ← mul_sum, hmT_eq, hmQ_eq]
    omega
  obtain ⟨qJ, hJeq⟩ := card_eq_one.mp hJ1
  have hqJ_J : qJ ∈ J := hJeq.symm ▸ mem_singleton_self qJ
  have hqJ_Q : qJ ∈ Q := sdiff_subset (filter_subset _ _ hqJ_J)
  have hqJ_L : qJ ∈ L := hQL hqJ_Q
  have hqJ_H1 : (qJ ∩ H).card = 1 := (mem_filter.mp hqJ_J).2
  obtain ⟨h₀, hh0_eq⟩ := card_eq_one.mp hqJ_H1
  have hh0_in : h₀ ∈ qJ ∩ H := hh0_eq.symm ▸ mem_singleton_self h₀
  have hh0_qJ : h₀ ∈ qJ := (mem_inter.mp hh0_in).1
  have hh0_H : h₀ ∈ H := (mem_inter.mp hh0_in).2
  have hh0_degQ : deg Q h₀ = 1 := by
    have h1 : 1 ≤ deg Q h₀ := card_pos.mpr ⟨qJ, mem_filter.mpr ⟨hqJ_Q, hh0_qJ⟩⟩
    have h2 := (hvBud h₀ hh0_H).2
    omega
  have hh0_degT : deg T h₀ = 0 := by have := hvEq h₀ hh0_H; omega
  have hother_H : (H.erase h₀).card = 3 := by rw [card_erase_of_mem hh0_H, hH]
  obtain ⟨h₁, h₂, h₃, h12, h13, h23, hHrest⟩ := card_eq_three_ex hother_H
  have hH_mem (x : P) (hx : x ∈ ({h₁, h₂, h₃} : Block)) : x ∈ H ∧ x ≠ h₀ := by
    have : x ∈ H.erase h₀ := hHrest.symm ▸ hx
    exact ⟨mem_of_mem_erase this, (mem_erase.mp this).1⟩
  have hHeq : H = {h₀, h₁, h₂, h₃} := by rw [← insert_erase hh0_H, hHrest]
  have hJTne : (J ∪ T₀).Nonempty := ⟨qJ, mem_union_left _ hqJ_J⟩
  obtain ⟨hR1, hRsub⟩ := hRspec hJTne
  obtain ⟨r, hReq⟩ := card_eq_one.mp hR1
  have hr_R : r ∈ W \ (A ∪ B) := hReq.symm ▸ mem_singleton_self r
  have hr_W : r ∈ W := (mem_sdiff.mp hr_R).1
  have hr_nAB : r ∉ A ∪ B := (mem_sdiff.mp hr_R).2
  have hABsub : A ∪ B ⊆ W := union_subset (in_low_part ha0) (in_low_part hb0)
  change (W \ (A ∪ B)).card = 1 at hR1
  have hABle : (A ∪ B).card ≤ 8 := (card_le_card hABsub).trans_eq hW
  have hAU : (A ∪ B).card = 7 := by
    have := card_sdiff_of_subset hABsub
    omega
  have hABinter : (A ∩ B).card = 1 := by
    have hu := card_union_add_card_inter A B
    have ha4 := hQ4 A hAQ
    have hb4 := hQ4 B hBQ
    omega
  obtain ⟨x, hx_eq⟩ := card_eq_one.mp hABinter
  have hx_AB : x ∈ A ∩ B := hx_eq.symm ▸ mem_singleton_self x
  have hxA : x ∈ A := (mem_inter.mp hx_AB).1
  have hxB : x ∈ B := (mem_inter.mp hx_AB).2
  obtain ⟨t₁, t₂, ht12, hT0eq⟩ := card_eq_two.mp hT0_2
  have ht1_T0 : t₁ ∈ T₀ := hT0eq.symm ▸ mem_insert_self t₁ {t₂}
  have ht2_T0 : t₂ ∈ T₀ := hT0eq.symm ▸ mem_insert_of_mem (mem_singleton_self t₂)
  have hJT_elem (b : Block) (hb : b ∈ J ∪ T₀) :
      ∃ a ∈ A.erase x, ∃ c ∈ B.erase x, b \ H = {a, c, r} := by
    have hbL : b ∈ L := (mem_union.mp hb).elim (fun h => hQL (sdiff_subset (filter_subset _ _ h)))
      (fun h => hTL (filter_subset _ _ h))
    have hbr : r ∈ b := hRsub b hb hr_R
    have hblo : (b \ H).card = 3 := by
      rcases mem_union.mp hb with hj | ht0
      · have := pieces H b
        have := hQ4 b (sdiff_subset (filter_subset _ _ hj))
        have := (mem_filter.mp hj).2
        omega
      · have := pieces H b
        have := hT3 b (filter_subset _ _ ht0)
        have := (mem_filter.mp ht0).2
        omega
    have hneA : b ≠ A := fun he => hr_nAB (mem_union_left _ (he ▸ hbr))
    have hneB : b ≠ B := fun he => hr_nAB (mem_union_right _ (he ▸ hbr))
    have hbr' : r ∈ b \ H := mem_sdiff.mpr ⟨hbr, (mem_sdiff.mp hr_W).2⟩
    have h2 : ((b \ H).erase r).card = 2 := by rw [card_erase_of_mem hbr', hblo]
    have hsubAB : (b \ H).erase r ⊆ A ∪ B := by
      intro w hw
      have hwW : w ∈ W := mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp (mem_of_mem_erase hw)).2⟩
      by_contra hnot
      have hwR : w ∈ W \ (A ∪ B) := mem_sdiff.mpr ⟨hwW, hnot⟩
      rw [hReq, mem_singleton] at hwR
      exact (mem_erase.mp hw).1 hwR
    have hnx : x ∉ (b \ H).erase r := by
      intro hxin
      have hxb : x ∈ b := (mem_sdiff.mp (mem_of_mem_erase hxin)).1
      have hlinA := Frame.linear h b hbL A (hQL hAQ) hneA
      have hlinB := Frame.linear h b hbL B (hQL hBQ) hneB
      have hA1 : b ∩ A = {x} := eq_singleton_iff_unique_mem.mpr
        ⟨mem_inter.mpr ⟨hxb, hxA⟩, fun w hw => by
          by_contra hne
          have hs : ({w, x} : Block) ⊆ b ∩ A :=
            insert_subset hw (singleton_subset_iff.mpr (mem_inter.mpr ⟨hxb, hxA⟩))
          have := card_le_card hs; rw [card_pair hne] at this; omega⟩
      have hB1 : b ∩ B = {x} := eq_singleton_iff_unique_mem.mpr
        ⟨mem_inter.mpr ⟨hxb, hxB⟩, fun w hw => by
          by_contra hne
          have hs : ({w, x} : Block) ⊆ b ∩ B :=
            insert_subset hw (singleton_subset_iff.mpr (mem_inter.mpr ⟨hxb, hxB⟩))
          have := card_le_card hs; rw [card_pair hne] at this; omega⟩
      have hsubX : (b \ H).erase r ⊆ {x} := by
        intro w hw
        have hwb : w ∈ b := (mem_sdiff.mp (mem_of_mem_erase hw)).1
        rcases mem_union.mp (hsubAB hw) with hwA | hwB
        · exact hA1 ▸ mem_inter.mpr ⟨hwb, hwA⟩
        · exact hB1 ▸ mem_inter.mpr ⟨hwb, hwB⟩
      have := card_le_card hsubX
      rw [card_singleton, h2] at this
      omega
    obtain ⟨u, v, huv, hpair⟩ := card_eq_two.mp h2
    have hu_in : u ∈ (b \ H).erase r := hpair.symm ▸ mem_insert_self u {v}
    have hv_in : v ∈ (b \ H).erase r := hpair.symm ▸ mem_insert_of_mem (mem_singleton_self v)
    have hlinA := Frame.linear h b hbL A (hQL hAQ) hneA
    have hlinB := Frame.linear h b hbL B (hQL hBQ) hneB
    have huB : u ∈ b := (mem_sdiff.mp (mem_of_mem_erase hu_in)).1
    have hvB : v ∈ b := (mem_sdiff.mp (mem_of_mem_erase hv_in)).1
    have hux : u ≠ x := fun eq => hnx (eq ▸ hu_in)
    have hvx : v ≠ x := fun eq => hnx (eq ▸ hv_in)
    have hnotAA : ¬ (u ∈ A ∧ v ∈ A) := by
      rintro ⟨huA, hvA⟩
      have hs : ({u, v} : Block) ⊆ b ∩ A :=
        insert_subset (mem_inter.mpr ⟨huB, huA⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hvB, hvA⟩))
      have := card_le_card hs; rw [card_pair huv] at this; omega
    have hnotBB : ¬ (u ∈ B ∧ v ∈ B) := by
      rintro ⟨huB', hvB'⟩
      have hs : ({u, v} : Block) ⊆ b ∩ B :=
        insert_subset (mem_inter.mpr ⟨huB, huB'⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hvB, hvB'⟩))
      have := card_le_card hs; rw [card_pair huv] at this; omega
    have hre : b \ H = {u, v, r} := by
      rw [← insert_erase hbr', hpair]
      ext w; simp [or_comm, or_left_comm]
    rcases mem_union.mp (hsubAB hu_in) with huA | huB'
    · have hvB' : v ∈ B := (mem_union.mp (hsubAB hv_in)).resolve_left (fun hvA => hnotAA ⟨huA, hvA⟩)
      exact ⟨u, mem_erase.mpr ⟨hux, huA⟩, v, mem_erase.mpr ⟨hvx, hvB'⟩, hre⟩
    · have hvA : v ∈ A := (mem_union.mp (hsubAB hv_in)).resolve_right (fun hvB' => hnotBB ⟨huB', hvB'⟩)
      refine ⟨v, mem_erase.mpr ⟨hvx, hvA⟩, u, mem_erase.mpr ⟨hux, huB'⟩, ?_⟩
      rw [hre]; ext w; simp [or_comm, or_left_comm]
  obtain ⟨a₁, ha1A, b₁, hb1B, hqJ_lo⟩ := hJT_elem qJ (mem_union_left _ hqJ_J)
  obtain ⟨a₂, ha2A, b₂, hb2B, ht1_lo⟩ := hJT_elem t₁ (mem_union_right _ ht1_T0)
  obtain ⟨a₃, ha3A, b₃, hb3B, ht2_lo⟩ := hJT_elem t₂ (mem_union_right _ ht2_T0)
  have hqt1 : qJ ≠ t₁ := by
    intro eq; have := hQ4 qJ hqJ_Q; have := hT3 t₁ (filter_subset _ _ ht1_T0); rw [eq] at *; omega
  have hqt2 : qJ ≠ t₂ := by
    intro eq; have := hQ4 qJ hqJ_Q; have := hT3 t₂ (filter_subset _ _ ht2_T0); rw [eq] at *; omega
  have hdisj_r := low_disjoint h H r
    (union_subset ((filter_subset _ _).trans (sdiff_subset.trans hQL)) ((filter_subset _ _).trans hTL))
    (fun b hb => hRsub b hb hr_R)
  have hdisj_pair {u v : Block} (hu : u ∈ J ∪ T₀) (hv : v ∈ J ∪ T₀) (hne : u ≠ v)
      {p : P} (hpu : p ∈ u \ H) (hpv : p ∈ v \ H) (hpr : p ≠ r) : False :=
    disjoint_left.mp (hdisj_r (mem_coe.mpr hu) (mem_coe.mpr hv) hne)
      (mem_erase.mpr ⟨hpr, hpu⟩) (mem_erase.mpr ⟨hpr, hpv⟩)
  have hnrA (a : P) (ha : a ∈ A.erase x) : a ≠ r := fun eq => hr_nAB (mem_union_left _ (eq ▸ mem_of_mem_erase ha))
  have hnrB (b : P) (hb : b ∈ B.erase x) : b ≠ r := fun eq => hr_nAB (mem_union_right _ (eq ▸ mem_of_mem_erase hb))
  have ha12 : a₁ ≠ a₂ := fun eq => hdisj_pair (mem_union_left _ hqJ_J) (mem_union_right _ ht1_T0) hqt1
    (hqJ_lo.symm ▸ by simp) (ht1_lo.symm ▸ by simp [eq]) (hnrA a₁ ha1A)
  have ha13 : a₁ ≠ a₃ := fun eq => hdisj_pair (mem_union_left _ hqJ_J) (mem_union_right _ ht2_T0) hqt2
    (hqJ_lo.symm ▸ by simp) (ht2_lo.symm ▸ by simp [eq]) (hnrA a₁ ha1A)
  have ha23 : a₂ ≠ a₃ := fun eq => hdisj_pair (mem_union_right _ ht1_T0) (mem_union_right _ ht2_T0) ht12
    (ht1_lo.symm ▸ by simp) (ht2_lo.symm ▸ by simp [eq]) (hnrA a₂ ha2A)
  have hb12 : b₁ ≠ b₂ := fun eq => hdisj_pair (mem_union_left _ hqJ_J) (mem_union_right _ ht1_T0) hqt1
    (hqJ_lo.symm ▸ by simp) (ht1_lo.symm ▸ by simp [eq]) (hnrB b₁ hb1B)
  have hb13 : b₁ ≠ b₃ := fun eq => hdisj_pair (mem_union_left _ hqJ_J) (mem_union_right _ ht2_T0) hqt2
    (hqJ_lo.symm ▸ by simp) (ht2_lo.symm ▸ by simp [eq]) (hnrB b₁ hb1B)
  have hb23 : b₂ ≠ b₃ := fun eq => hdisj_pair (mem_union_right _ ht1_T0) (mem_union_right _ ht2_T0) ht12
    (ht1_lo.symm ▸ by simp) (ht2_lo.symm ▸ by simp [eq]) (hnrB b₂ hb2B)
  have hAeq : A = {x, a₁, a₂, a₃} := by
    symm
    apply eq_of_subset_of_card_le
    · exact insert_subset hxA (insert_subset (mem_of_mem_erase ha1A)
        (insert_subset (mem_of_mem_erase ha2A) (singleton_subset_iff.mpr (mem_of_mem_erase ha3A))))
    · rw [hQ4 A hAQ,
        card_insert_of_notMem (by simp [(mem_erase.mp ha1A).1.symm, (mem_erase.mp ha2A).1.symm, (mem_erase.mp ha3A).1.symm]),
        card_insert_of_notMem (by simp [ha12, ha13]), card_pair ha23]
  have hBeq : B = {x, b₁, b₂, b₃} := by
    symm
    apply eq_of_subset_of_card_le
    · exact insert_subset hxB (insert_subset (mem_of_mem_erase hb1B)
        (insert_subset (mem_of_mem_erase hb2B) (singleton_subset_iff.mpr (mem_of_mem_erase hb3B))))
    · rw [hQ4 B hBQ,
        card_insert_of_notMem (by simp [(mem_erase.mp hb1B).1.symm, (mem_erase.mp hb2B).1.symm, (mem_erase.mp hb3B).1.symm]),
        card_insert_of_notMem (by simp [hb12, hb13]), card_pair hb23]
  have hqJ_eq : qJ = {h₀, a₁, b₁, r} := by
    rw [← sdiff_union_inter qJ H, hqJ_lo, hh0_eq]
    ext w; simp [or_comm, or_left_comm]
  have ht1_eq : t₁ = {a₂, b₂, r} := by
    have h0 : t₁ ∩ H = ∅ := card_eq_zero.mp (mem_filter.mp ht1_T0).2
    rw [← sdiff_union_inter t₁ H, ht1_lo, h0, union_empty]
  have ht2_eq : t₂ = {a₃, b₃, r} := by
    have h0 : t₂ ∩ H = ∅ := card_eq_zero.mp (mem_filter.mp ht2_T0).2
    rw [← sdiff_union_inter t₂ H, ht2_lo, h0, union_empty]
  let vs : List P := [h₀, h₁, h₂, h₃, x, a₁, a₂, a₃, b₁, b₂, b₃, r]
  have hnd_vs : vs.Nodup := by
    have hH_nW (u v : P) (hu : u ∈ H) (hv : v ∈ W) : u ≠ v := fun eq => (mem_sdiff.mp hv).2 (eq ▸ hu)
    have hAB_disj (a b : P) (ha : a ∈ A.erase x) (hb : b ∈ B.erase x) : a ≠ b := by
      intro eq
      have : a ∈ A ∩ B := mem_inter.mpr ⟨mem_of_mem_erase ha, eq ▸ mem_of_mem_erase hb⟩
      rw [hx_eq, mem_singleton] at this
      exact (mem_erase.mp ha).1 this
    have hW_mem (u : P) (hu : u ∈ A ∪ B) : u ∈ W := hABsub hu
    have hx_nr : x ≠ r := fun eq => hr_nAB (mem_union_left _ (eq ▸ hxA))
    have h1 := hH_mem h₁ (by simp)
    have h2 := hH_mem h₂ (by simp)
    have h3 := hH_mem h₃ (by simp)
    simp only [vs, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true]
    refine ⟨⟨h1.2.symm, h2.2.symm, h3.2.symm,
        hH_nW h₀ x hh0_H (hW_mem x (mem_union_left _ hxA)),
        hH_nW h₀ a₁ hh0_H (hW_mem a₁ (mem_union_left _ (mem_of_mem_erase ha1A))),
        hH_nW h₀ a₂ hh0_H (hW_mem a₂ (mem_union_left _ (mem_of_mem_erase ha2A))),
        hH_nW h₀ a₃ hh0_H (hW_mem a₃ (mem_union_left _ (mem_of_mem_erase ha3A))),
        hH_nW h₀ b₁ hh0_H (hW_mem b₁ (mem_union_right _ (mem_of_mem_erase hb1B))),
        hH_nW h₀ b₂ hh0_H (hW_mem b₂ (mem_union_right _ (mem_of_mem_erase hb2B))),
        hH_nW h₀ b₃ hh0_H (hW_mem b₃ (mem_union_right _ (mem_of_mem_erase hb3B))),
        hH_nW h₀ r hh0_H hr_W⟩,
      ⟨h12, h13,
        hH_nW h₁ x h1.1 (hW_mem x (mem_union_left _ hxA)),
        hH_nW h₁ a₁ h1.1 (hW_mem a₁ (mem_union_left _ (mem_of_mem_erase ha1A))),
        hH_nW h₁ a₂ h1.1 (hW_mem a₂ (mem_union_left _ (mem_of_mem_erase ha2A))),
        hH_nW h₁ a₃ h1.1 (hW_mem a₃ (mem_union_left _ (mem_of_mem_erase ha3A))),
        hH_nW h₁ b₁ h1.1 (hW_mem b₁ (mem_union_right _ (mem_of_mem_erase hb1B))),
        hH_nW h₁ b₂ h1.1 (hW_mem b₂ (mem_union_right _ (mem_of_mem_erase hb2B))),
        hH_nW h₁ b₃ h1.1 (hW_mem b₃ (mem_union_right _ (mem_of_mem_erase hb3B))),
        hH_nW h₁ r h1.1 hr_W⟩,
      ⟨h23,
        hH_nW h₂ x h2.1 (hW_mem x (mem_union_left _ hxA)),
        hH_nW h₂ a₁ h2.1 (hW_mem a₁ (mem_union_left _ (mem_of_mem_erase ha1A))),
        hH_nW h₂ a₂ h2.1 (hW_mem a₂ (mem_union_left _ (mem_of_mem_erase ha2A))),
        hH_nW h₂ a₃ h2.1 (hW_mem a₃ (mem_union_left _ (mem_of_mem_erase ha3A))),
        hH_nW h₂ b₁ h2.1 (hW_mem b₁ (mem_union_right _ (mem_of_mem_erase hb1B))),
        hH_nW h₂ b₂ h2.1 (hW_mem b₂ (mem_union_right _ (mem_of_mem_erase hb2B))),
        hH_nW h₂ b₃ h2.1 (hW_mem b₃ (mem_union_right _ (mem_of_mem_erase hb3B))),
        hH_nW h₂ r h2.1 hr_W⟩,
      ⟨hH_nW h₃ x h3.1 (hW_mem x (mem_union_left _ hxA)),
        hH_nW h₃ a₁ h3.1 (hW_mem a₁ (mem_union_left _ (mem_of_mem_erase ha1A))),
        hH_nW h₃ a₂ h3.1 (hW_mem a₂ (mem_union_left _ (mem_of_mem_erase ha2A))),
        hH_nW h₃ a₃ h3.1 (hW_mem a₃ (mem_union_left _ (mem_of_mem_erase ha3A))),
        hH_nW h₃ b₁ h3.1 (hW_mem b₁ (mem_union_right _ (mem_of_mem_erase hb1B))),
        hH_nW h₃ b₂ h3.1 (hW_mem b₂ (mem_union_right _ (mem_of_mem_erase hb2B))),
        hH_nW h₃ b₃ h3.1 (hW_mem b₃ (mem_union_right _ (mem_of_mem_erase hb3B))),
        hH_nW h₃ r h3.1 hr_W⟩,
      ⟨(mem_erase.mp ha1A).1.symm, (mem_erase.mp ha2A).1.symm, (mem_erase.mp ha3A).1.symm,
        (mem_erase.mp hb1B).1.symm, (mem_erase.mp hb2B).1.symm, (mem_erase.mp hb3B).1.symm, hx_nr⟩,
      ⟨ha12, ha13, hAB_disj a₁ b₁ ha1A hb1B, hAB_disj a₁ b₂ ha1A hb2B, hAB_disj a₁ b₃ ha1A hb3B, hnrA a₁ ha1A⟩,
      ⟨ha23, hAB_disj a₂ b₁ ha2A hb1B, hAB_disj a₂ b₂ ha2A hb2B, hAB_disj a₂ b₃ ha2A hb3B, hnrA a₂ ha2A⟩,
      ⟨hAB_disj a₃ b₁ ha3A hb1B, hAB_disj a₃ b₂ ha3A hb2B, hAB_disj a₃ b₃ ha3A hb3B, hnrA a₃ ha3A⟩,
      ⟨hb12, hb13, hnrB b₁ hb1B⟩,
      ⟨hb23, hnrB b₂ hb2B⟩,
      hnrB b₃ hb3B⟩
  obtain ⟨e, he_val⟩ := equiv_of_list vs rfl hnd_vs
  have he0 : e 0 = h₀ := he_val 0
  have he1 : e 1 = h₁ := he_val 1
  have he2 : e 2 = h₂ := he_val 2
  have he3 : e 3 = h₃ := he_val 3
  have he4 : e 4 = x := he_val 4
  have he5 : e 5 = a₁ := he_val 5
  have he6 : e 6 = a₂ := he_val 6
  have he7 : e 7 = a₃ := he_val 7
  have he8 : e 8 = b₁ := he_val 8
  have he9 : e 9 = b₂ := he_val 9
  have he10 : e 10 = b₃ := he_val 10
  have he11 : e 11 = r := he_val 11
  let L' := renamed e L
  have hmem_map4 (i j k l : P) (hb : ({e i, e j, e k, e l} : Block) ∈ L) :
      ({i, j, k, l} : Block) ∈ L' :=
    (rename_mem e L _).mpr (by simpa [Finset.map_insert] using hb)
  have hmem_map3 (i j k : P) (hb : ({e i, e j, e k} : Block) ∈ L) :
      ({i, j, k} : Block) ∈ L' :=
    (rename_mem e L _).mpr (by simpa [Finset.map_insert] using hb)
  have hA' : ({4, 5, 6, 7} : Block) ∈ L' := hmem_map4 4 5 6 7 (by rw [he4, he5, he6, he7, ← hAeq]; exact hQL hAQ)
  have hB' : ({4, 8, 9, 10} : Block) ∈ L' := hmem_map4 4 8 9 10 (by rw [he4, he8, he9, he10, ← hBeq]; exact hQL hBQ)
  have hJ' : ({0, 5, 8, 11} : Block) ∈ L' := hmem_map4 0 5 8 11 (by rw [he0, he5, he8, he11, ← hqJ_eq]; exact hqJ_L)
  have ht1' : ({6, 9, 11} : Block) ∈ L' := hmem_map3 6 9 11 (by rw [he6, he9, he11, ← ht1_eq]; exact hTL (filter_subset _ _ ht1_T0))
  have ht2' : ({7, 10, 11} : Block) ∈ L' := hmem_map3 7 10 11 (by rw [he7, he10, he11, ← ht2_eq]; exact hTL (filter_subset _ _ ht2_T0))
  have hcard_map_eq (b : Block) : (b.map e.symm.toEmbedding).card = b.card := card_map _
  have hBase5_back : ∀ m ∈ alphaBase5, decode m ∈ L' ∧ 3 ≤ (decode m).card := by
    intro m hm
    simp only [alphaBase5, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl
    · rw [show m4 4 5 6 7 = encode ({4, 5, 6, 7} : Block) from (encode_quad 4 5 6 7).symm, decode_encode]
      have hc4 : ({4, 5, 6, 7} : Block).card = 4 := by
        have := hQ4 A hAQ; rw [← hcard_map_eq A, hAeq, ← he4, ← he5, ← he6, ← he7] at this; simpa using this
      exact ⟨hA', by omega⟩
    · rw [show m4 4 8 9 10 = encode ({4, 8, 9, 10} : Block) from (encode_quad 4 8 9 10).symm, decode_encode]
      have hc4 : ({4, 8, 9, 10} : Block).card = 4 := by
        have := hQ4 B hBQ; rw [← hcard_map_eq B, hBeq, ← he4, ← he8, ← he9, ← he10] at this; simpa using this
      exact ⟨hB', by omega⟩
    · rw [show m4 0 5 8 11 = encode ({0, 5, 8, 11} : Block) from (encode_quad 0 5 8 11).symm, decode_encode]
      have hc4 : ({0, 5, 8, 11} : Block).card = 4 := by
        have := hQ4 qJ hqJ_Q; rw [← hcard_map_eq qJ, hqJ_eq, ← he0, ← he5, ← he8, ← he11] at this; simpa using this
      exact ⟨hJ', by omega⟩
    · rw [show m3 6 9 11 = encode ({6, 9, 11} : Block) from (encode_triple 6 9 11).symm, decode_encode]
      have hc3 : ({6, 9, 11} : Block).card = 3 := by
        have := hT3 t₁ (filter_subset _ _ ht1_T0); rw [← hcard_map_eq t₁, ht1_eq, ← he6, ← he9, ← he11] at this; simpa using this
      exact ⟨ht1', by omega⟩
    · rw [show m3 7 10 11 = encode ({7, 10, 11} : Block) from (encode_triple 7 10 11).symm, decode_encode]
      have hc3 : ({7, 10, 11} : Block).card = 3 := by
        have := hT3 t₂ (filter_subset _ _ ht2_T0); rw [← hcard_map_eq t₂, ht2_eq, ← he7, ← he10, ← he11] at this; simpa using this
      exact ⟨ht2', by omega⟩
  have hH_iff (i : P) : e i ∈ H ↔ i.val < 4 := by
    rw [hHeq]
    constructor
    · intro hi
      simp only [mem_insert, mem_singleton] at hi
      rcases hi with h0 | h1 | h2 | h3
      · have := e.injective (h0.trans he0.symm); subst this; decide
      · have := e.injective (h1.trans he1.symm); subst this; decide
      · have := e.injective (h2.trans he2.symm); subst this; decide
      · have := e.injective (h3.trans he3.symm); subst this; decide
    · intro hi
      have hi' : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by omega
      rcases hi' with h0 | h1 | h2 | h3
      · have : i = 0 := Fin.ext h0; simp [this, he0]
      · have : i = 1 := Fin.ext h1; simp [this, he1]
      · have : i = 2 := Fin.ext h2; simp [this, he2]
      · have : i = 3 := Fin.ext h3; simp [this, he3]
  have hT1_of_hi (i : P) (hi1 : i = 1 ∨ i = 2 ∨ i = 3) :
      ∃ a b : P × P,
        a ∈ alphaRem7 ∧ b ∈ alphaRem7 ∧ pairLt a b = true ∧ pairDisj a b = true ∧
        ({i, a.1, a.2} : Block) ∈ L' ∧ ({i, b.1, b.2} : Block) ∈ L' ∧
        ∀ c ∈ T₁, e i ∈ c → c.map e.symm.toEmbedding = {i, a.1, a.2} ∨
          c.map e.symm.toEmbedding = {i, b.1, b.2} := by
    have heiH : e i ∈ H := (hH_iff i).mpr (by rcases hi1 with rfl | rfl | rfl <;> decide)
    have hne0 : e i ≠ h₀ := by
      rw [← he0]; intro eq; have := e.injective eq; rcases hi1 with rfl | rfl | rfl <;> simp at this
    have hdegQ0 : deg Q (e i) = 0 := by
      by_contra hpos
      obtain ⟨q, hq_inc⟩ := card_pos.mp (show 0 < deg Q (e i) by omega)
      obtain ⟨hqQ, hq_ei⟩ := mem_filter.mp hq_inc
      have hqN : q ∈ N := mem_sdiff.mpr ⟨hqQ, fun hqz => by
        have := (mem_filter.mp hqz).2
        have := card_pos.mpr (show (q ∩ H).Nonempty from ⟨e i, mem_inter.mpr ⟨hq_ei, heiH⟩⟩)
        omega⟩
      have hqJ' : q = qJ := by
        have hNJeq : N = J := (eq_of_subset_of_card_le (show J ⊆ N from filter_subset _ _) (by omega)).symm
        rw [hNJeq, hJeq, mem_singleton] at hqN; exact hqN
      rw [hqJ'] at hq_ei
      have : e i ∈ qJ ∩ H := mem_inter.mpr ⟨hq_ei, heiH⟩
      rw [hh0_eq, mem_singleton] at this
      exact hne0 this
    have hdegT2 : deg T (e i) = 2 := by have := hvEq (e i) heiH; omega
    have hinc_eq : inc T (e i) = inc T₁ (e i) := by
      ext b
      simp only [inc, mem_filter, T₁, mem_sdiff]
      refine ⟨fun ⟨hbT, hbi⟩ => ⟨⟨hbT, fun hb0 => ?_⟩, hbi⟩, fun ⟨⟨hbT, _⟩, hbi⟩ => ⟨hbT, hbi⟩⟩
      have := (mem_filter.mp hb0).2
      have := card_pos.mpr (show (b ∩ H).Nonempty from ⟨e i, mem_inter.mpr ⟨hbi, heiH⟩⟩)
      omega
    have hcard2 : (inc T₁ (e i)).card = 2 := by rw [← hinc_eq]; exact hdegT2
    obtain ⟨c₁, c₂, hc12, hpair_c⟩ := card_eq_two.mp hcard2
    have extract_pair (c : Block) (hc_in : c ∈ inc T₁ (e i)) :
        ∃ p : P × P, p ∈ alphaRem7 ∧ c.map e.symm.toEmbedding = {i, p.1, p.2} := by
      obtain ⟨hcT1, hcei⟩ := mem_filter.mp hc_in
      have hcT : c ∈ T := sdiff_subset hcT1
      have hc3 : c.card = 3 := hT3 c hcT
      have hcH1 : (c ∩ H).card = 1 := hT1_hit1 c hcT1
      have hclo2 : (c \ H).card = 2 := by have := pieces H c; omega
      let c' := c.map e.symm.toEmbedding
      have hc'_L' : c' ∈ L' := (rename_mem e L c').mpr (by simpa [c', map_map] using hTL hcT)
      have hlo'_card : ((c \ H).map e.symm.toEmbedding).card = 2 := by rw [card_map, hclo2]
      obtain ⟨u, v, huv, hlo_eq⟩ := card_eq_two.mp hlo'_card
      have hlt : ∃ p1 p2 : P, p1 < p2 ∧ ({u, v} : Block) = {p1, p2} := by
        rcases lt_or_gt_of_ne huv with h1 | h1
        · exact ⟨u, v, h1, rfl⟩
        · exact ⟨v, u, h1, pair_comm u v⟩
      obtain ⟨p1, p2, hp12, hp_eq⟩ := hlt
      rw [hp_eq] at hlo_eq
      have hp_lo (w : P) (hw : w ∈ ({p1, p2} : Block)) : 4 ≤ w.val ∧ w ∈ c' := by
        have hw' : w ∈ (c \ H).map e.symm.toEmbedding := hlo_eq.symm ▸ hw
        obtain ⟨z, hz, rfl⟩ := mem_map.mp hw'
        have hzH : z ∉ H := (mem_sdiff.mp hz).2
        have hge : 4 ≤ (e.symm z).val := by
          by_contra hlt4
          have hz' : e (e.symm z) ∈ H := (hH_iff (e.symm z)).mpr (by omega)
          exact hzH (by simpa using hz')
        exact ⟨hge, mem_map.mpr ⟨z, (mem_sdiff.mp hz).1, rfl⟩⟩
      have hciH : c ∩ H = {e i} := eq_singleton_iff_unique_mem.mpr
        ⟨mem_inter.mpr ⟨hcei, heiH⟩, fun w hw => by
          by_contra hne
          have hs : ({w, e i} : Block) ⊆ c ∩ H :=
            insert_subset hw (singleton_subset_iff.mpr (mem_inter.mpr ⟨hcei, heiH⟩))
          have := card_le_card hs; rw [card_pair hne] at this; omega⟩
      have hc'_eq : c' = {i, p1, p2} := by
        have hs : c = (c \ H) ∪ (c ∩ H) := (sdiff_union_inter c H).symm
        calc c' = ((c \ H) ∪ (c ∩ H)).map e.symm.toEmbedding := by rw [← hs]
          _ = (c \ H).map e.symm.toEmbedding ∪ (c ∩ H).map e.symm.toEmbedding := Finset.map_union _ _
          _ = {p1, p2} ∪ {i} := by rw [hlo_eq, hciH]; simp
          _ = {i, p1, p2} := by ext w; simp [or_comm, or_left_comm]
      have hprem : (p1, p2) ∈ alphaRem7 := by
        apply alpha_uncovered_in_rem7 p1 p2 (hp_lo p1 (by simp)).1 hp12
        intro m hm
        by_contra hboth
        simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq] at hboth
        have ⟨hmL, _⟩ := hBase5_back m hm
        have hne_cm : c' ≠ decode m := by
          intro eq
          rw [eq] at hc'_eq
          have hmem_i : i ∈ decode m := hc'_eq ▸ by simp
          have hbi : m.testBit i.val = true := (mem_filter.mp hmem_i).2
          have := alphaBase5_no_hi hi1 hm
          rw [this] at hbi; contradiction
        have hsub : ({p1, p2} : Block) ⊆ c' ∩ decode m :=
          insert_subset (mem_inter.mpr ⟨(hp_lo p1 (by simp)).2, mem_filter.mpr ⟨mem_univ _, hboth.1⟩⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨(hp_lo p2 (by simp)).2, mem_filter.mpr ⟨mem_univ _, hboth.2⟩⟩))
        have hcard := card_le_card hsub
        rw [card_pair hp12.ne] at hcard
        have hl := rename_linear e h c' hc'_L' (decode m) hmL hne_cm
        omega
      exact ⟨(p1, p2), hprem, hc'_eq⟩
    have hc1_in : c₁ ∈ inc T₁ (e i) := hpair_c.symm ▸ mem_insert_self c₁ {c₂}
    have hc2_in : c₂ ∈ inc T₁ (e i) := hpair_c.symm ▸ mem_insert_of_mem (mem_singleton_self c₂)
    obtain ⟨p₁, hp1_rem, hc1_eq⟩ := extract_pair c₁ hc1_in
    obtain ⟨p₂, hp2_rem, hc2_eq⟩ := extract_pair c₂ hc2_in
    have hc1'_L' : ({i, p₁.1, p₁.2} : Block) ∈ L' := by
      rw [← hc1_eq]; exact (rename_mem e L _).mpr (by simpa [map_map] using hTL (sdiff_subset (mem_filter.mp hc1_in).1))
    have hc2'_L' : ({i, p₂.1, p₂.2} : Block) ∈ L' := by
      rw [← hc2_eq]; exact (rename_mem e L _).mpr (by simpa [map_map] using hTL (sdiff_subset (mem_filter.mp hc2_in).1))
    have hc12' : ({i, p₁.1, p₁.2} : Block) ≠ ({i, p₂.1, p₂.2} : Block) := by
      rw [← hc1_eq, ← hc2_eq]; exact fun eq => hc12 (map_injective _ eq)
    have hdisj12 : pairDisj p₁ p₂ = true := by
      simp only [pairDisj, beq_iff_eq]
      apply Nat.eq_of_testBit_eq
      intro k
      by_contra hboth
      simp only [Nat.testBit_and, Nat.zero_testBit, Bool.not_eq_false, Bool.and_eq_true] at hboth
      have hk1 : p₁.1.val = k ∨ p₁.2.val = k := by
        simpa [m2, Nat.testBit_or, Nat.testBit_two_pow] using hboth.1
      have hk2 : p₂.1.val = k ∨ p₂.2.val = k := by
        simpa [m2, Nat.testBit_or, Nat.testBit_two_pow] using hboth.2
      have hklt : k < 12 := by rcases hk1 with rfl | rfl <;> exact Fin.isLt _
      let w : P := ⟨k, hklt⟩
      have hw1 : w ∈ ({i, p₁.1, p₁.2} : Block) := by
        rcases hk1 with h1 | h1
        · have : p₁.1 = w := Fin.ext h1; simp [this]
        · have : p₁.2 = w := Fin.ext h1; simp [this]
      have hw2 : w ∈ ({i, p₂.1, p₂.2} : Block) := by
        rcases hk2 with h2 | h2
        · have : p₂.1 = w := Fin.ext h2; simp [this]
        · have : p₂.2 = w := Fin.ext h2; simp [this]
      have hwi : w ≠ i := by
        have h4 : 4 ≤ w.val := by
          change 4 ≤ k
          have hs := alphaRem7_spec hp1_rem
          rcases hk1 with h1 | h1
          · rw [← h1]; exact hs.2.1
          · rw [← h1]; exact hs.2.2
        intro eq
        have hv : w.val = i.val := congrArg Fin.val eq
        rcases hi1 with rfl | rfl | rfl <;> omega
      have hsub : ({i, w} : Block) ⊆ ({i, p₁.1, p₁.2} : Block) ∩ ({i, p₂.1, p₂.2} : Block) :=
        insert_subset (mem_inter.mpr ⟨by simp, by simp⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨hw1, hw2⟩))
      have hcard := card_le_card hsub
      rw [card_pair hwi.symm] at hcard
      have hl := rename_linear e h _ hc1'_L' _ hc2'_L' hc12'
      omega
    have hp12_ne : p₁ ≠ p₂ := by
      intro eq; subst eq; exact hc12' rfl
    have hkey_ne : 12 * p₁.1.val + p₁.2.val ≠ 12 * p₂.1.val + p₂.2.val := by
      intro eq
      have h1 : p₁.1.val = p₂.1.val := by have := p₁.2.isLt; have := p₂.2.isLt; omega
      have h2 : p₁.2.val = p₂.2.val := by have := p₁.2.isLt; have := p₂.2.isLt; omega
      exact hp12_ne (Prod.ext (Fin.ext h1) (Fin.ext h2))
    have hall (c : Block) (hcT1 : c ∈ T₁) (hcei : e i ∈ c) :
        c.map e.symm.toEmbedding = {i, p₁.1, p₁.2} ∨ c.map e.symm.toEmbedding = {i, p₂.1, p₂.2} := by
      have : c ∈ inc T₁ (e i) := mem_filter.mpr ⟨hcT1, hcei⟩
      rw [hpair_c, mem_insert, mem_singleton] at this
      exact this.imp (fun h => by rw [h]; exact hc1_eq) (fun h => by rw [h]; exact hc2_eq)
    rcases lt_or_gt_of_ne hkey_ne with hlt | hgt
    · exact ⟨p₁, p₂, hp1_rem, hp2_rem, decide_eq_true hlt, hdisj12, hc1'_L', hc2'_L', hall⟩
    · refine ⟨p₂, p₁, hp2_rem, hp1_rem, decide_eq_true hgt, ?_, hc2'_L', hc1'_L',
        fun c hc1 hcei => (hall c hc1 hcei).symm⟩
      simpa [pairDisj, Nat.and_comm] using hdisj12
  obtain ⟨a₁', b₁', ha1r, hb1r, h1lt, h1d, h1aL, h1bL, h1all⟩ := hT1_of_hi 1 (Or.inl rfl)
  obtain ⟨a₂', b₂', ha2r, hb2r, h2lt, h2d, h2aL, h2bL, h2all⟩ := hT1_of_hi 2 (Or.inr (Or.inl rfl))
  obtain ⟨a₃', b₃', ha3r, hb3r, h3lt, h3d, h3aL, h3bL, h3all⟩ := hT1_of_hi 3 (Or.inr (Or.inr rfl))
  have hdiff_h {i j : P} {p q : P × P} (hi4 : i.val < 4) (hij : i ≠ j)
      (hp : ({i, p.1, p.2} : Block) ∈ L') (hq : ({j, q.1, q.2} : Block) ∈ L')
      (hpr : p ∈ alphaRem7) : p ≠ q := by
    intro eq; subst eq
    have hsp := alphaRem7_spec hpr
    have hne_blk : ({i, p.1, p.2} : Block) ≠ ({j, p.1, p.2} : Block) := by
      intro heq
      have hi_in : i ∈ ({j, p.1, p.2} : Block) := heq ▸ by simp
      simp only [mem_insert, mem_singleton] at hi_in
      rcases hi_in with rfl | rfl | rfl
      · exact hij rfl
      · omega
      · omega
    have hsub : ({p.1, p.2} : Block) ⊆ ({i, p.1, p.2} : Block) ∩ ({j, p.1, p.2} : Block) :=
      insert_subset (mem_inter.mpr ⟨by simp, by simp⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨by simp, by simp⟩))
    have hc' := card_le_card hsub
    rw [card_pair hsp.1.ne] at hc'
    have hl := rename_linear e h _ hp _ hq hne_blk
    omega
  have hlt_ne {a b : P × P} (hlt : pairLt a b = true) : a ≠ b := by
    intro eq; subst eq; simp [pairLt] at hlt
  have hnd6 : [a₁', b₁', a₂', b₂', a₃', b₃'].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true]
    refine ⟨⟨hlt_ne h1lt,
        hdiff_h (by decide) (by decide) h1aL h2aL ha1r,
        hdiff_h (by decide) (by decide) h1aL h2bL ha1r,
        hdiff_h (by decide) (by decide) h1aL h3aL ha1r,
        hdiff_h (by decide) (by decide) h1aL h3bL ha1r⟩,
      ⟨hdiff_h (by decide) (by decide) h1bL h2aL hb1r,
        hdiff_h (by decide) (by decide) h1bL h2bL hb1r,
        hdiff_h (by decide) (by decide) h1bL h3aL hb1r,
        hdiff_h (by decide) (by decide) h1bL h3bL hb1r⟩,
      ⟨hlt_ne h2lt,
        hdiff_h (by decide) (by decide) h2aL h3aL ha2r,
        hdiff_h (by decide) (by decide) h2aL h3bL ha2r⟩,
      ⟨hdiff_h (by decide) (by decide) h2bL h3aL hb2r,
        hdiff_h (by decide) (by decide) h2bL h3bL hb2r⟩,
      hlt_ne h3lt⟩
  let S6 : Finset (P × P) := [a₁', b₁', a₂', b₂', a₃', b₃'].toFinset
  have hS6_card : S6.card = 6 := by
    rw [List.toFinset_card_of_nodup hnd6]; rfl
  have hS6_sub : S6 ⊆ alphaRem7.toFinset := by
    intro p hp
    simp only [S6, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hp ⊢
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hrem_pos : 0 < (alphaRem7.toFinset \ S6).card := by
    rw [card_sdiff_of_subset hS6_sub, hS6_card, List.toFinset_card_of_nodup alphaRem7_nodup]
    decide
  obtain ⟨p0, hp0_in⟩ := card_pos.mp hrem_pos
  have hp0_rem : p0 ∈ alphaRem7 := List.mem_toFinset.mp (mem_sdiff.mp hp0_in).1
  have hp0_not : p0 ∉ [a₁', b₁', a₂', b₂', a₃', b₃'] := fun hm =>
    (mem_sdiff.mp hp0_in).2 (List.mem_toFinset.mpr hm)
  let large := alphaBase5 ++ [m3 1 a₁'.1.val a₁'.2.val, m3 1 b₁'.1.val b₁'.2.val,
    m3 2 a₂'.1.val a₂'.2.val, m3 2 b₂'.1.val b₂'.2.val,
    m3 3 a₃'.1.val a₃'.2.val, m3 3 b₃'.1.val b₃'.2.val]
  have hmem_alpha : large ∈ alphaList :=
    mem_alphaList_of hp0_rem ha1r hb1r ha2r hb2r ha3r hb3r
      (List.nodup_cons.mpr ⟨hp0_not, hnd6⟩) h1lt h1d h2lt h2d h3lt h3d
  have hBack : ∀ m ∈ large, decode m ∈ L' ∧ 3 ≤ (decode m).card := by
    intro m hm
    rcases List.mem_append.mp hm with hm5 | hm6
    · exact hBase5_back m hm5
    · have htri_card (i : P) (hi4 : i.val < 4) (p : P × P) (hp : p ∈ alphaRem7) :
          ({i, p.1, p.2} : Block).card = 3 := by
        have hsp := alphaRem7_spec hp
        have hne1 : i ≠ p.1 := fun eq => by rw [eq] at hi4; omega
        have hne2 : i ≠ p.2 := fun eq => by rw [eq] at hi4; omega
        rw [card_insert_of_notMem (by simp [hne1, hne2]), card_pair hsp.1.ne]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm6
      rcases hm6 with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [show m3 1 a₁'.1.val a₁'.2.val = encode ({1, a₁'.1, a₁'.2} : Block) from (encode_triple 1 _ _).symm, decode_encode]; exact ⟨h1aL, by rw [htri_card 1 (by decide) a₁' ha1r]⟩
      · rw [show m3 1 b₁'.1.val b₁'.2.val = encode ({1, b₁'.1, b₁'.2} : Block) from (encode_triple 1 _ _).symm, decode_encode]; exact ⟨h1bL, by rw [htri_card 1 (by decide) b₁' hb1r]⟩
      · rw [show m3 2 a₂'.1.val a₂'.2.val = encode ({2, a₂'.1, a₂'.2} : Block) from (encode_triple 2 _ _).symm, decode_encode]; exact ⟨h2aL, by rw [htri_card 2 (by decide) a₂' ha2r]⟩
      · rw [show m3 2 b₂'.1.val b₂'.2.val = encode ({2, b₂'.1, b₂'.2} : Block) from (encode_triple 2 _ _).symm, decode_encode]; exact ⟨h2bL, by rw [htri_card 2 (by decide) b₂' hb2r]⟩
      · rw [show m3 3 a₃'.1.val a₃'.2.val = encode ({3, a₃'.1, a₃'.2} : Block) from (encode_triple 3 _ _).symm, decode_encode]; exact ⟨h3aL, by rw [htri_card 3 (by decide) a₃' ha3r]⟩
      · rw [show m3 3 b₃'.1.val b₃'.2.val = encode ({3, b₃'.1, b₃'.2} : Block) from (encode_triple 3 _ _).symm, decode_encode]; exact ⟨h3bL, by rw [htri_card 3 (by decide) b₃' hb3r]⟩
  have hL3 : ∀ b ∈ L', 3 ≤ b.card → encode b ∈ large := by
    intro b hb hb3
    let c := b.map e.toEmbedding
    have hcL : c ∈ L := (rename_mem e L b).mp hb
    have hb_eq : b = c.map e.symm.toEmbedding := by simp [c, map_map]
    have hcK : c ∈ K := mem_filter.mpr ⟨hcL, by simpa [c] using hb3⟩
    by_cases hcQ : c ∈ Q
    · by_cases hcZ : c ∈ Z
      · rw [hZeq, mem_insert, mem_singleton] at hcZ
        apply List.mem_append_left
        rcases hcZ with rfl | rfl
        · have : b = {4, 5, 6, 7} := by rw [hb_eq, hAeq, ← he4, ← he5, ← he6, ← he7]; simp
          rw [this, encode_quad]; simp [alphaBase5]
        · have : b = {4, 8, 9, 10} := by rw [hb_eq, hBeq, ← he4, ← he8, ← he9, ← he10]; simp
          rw [this, encode_quad]; simp [alphaBase5]
      · have hcN : c ∈ N := mem_sdiff.mpr ⟨hcQ, hcZ⟩
        have hNJeq : N = J := (eq_of_subset_of_card_le (show J ⊆ N from filter_subset _ _) (by omega)).symm
        rw [hNJeq, hJeq, mem_singleton] at hcN
        subst hcN
        apply List.mem_append_left
        have : b = {0, 5, 8, 11} := by rw [hb_eq, hqJ_eq, ← he0, ← he5, ← he8, ← he11]; simp
        rw [this, encode_quad]; simp [alphaBase5]
    · have hcT : c ∈ T := mem_sdiff.mpr ⟨hcK, hcQ⟩
      by_cases hcT0 : c ∈ T₀
      · rw [hT0eq, mem_insert, mem_singleton] at hcT0
        apply List.mem_append_left
        rcases hcT0 with rfl | rfl
        · have : b = {6, 9, 11} := by rw [hb_eq, ht1_eq, ← he6, ← he9, ← he11]; simp
          rw [this, encode_triple]; simp [alphaBase5]
        · have : b = {7, 10, 11} := by rw [hb_eq, ht2_eq, ← he7, ← he10, ← he11]; simp
          rw [this, encode_triple]; simp [alphaBase5]
      · have hcT1 : c ∈ T₁ := mem_sdiff.mpr ⟨hcT, hcT0⟩
        obtain ⟨hv, hvh⟩ := card_pos.mp (show 0 < (c ∩ H).card by rw [hT1_hit1 c hcT1]; decide)
        obtain ⟨hvc, hvH⟩ := mem_inter.mp hvh
        rw [hHeq, mem_insert, mem_insert, mem_insert, mem_singleton] at hvH
        apply List.mem_append_right
        rcases hvH with hv0 | hv1 | hv2 | hv3
        · have : 0 < deg T h₀ := card_pos.mpr ⟨c, mem_filter.mpr ⟨hcT, hv0 ▸ hvc⟩⟩
          omega
        · rcases h1all c hcT1 (he1.symm ▸ hv1 ▸ hvc) with h1 | h1
          · rw [hb_eq, h1, encode_triple]; simp
          · rw [hb_eq, h1, encode_triple]; simp
        · rcases h2all c hcT1 (he2.symm ▸ hv2 ▸ hvc) with h2 | h2
          · rw [hb_eq, h2, encode_triple]; simp
          · rw [hb_eq, h2, encode_triple]; simp
        · rcases h3all c hcT1 (he3.symm ▸ hv3 ▸ hvc) with h3 | h3
          · rw [hb_eq, h3, encode_triple]; simp
          · rw [hb_eq, h3, encode_triple]; simp
  exact close_of_colorable hc
    (completeMasks_sound h e hL3 hBack (List.all_eq_true.mp alpha_ok large hmem_alpha))

/- Case beta: Z.card = 1, Q.card = 3, T.card = 8, (E2 L).card = 24. -/

set_option maxHeartbeats 4000000 in
private theorem case_beta {L S : Space} (h : Frame L) (hc : CriticalCore L S)
    (hH : (highPoints S).card = 4) (he : (E2 L).card = 24)
    (hq : (E19FourHighProfiles.quads L).card = 3) (hk : (L3 L).card = 11)
    (h9 : ∀ v ∈ highPoints S, 9 ≤ deg S v)
    (hz1 : ((E19FourHighProfiles.quads L).filter fun b => (b ∩ highPoints S).card = 0).card = 1) :
    False := by
  let H := highPoints S
  let W : Block := univ \ H
  let Q := E19FourHighProfiles.quads L
  let K := L3 L
  let T := K \ Q
  let Z := Q.filter fun b => (b ∩ H).card = 0
  let N := Q \ Z
  let J := N.filter fun b => (b ∩ H).card = 1
  let T₀ := T.filter fun b => (b ∩ H).card = 0
  let T₁ := T \ T₀
  let P₀ := (E2 L).filter fun b => (b ∩ H).card = 0
  let I := (E2 L).filter fun b => b ⊆ H
  let mQ := ∑ b ∈ Q, (b ∩ H).card
  let mT := ∑ b ∈ T, (b ∩ H).card
  have hW : W.card = 8 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hH]
  have hQL : Q ⊆ L := filter_subset _ _
  have hQ4 (b : Block) (hb : b ∈ Q) : b.card = 4 := (mem_filter.mp hb).2
  have hQK : Q ⊆ K := fun b hb => mem_filter.mpr ⟨hQL hb, by have := hQ4 b hb; omega⟩
  have hTL : T ⊆ L := sdiff_subset.trans (filter_subset _ _)
  have hT3 (b : Block) (hb : b ∈ T) : b.card = 3 := by
    obtain ⟨hbK, hbQ⟩ := mem_sdiff.mp hb
    have hbL := hTL hb
    have hlo : 3 ≤ b.card := (mem_filter.mp hbK).2
    have hhi := Frame.size_le h b hbL
    have hn : b.card ≠ 4 := fun eq => hbQ (mem_filter.mpr ⟨hbL, eq⟩)
    omega
  have ht : T.card = 8 := by
    change (K \ Q).card = 8
    rw [card_sdiff_of_subset hQK, hk, hq]
  have hNcard : N.card = 2 := by
    change (Q \ Z).card = 2
    rw [card_sdiff_of_subset (filter_subset _ _), hq, hz1]
  have hdegSplit (v : P) : deg T v + deg Q v = deg K v := by
    have hs : inc Q v ⊆ inc K v := filter_subset_filter _ hQK
    have hi : inc T v = inc K v \ inc Q v := by
      ext b; simp only [inc, mem_filter, mem_sdiff, T]; tauto
    change (inc T v).card + (inc Q v).card = (inc K v).card
    rw [hi, card_sdiff_of_subset hs]
    exact Nat.sub_add_cancel (card_le_card hs)
  have hvBud (v : P) (hv : v ∈ H) :
      deg T v + 2 * deg Q v ≤ 2 ∧ deg Q v ≤ 1 ∧
        deg (E2 L) v + 2 * deg T v + 3 * deg Q v = 11 := by
    have hb := high_budget h hc (h9 v hv)
    change deg L v + deg K v + deg Q v = 11 ∧ deg Q v ≤ 1 ∧
      deg (E2 L) v + 2 * deg K v + deg Q v = 11 at hb
    have hm : deg S v ≤ deg L v := card_le_card (filter_subset_filter _ (CriticalCore.sub hc))
    have hs := hdegSplit v
    have := h9 v hv
    omega
  have hmQ_eq : (∑ v ∈ H, deg Q v) = mQ := E19FourHighQuad.incident_sum Q H
  have hmT_eq : (∑ v ∈ H, deg T v) = mT := E19FourHighQuad.incident_sum T H
  have hSumBud : mT + 2 * mQ ≤ 8 := by
    rw [← hmT_eq, ← hmQ_eq, mul_sum, ← sum_add_distrib]
    calc
      ∑ v ∈ H, (deg T v + 2 * deg Q v) ≤ ∑ _v ∈ H, 2 := sum_le_sum fun v hv => (hvBud v hv).1
      _ = 8 := by rw [sum_const, smul_eq_mul, hH]
  have hSumE2 : (∑ v ∈ H, deg (E2 L) v) + 2 * mT + 3 * mQ = 44 := by
    rw [← hmT_eq, ← hmQ_eq, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    calc
      ∑ v ∈ H, (deg (E2 L) v + 2 * deg T v + 3 * deg Q v) = ∑ _v ∈ H, 11 :=
        sum_congr rfl fun v hv => (hvBud v hv).2.2
      _ = 44 := by rw [sum_const, smul_eq_mul, hH]
  have ⟨hPairB, hI6⟩ := pair_sum_bound H hH he
  change (∑ v ∈ H, deg (E2 L) v) + P₀.card ≤ 24 + I.card at hPairB
  change I.card ≤ 6 at hI6
  have hnpos (b : Block) (hb : b ∈ N) : 1 ≤ (b ∩ H).card := by
    have hx := mem_sdiff.mp hb
    by_contra! hh
    exact hx.2 (mem_filter.mpr ⟨hx.1, by omega⟩)
  have hNJ := singleton_hits N (show N ⊆ Q from sdiff_subset) hnpos
  change N.card + (N \ J).card ≤ mQ at hNJ
  have hJdiff : (N \ J).card = 2 - J.card := by
    rw [card_sdiff_of_subset (filter_subset _ _), hNcard]
  have hJle : J.card ≤ 2 := (card_le_card (filter_subset _ _ : J ⊆ N)).trans_eq hNcard
  have hmQ2 : mQ = 2 := by omega
  have hP0_0 : P₀.card = 0 := by omega
  have hI_eq6 : I.card = 6 := by omega
  have hmT4 : mT = 4 := by omega
  have hJ2 : J.card = 2 := by omega
  have hNJeq : N = J := (eq_of_subset_of_card_le (show J ⊆ N from filter_subset _ _) (by omega)).symm
  have hI_all : I = H.powersetCard 2 := by
    apply eq_of_subset_of_card_le
    · intro b hb
      obtain ⟨hbE, hsub⟩ := mem_filter.mp hb
      exact mem_powersetCard.mpr ⟨hsub, (mem_filter.mp hbE).2⟩
    · rw [card_powersetCard, hH, hI_eq6]; decide
  have hL3_le1 (b : Block) (hb : b ∈ K) : (b ∩ H).card ≤ 1 := by
    by_contra! hge2
    obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.mp hge2
    have huv_I : ({u, v} : Block) ∈ I := by
      rw [hI_all, mem_powersetCard]
      exact ⟨insert_subset (mem_inter.mp hu).2 (singleton_subset_iff.mpr (mem_inter.mp hv).2), card_pair huv⟩
    have huv_L : ({u, v} : Block) ∈ L := (mem_filter.mp (mem_filter.mp huv_I).1).1
    have hne : ({u, v} : Block) ≠ b := by
      intro eq
      have := (mem_filter.mp hb).2
      rw [← eq, card_pair huv] at this
      omega
    have hsub : ({u, v} : Block) ⊆ ({u, v} : Block) ∩ b :=
      subset_inter Subset.rfl (insert_subset (mem_inter.mp hu).1 (singleton_subset_iff.mpr (mem_inter.mp hv).1))
    have hc' := card_le_card hsub
    rw [card_pair huv] at hc'
    have hl := Frame.linear h _ huv_L _ (mem_filter.mp hb).1 hne
    omega
  have hT1_hit1 (b : Block) (hb : b ∈ T₁) : (b ∩ H).card = 1 := by
    have hle := hL3_le1 b (sdiff_subset (sdiff_subset hb))
    have hge : 1 ≤ (b ∩ H).card := by
      by_contra! hh
      exact (mem_sdiff.mp hb).2 (mem_filter.mpr ⟨sdiff_subset hb, by omega⟩)
    omega
  have hT1_4 : T₁.card = 4 := by
    have hs : ∑ b ∈ T, (b ∩ H).card = ∑ b ∈ T₁, (b ∩ H).card := by
      have hu : T = T₁ ∪ T₀ := (sdiff_union_of_subset (filter_subset _ _)).symm
      conv_lhs => rw [hu]
      rw [sum_union disjoint_sdiff_self_left]
      have hz : ∑ b ∈ T₀, (b ∩ H).card = 0 := sum_eq_zero fun b hb => (mem_filter.mp hb).2
      omega
    have h1 : ∑ b ∈ T₁, (b ∩ H).card = T₁.card := by
      rw [sum_congr rfl hT1_hit1, sum_const, smul_eq_mul, mul_one]
    omega
  have hT0_4 : T₀.card = 4 := by
    have := card_sdiff_of_subset (filter_subset _ _ : T₀ ⊆ T)
    change T₁.card = T.card - T₀.card at this
    have hle := card_le_card (filter_subset _ _ : T₀ ⊆ T)
    omega
  have hvEq (v : P) (hv : v ∈ H) : deg T v + 2 * deg Q v = 2 := by
    by_contra hne
    have hlt : deg T v + 2 * deg Q v < 2 := by have := (hvBud v hv).1; omega
    have hs := sum_erase_add H (fun w => deg T w + 2 * deg Q w) hv
    have hr : ∑ w ∈ H.erase v, (deg T w + 2 * deg Q w) ≤ 6 := by
      calc
        _ ≤ ∑ _w ∈ H.erase v, 2 := sum_le_sum fun w hw => (hvBud w (mem_of_mem_erase hw)).1
        _ = 6 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hv, hH]
    conv_rhs at hs => rw [sum_add_distrib, ← mul_sum, hmT_eq, hmQ_eq]
    omega
  let HQ := H.filter fun v => deg Q v = 1
  let HT := H \ HQ
  have hHQ_card : HQ.card = 2 := by
    have hterm (v : P) (hv : v ∈ H) : deg Q v = if deg Q v = 1 then 1 else 0 := by
      have := (hvBud v hv).2.1
      split_ifs <;> omega
    have hs := sum_congr rfl hterm
    rw [hmQ_eq, sum_boole, Nat.cast_id] at hs
    change mQ = HQ.card at hs
    omega
  have hHT_card : HT.card = 2 := by
    rw [card_sdiff_of_subset (filter_subset _ _), hH, hHQ_card]
  obtain ⟨h₀, h₁, hh01, hHQ_eq⟩ := card_eq_two.mp hHQ_card
  obtain ⟨h₂, h₃, hh23, hHT_eq⟩ := card_eq_two.mp hHT_card
  have hh0_HQ : h₀ ∈ HQ := hHQ_eq.symm ▸ mem_insert_self h₀ {h₁}
  have hh1_HQ : h₁ ∈ HQ := hHQ_eq.symm ▸ mem_insert_of_mem (mem_singleton_self h₁)
  have hh0_H : h₀ ∈ H := (mem_filter.mp hh0_HQ).1
  have hh1_H : h₁ ∈ H := (mem_filter.mp hh1_HQ).1
  have hh0_Q1 : deg Q h₀ = 1 := (mem_filter.mp hh0_HQ).2
  have hh1_Q1 : deg Q h₁ = 1 := (mem_filter.mp hh1_HQ).2
  have hh2_HT : h₂ ∈ HT := hHT_eq.symm ▸ mem_insert_self h₂ {h₃}
  have hh3_HT : h₃ ∈ HT := hHT_eq.symm ▸ mem_insert_of_mem (mem_singleton_self h₃)
  have hh2_H : h₂ ∈ H := (mem_sdiff.mp hh2_HT).1
  have hh3_H : h₃ ∈ H := (mem_sdiff.mp hh3_HT).1
  have hh2_Q0 : deg Q h₂ = 0 := by
    have hne : deg Q h₂ ≠ 1 := fun h1 => (mem_sdiff.mp hh2_HT).2 (mem_filter.mpr ⟨hh2_H, h1⟩)
    have := (hvBud h₂ hh2_H).2.1
    omega
  have hh3_Q0 : deg Q h₃ = 0 := by
    have hne : deg Q h₃ ≠ 1 := fun h1 => (mem_sdiff.mp hh3_HT).2 (mem_filter.mpr ⟨hh3_H, h1⟩)
    have := (hvBud h₃ hh3_H).2.1
    omega
  have hh0_T0 : deg T h₀ = 0 := by have := hvEq h₀ hh0_H; omega
  have hh1_T0 : deg T h₁ = 0 := by have := hvEq h₁ hh1_H; omega
  have hh2_T2 : deg T h₂ = 2 := by have := hvEq h₂ hh2_H; omega
  have hh3_T2 : deg T h₃ = 2 := by have := hvEq h₃ hh3_H; omega
  have hHeq : H = {h₀, h₁, h₂, h₃} := by
    have hu : H = HQ ∪ HT := (union_sdiff_of_subset (filter_subset _ _)).symm
    rw [hu, hHQ_eq, hHT_eq]
    ext w; simp [or_comm, or_left_comm]
  change Z.card = 1 at hz1
  obtain ⟨A, hZeq⟩ := card_eq_one.mp hz1
  have hAZ : A ∈ Z := hZeq.symm ▸ mem_singleton_self A
  obtain ⟨hAQ, ha0⟩ := mem_filter.mp hAZ
  have hAW : A ⊆ W := in_low_part ha0
  let B : Block := W \ A
  have hB4 : B.card = 4 := by rw [card_sdiff_of_subset hAW, hW, hQ4 A hAQ]
  let M : Space := J ∪ T₀
  have hJT_disj : Disjoint J T₀ := by
    rw [Finset.disjoint_left]
    intro b hbJ hbT0
    have := hQ4 b (sdiff_subset (filter_subset _ _ hbJ))
    have := hT3 b (filter_subset _ _ hbT0)
    omega
  have hM6 : M.card = 6 := by rw [card_union_of_disjoint hJT_disj, hJ2, hT0_4]
  have hML : M ⊆ L := union_subset ((filter_subset _ _).trans (sdiff_subset.trans hQL))
    ((filter_subset _ _).trans hTL)
  have hM_lo3 (b : Block) (hb : b ∈ M) : (b \ H).card = 3 ∧ b ≠ A := by
    rcases mem_union.mp hb with hbJ | hbT0
    · have h4 := hQ4 b (sdiff_subset (filter_subset _ _ hbJ))
      have h1 := (mem_filter.mp hbJ).2
      have := pieces H b
      refine ⟨by omega, fun eq => by rw [eq, ha0] at h1; omega⟩
    · have h3 := hT3 b (filter_subset _ _ hbT0)
      have h0 := (mem_filter.mp hbT0).2
      have := pieces H b
      refine ⟨by omega, fun eq => by have := hQ4 A hAQ; rw [eq] at h3; omega⟩
  have hM_interA_le1 (b : Block) (hb : b ∈ M) : (b ∩ A).card ≤ 1 :=
    Frame.linear h b (hML hb) A (hQL hAQ) (hM_lo3 b hb).2
  have hM_split (b : Block) (hb : b ∈ M) : (b ∩ A).card + (b ∩ B).card = 3 := by
    have hdisj : Disjoint (b ∩ A) (b ∩ B) := by
      rw [Finset.disjoint_left]
      intro w hwa hwb
      exact (mem_sdiff.mp (mem_inter.mp hwb).2).2 (mem_inter.mp hwa).2
    have hun : (b ∩ A) ∪ (b ∩ B) = b \ H := by
      ext w
      simp only [mem_union, mem_inter, mem_sdiff, B, W, mem_univ, true_and]
      constructor
      · rintro (⟨hwb, hwA⟩ | ⟨hwb, hwH, _⟩)
        · exact ⟨hwb, (mem_sdiff.mp (hAW hwA)).2⟩
        · exact ⟨hwb, hwH⟩
      · rintro ⟨hwb, hwH⟩
        by_cases hwA : w ∈ A
        · exact Or.inl ⟨hwb, hwA⟩
        · exact Or.inr ⟨hwb, hwH, hwA⟩
    rw [← card_union_of_disjoint hdisj, hun, (hM_lo3 b hb).1]
  have hM_interB_ge2 (b : Block) (hb : b ∈ M) : 2 ≤ (b ∩ B).card := by
    have := hM_split b hb; have := hM_interA_le1 b hb; omega
  have hP2_disj : (M : Set Block).PairwiseDisjoint (fun b => (b ∩ B).powersetCard 2) := by
    intro a ha b hb hab
    change Disjoint ((a ∩ B).powersetCard 2) ((b ∩ B).powersetCard 2)
    rw [Finset.disjoint_left]
    intro p hpa hpb
    obtain ⟨hpa_sub, hp2⟩ := mem_powersetCard.mp hpa
    obtain ⟨hpb_sub, _⟩ := mem_powersetCard.mp hpb
    have hsub : p ⊆ a ∩ b :=
      subset_inter (hpa_sub.trans inter_subset_left) (hpb_sub.trans inter_subset_left)
    have hc' := card_le_card hsub
    have hl := Frame.linear h a (hML (mem_coe.mp ha)) b (hML (mem_coe.mp hb)) hab
    omega
  have hP2_sub : M.biUnion (fun b => (b ∩ B).powersetCard 2) ⊆ B.powersetCard 2 := by
    intro p hp
    obtain ⟨b, _, hpb⟩ := mem_biUnion.mp hp
    obtain ⟨hsub, hp2⟩ := mem_powersetCard.mp hpb
    exact mem_powersetCard.mpr ⟨hsub.trans inter_subset_right, hp2⟩
  have hP2_sum_le : ∑ b ∈ M, ((b ∩ B).powersetCard 2).card ≤ 6 := by
    rw [← card_biUnion hP2_disj]
    calc _ ≤ (B.powersetCard 2).card := card_le_card hP2_sub
      _ = 6 := by rw [card_powersetCard, hB4]; decide
  have hP2_each_ge1 (b : Block) (hb : b ∈ M) : 1 ≤ ((b ∩ B).powersetCard 2).card := by
    rw [card_powersetCard]
    have h2 := hM_interB_ge2 b hb
    have hle : (b ∩ B).card ≤ 3 := by have := hM_split b hb; omega
    interval_cases (b ∩ B).card <;> decide
  have hM_exact (b : Block) (hb : b ∈ M) : (b ∩ B).card = 2 ∧ (b ∩ A).card = 1 := by
    have h1 : ((b ∩ B).powersetCard 2).card = 1 := by
      by_contra hne
      have hgt : 2 ≤ ((b ∩ B).powersetCard 2).card := by have := hP2_each_ge1 b hb; omega
      have hs := sum_erase_add M (fun x => ((x ∩ B).powersetCard 2).card) hb
      have hr : 5 ≤ ∑ x ∈ M.erase b, ((x ∩ B).powersetCard 2).card := by
        calc
          5 = ∑ _x ∈ M.erase b, 1 := by rw [sum_const, smul_eq_mul, mul_one, card_erase_of_mem hb, hM6]
          _ ≤ _ := sum_le_sum fun x hx => hP2_each_ge1 x (mem_of_mem_erase hx)
      omega
    rw [card_powersetCard] at h1
    have h2 := hM_interB_ge2 b hb
    have hsp := hM_split b hb
    have hb2 : (b ∩ B).card = 2 := by
      have : (b ∩ B).card ≤ 3 := by omega
      interval_cases hcb : (b ∩ B).card
      · rfl
      · norm_num at h1
    omega
  have hP2_eq : M.biUnion (fun b => (b ∩ B).powersetCard 2) = B.powersetCard 2 := by
    apply eq_of_subset_of_card_le hP2_sub
    rw [card_biUnion hP2_disj, card_powersetCard, hB4]
    have ht' (b : Block) (hb : b ∈ M) : ((b ∩ B).powersetCard 2).card = 1 := by
      rw [card_powersetCard, (hM_exact b hb).1]; decide
    rw [sum_congr rfl ht', sum_const, smul_eq_mul, mul_one, hM6]
    decide
  have hM_cover_B (u v : P) (hu : u ∈ B) (hv : v ∈ B) (huv : u ≠ v) :
      ∃ b ∈ M, ∃ a ∈ A, b \ H = {a, u, v} := by
    have hp : ({u, v} : Block) ∈ B.powersetCard 2 :=
      mem_powersetCard.mpr ⟨insert_subset hu (singleton_subset_iff.mpr hv), card_pair huv⟩
    rw [← hP2_eq, mem_biUnion] at hp
    obtain ⟨b, hbM, hpb⟩ := hp
    have hsubB : ({u, v} : Block) ⊆ b ∩ B := (mem_powersetCard.mp hpb).1
    have hbB_eq : b ∩ B = {u, v} :=
      (eq_of_subset_of_card_le hsubB (by rw [card_pair huv, (hM_exact b hbM).1])).symm
    obtain ⟨a, ha_eq⟩ := card_eq_one.mp (hM_exact b hbM).2
    have haA : a ∈ A := (mem_inter.mp (ha_eq.symm ▸ mem_singleton_self a)).2
    refine ⟨b, hbM, a, haA, ?_⟩
    have hun : (b ∩ A) ∪ (b ∩ B) = b \ H := by
      ext w
      simp only [mem_union, mem_inter, mem_sdiff, B, W, mem_univ, true_and]
      constructor
      · rintro (⟨hwb, hwA⟩ | ⟨hwb, hwH, _⟩)
        · exact ⟨hwb, (mem_sdiff.mp (hAW hwA)).2⟩
        · exact ⟨hwb, hwH⟩
      · rintro ⟨hwb, hwH⟩
        by_cases hwA : w ∈ A
        · exact Or.inl ⟨hwb, hwA⟩
        · exact Or.inr ⟨hwb, hwH, hwA⟩
    rw [← hun, ha_eq, hbB_eq]
    ext w; simp [or_comm, or_left_comm]
  obtain ⟨w₀, w₁, w₂, w₃, hw01, hw02, hw03, hw12, hw13, hw23, hBeq⟩ := card_eq_four_ex hB4
  have hwB (w : P) (hw : w ∈ ({w₀, w₁, w₂, w₃} : Block)) : w ∈ B := hBeq.symm ▸ hw
  obtain ⟨b01, hb01M, c01, hc01A, hb01_lo⟩ := hM_cover_B w₀ w₁ (hwB w₀ (by simp)) (hwB w₁ (by simp)) hw01
  obtain ⟨b02, hb02M, c02, hc02A, hb02_lo⟩ := hM_cover_B w₀ w₂ (hwB w₀ (by simp)) (hwB w₂ (by simp)) hw02
  obtain ⟨b03, hb03M, c03, hc03A, hb03_lo⟩ := hM_cover_B w₀ w₃ (hwB w₀ (by simp)) (hwB w₃ (by simp)) hw03
  obtain ⟨b23, hb23M, c23, hc23A, hb23_lo⟩ := hM_cover_B w₂ w₃ (hwB w₂ (by simp)) (hwB w₃ (by simp)) hw23
  obtain ⟨b13, hb13M, c13, hc13A, hb13_lo⟩ := hM_cover_B w₁ w₃ (hwB w₁ (by simp)) (hwB w₃ (by simp)) hw13
  obtain ⟨b12, hb12M, c12, hc12A, hb12_lo⟩ := hM_cover_B w₁ w₂ (hwB w₁ (by simp)) (hwB w₂ (by simp)) hw12
  have hcol_ne {ba bb : Block} {ca cb x y z : P}
      (hba : ba ∈ M) (hbb : bb ∈ M) (hca : ca ∈ A) (hcb : cb ∈ A)
      (hx : x ∈ B) (hy : y ∈ B) (hz : z ∈ B) (hyz : y ≠ z) (hxy : x ≠ y) (hxz : x ≠ z)
      (hla : ba \ H = {ca, x, y}) (hlb : bb \ H = {cb, x, z}) : ca ≠ cb := by
    intro eq; subst eq
    have hca_nB : ca ∉ B := fun hm => (mem_sdiff.mp hm).2 hca
    have hcx : ca ≠ x := fun eq => hca_nB (eq ▸ hx)
    have hne_blk : ba ≠ bb := by
      intro heq
      have hy_in : y ∈ bb \ H := heq ▸ hla.symm ▸ by simp
      rw [hlb, mem_insert, mem_insert, mem_singleton] at hy_in
      rcases hy_in with rfl | rfl | rfl
      · exact hca_nB hy
      · exact hxy.symm rfl
      · exact hyz rfl
    have hsub : ({ca, x} : Block) ⊆ ba ∩ bb :=
      insert_subset
        (mem_inter.mpr ⟨(mem_sdiff.mp (show ca ∈ ba \ H by rw [hla]; simp)).1,
          (mem_sdiff.mp (show ca ∈ bb \ H by rw [hlb]; simp)).1⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_sdiff.mp (show x ∈ ba \ H by rw [hla]; simp)).1,
          (mem_sdiff.mp (show x ∈ bb \ H by rw [hlb]; simp)).1⟩))
    have hc' := card_le_card hsub
    rw [card_pair hcx] at hc'
    have hl := Frame.linear h ba (hML hba) bb (hML hbb) hne_blk
    omega
  have hc01_02 : c01 ≠ c02 := hcol_ne hb01M hb02M hc01A hc02A (hwB w₀ (by simp)) (hwB w₁ (by simp))
    (hwB w₂ (by simp)) hw12 hw01 hw02 hb01_lo hb02_lo
  have hc01_03 : c01 ≠ c03 := hcol_ne hb01M hb03M hc01A hc03A (hwB w₀ (by simp)) (hwB w₁ (by simp))
    (hwB w₃ (by simp)) hw13 hw01 hw03 hb01_lo hb03_lo
  have hc02_03 : c02 ≠ c03 := hcol_ne hb02M hb03M hc02A hc03A (hwB w₀ (by simp)) (hwB w₂ (by simp))
    (hwB w₃ (by simp)) hw23 hw02 hw03 hb02_lo hb03_lo
  have hA3_sub : ({c01, c02, c03} : Block) ⊆ A :=
    insert_subset hc01A (insert_subset hc02A (singleton_subset_iff.mpr hc03A))
  have hA3_card : ({c01, c02, c03} : Block).card = 3 := by
    rw [card_insert_of_notMem (by simp [hc01_02, hc01_03]), card_pair hc02_03]
  have hArem : (A \ {c01, c02, c03}).card = 1 := by
    rw [card_sdiff_of_subset hA3_sub, hQ4 A hAQ, hA3_card]
  obtain ⟨c4, hc4_eq⟩ := card_eq_one.mp hArem
  have hc4_in : c4 ∈ A \ {c01, c02, c03} := hc4_eq.symm ▸ mem_singleton_self c4
  have hc4A : c4 ∈ A := (mem_sdiff.mp hc4_in).1
  have hc4_ne : c4 ≠ c01 ∧ c4 ≠ c02 ∧ c4 ≠ c03 := by
    have hnot := (mem_sdiff.mp hc4_in).2
    simp only [mem_insert, mem_singleton, not_or] at hnot
    exact hnot
  have hAeq_c : A = {c01, c02, c03, c4} := by
    have := sdiff_union_of_subset hA3_sub
    rw [hc4_eq] at this
    rw [← this]
    ext w; simp [or_comm, or_left_comm]
  have hswap3 (a b c : P) : ({a, b, c} : Block) = {a, c, b} := by ext w; simp [or_comm, or_left_comm]
  have hc23_02 : c23 ≠ c02 := hcol_ne hb23M hb02M hc23A hc02A (hwB w₂ (by simp)) (hwB w₃ (by simp))
    (hwB w₀ (by simp)) hw03.symm hw23 hw02.symm hb23_lo (hb02_lo.trans (hswap3 c02 w₀ w₂))
  have hc23_03 : c23 ≠ c03 := hcol_ne hb23M hb03M hc23A hc03A (hwB w₃ (by simp)) (hwB w₂ (by simp))
    (hwB w₀ (by simp)) hw02.symm hw23.symm hw03.symm (hb23_lo.trans (hswap3 c23 w₂ w₃))
    (hb03_lo.trans (hswap3 c03 w₀ w₃))
  have hc13_01 : c13 ≠ c01 := hcol_ne hb13M hb01M hc13A hc01A (hwB w₁ (by simp)) (hwB w₃ (by simp))
    (hwB w₀ (by simp)) hw03.symm hw13 hw01.symm hb13_lo (hb01_lo.trans (hswap3 c01 w₀ w₁))
  have hc13_03 : c13 ≠ c03 := hcol_ne hb13M hb03M hc13A hc03A (hwB w₃ (by simp)) (hwB w₁ (by simp))
    (hwB w₀ (by simp)) hw01.symm hw13.symm hw03.symm (hb13_lo.trans (hswap3 c13 w₁ w₃))
    (hb03_lo.trans (hswap3 c03 w₀ w₃))
  have hc12_01 : c12 ≠ c01 := hcol_ne hb12M hb01M hc12A hc01A (hwB w₁ (by simp)) (hwB w₂ (by simp))
    (hwB w₀ (by simp)) hw02.symm hw12 hw01.symm hb12_lo (hb01_lo.trans (hswap3 c01 w₀ w₁))
  have hc12_02 : c12 ≠ c02 := hcol_ne hb12M hb02M hc12A hc02A (hwB w₂ (by simp)) (hwB w₁ (by simp))
    (hwB w₀ (by simp)) hw01.symm hw12.symm hw02.symm (hb12_lo.trans (hswap3 c12 w₁ w₂))
    (hb02_lo.trans (hswap3 c02 w₀ w₂))
  have hc23_13 : c23 ≠ c13 := hcol_ne hb23M hb13M hc23A hc13A (hwB w₃ (by simp)) (hwB w₂ (by simp))
    (hwB w₁ (by simp)) hw12.symm hw23.symm hw13.symm (hb23_lo.trans (hswap3 c23 w₂ w₃))
    (hb13_lo.trans (hswap3 c13 w₁ w₃))
  have hc23_12 : c23 ≠ c12 := hcol_ne hb23M hb12M hc23A hc12A (hwB w₂ (by simp)) (hwB w₃ (by simp))
    (hwB w₁ (by simp)) hw13.symm hw23 hw12.symm hb23_lo (hb12_lo.trans (hswap3 c12 w₁ w₂))
  have hc13_12 : c13 ≠ c12 := hcol_ne hb13M hb12M hc13A hc12A (hwB w₁ (by simp)) (hwB w₃ (by simp))
    (hwB w₂ (by simp)) hw23.symm hw13 hw12 hb13_lo hb12_lo
  have hc23_or : c23 = c01 ∨ c23 = c4 := by
    have : c23 ∈ ({c01, c02, c03, c4} : Block) := hAeq_c ▸ hc23A
    simp only [mem_insert, mem_singleton] at this
    tauto
  have hc13_or : c13 = c02 ∨ c13 = c4 := by
    have : c13 ∈ ({c01, c02, c03, c4} : Block) := hAeq_c ▸ hc13A
    simp only [mem_insert, mem_singleton] at this
    tauto
  have hc12_or : c12 = c03 ∨ c12 = c4 := by
    have : c12 ∈ ({c01, c02, c03, c4} : Block) := hAeq_c ▸ hc12A
    simp only [mem_insert, mem_singleton] at this
    tauto
  have hnot_all_eq : ¬ (c23 = c01 ∧ c13 = c02 ∧ c12 = c03) := by
    rintro ⟨he23, he13, he12⟩
    have hM_eq6 : M = {b01, b02, b03, b23, b13, b12} := by
      have hne_pair {ba bb : Block} {ca cb u1 v1 u2 v2 : P}
          (hba : ba \ H = {ca, u1, v1}) (hbb : bb \ H = {cb, u2, v2})
          (hca : ca ∈ A) (hu1 : u1 ∈ B) (hv1 : v1 ∈ B)
          (hcb : cb ∈ A) (hu2 : u2 ∈ B) (hv2 : v2 ∈ B)
          (hne : ({u1, v1} : Block) ≠ {u2, v2}) : ba ≠ bb := by
        intro eq
        have hbaB : ba ∩ B = {u1, v1} := by
          ext w
          have hwH (hw : w ∈ B) : w ∉ H := (mem_sdiff.mp (mem_sdiff.mp hw).1).2
          have hcaB : ca ∉ B := fun hm => (mem_sdiff.mp hm).2 hca
          constructor
          · intro hw
            have : w ∈ ba \ H := mem_sdiff.mpr ⟨(mem_inter.mp hw).1, hwH (mem_inter.mp hw).2⟩
            rw [hba, mem_insert, mem_insert, mem_singleton] at this
            rcases this with rfl | rfl | rfl
            · exact (hcaB (mem_inter.mp hw).2).elim
            · simp
            · simp
          · intro hw
            simp only [mem_insert, mem_singleton] at hw
            rcases hw with hw' | hw'
            · rw [hw']; exact mem_inter.mpr ⟨(mem_sdiff.mp (show u1 ∈ ba \ H by rw [hba]; simp)).1, hu1⟩
            · rw [hw']; exact mem_inter.mpr ⟨(mem_sdiff.mp (show v1 ∈ ba \ H by rw [hba]; simp)).1, hv1⟩
        have hbbB : bb ∩ B = {u2, v2} := by
          ext w
          have hwH (hw : w ∈ B) : w ∉ H := (mem_sdiff.mp (mem_sdiff.mp hw).1).2
          have hcbB : cb ∉ B := fun hm => (mem_sdiff.mp hm).2 hcb
          constructor
          · intro hw
            have : w ∈ bb \ H := mem_sdiff.mpr ⟨(mem_inter.mp hw).1, hwH (mem_inter.mp hw).2⟩
            rw [hbb, mem_insert, mem_insert, mem_singleton] at this
            rcases this with rfl | rfl | rfl
            · exact (hcbB (mem_inter.mp hw).2).elim
            · simp
            · simp
          · intro hw
            simp only [mem_insert, mem_singleton] at hw
            rcases hw with hw' | hw'
            · rw [hw']; exact mem_inter.mpr ⟨(mem_sdiff.mp (show u2 ∈ bb \ H by rw [hbb]; simp)).1, hu2⟩
            · rw [hw']; exact mem_inter.mpr ⟨(mem_sdiff.mp (show v2 ∈ bb \ H by rw [hbb]; simp)).1, hv2⟩
        rw [eq] at hbaB
        exact hne (hbaB.symm.trans hbbB)
      have hsub : ({b01, b02, b03, b23, b13, b12} : Space) ⊆ M := by
        intro b hb
        simp only [mem_insert, mem_singleton] at hb
        rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
      have hcard6 : ({b01, b02, b03, b23, b13, b12} : Space).card = 6 := by
        have hpne {a b c d : P} (h : a ≠ c ∧ a ≠ d ∨ b ≠ c ∧ b ≠ d) : ({a, b} : Block) ≠ {c, d} := by
          intro eq
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have : a ∈ ({c, d} : Block) := eq ▸ by simp
            simp [h1, h2] at this
          · have : b ∈ ({c, d} : Block) := eq ▸ by simp
            simp [h1, h2] at this
        have d01_02 : b01 ≠ b02 := hne_pair hb01_lo hb02_lo hc01A (hwB w₀ (by simp)) (hwB w₁ (by simp)) hc02A (hwB w₀ (by simp)) (hwB w₂ (by simp)) (hpne (Or.inr ⟨hw01.symm, hw12⟩))
        have d01_03 : b01 ≠ b03 := hne_pair hb01_lo hb03_lo hc01A (hwB w₀ (by simp)) (hwB w₁ (by simp)) hc03A (hwB w₀ (by simp)) (hwB w₃ (by simp)) (hpne (Or.inr ⟨hw01.symm, hw13⟩))
        have d01_23 : b01 ≠ b23 := hne_pair hb01_lo hb23_lo hc01A (hwB w₀ (by simp)) (hwB w₁ (by simp)) hc23A (hwB w₂ (by simp)) (hwB w₃ (by simp)) (hpne (Or.inl ⟨hw02, hw03⟩))
        have d01_13 : b01 ≠ b13 := hne_pair hb01_lo hb13_lo hc01A (hwB w₀ (by simp)) (hwB w₁ (by simp)) hc13A (hwB w₁ (by simp)) (hwB w₃ (by simp)) (hpne (Or.inl ⟨hw01, hw03⟩))
        have d01_12 : b01 ≠ b12 := hne_pair hb01_lo hb12_lo hc01A (hwB w₀ (by simp)) (hwB w₁ (by simp)) hc12A (hwB w₁ (by simp)) (hwB w₂ (by simp)) (hpne (Or.inl ⟨hw01, hw02⟩))
        have d02_03 : b02 ≠ b03 := hne_pair hb02_lo hb03_lo hc02A (hwB w₀ (by simp)) (hwB w₂ (by simp)) hc03A (hwB w₀ (by simp)) (hwB w₃ (by simp)) (hpne (Or.inr ⟨hw02.symm, hw23⟩))
        have d02_23 : b02 ≠ b23 := hne_pair hb02_lo hb23_lo hc02A (hwB w₀ (by simp)) (hwB w₂ (by simp)) hc23A (hwB w₂ (by simp)) (hwB w₃ (by simp)) (hpne (Or.inl ⟨hw02, hw03⟩))
        have d02_13 : b02 ≠ b13 := hne_pair hb02_lo hb13_lo hc02A (hwB w₀ (by simp)) (hwB w₂ (by simp)) hc13A (hwB w₁ (by simp)) (hwB w₃ (by simp)) (hpne (Or.inl ⟨hw01, hw03⟩))
        have d02_12 : b02 ≠ b12 := hne_pair hb02_lo hb12_lo hc02A (hwB w₀ (by simp)) (hwB w₂ (by simp)) hc12A (hwB w₁ (by simp)) (hwB w₂ (by simp)) (hpne (Or.inl ⟨hw01, hw02⟩))
        have d03_23 : b03 ≠ b23 := hne_pair hb03_lo hb23_lo hc03A (hwB w₀ (by simp)) (hwB w₃ (by simp)) hc23A (hwB w₂ (by simp)) (hwB w₃ (by simp)) (hpne (Or.inl ⟨hw02, hw03⟩))
        have d03_13 : b03 ≠ b13 := hne_pair hb03_lo hb13_lo hc03A (hwB w₀ (by simp)) (hwB w₃ (by simp)) hc13A (hwB w₁ (by simp)) (hwB w₃ (by simp)) (hpne (Or.inl ⟨hw01, hw03⟩))
        have d03_12 : b03 ≠ b12 := hne_pair hb03_lo hb12_lo hc03A (hwB w₀ (by simp)) (hwB w₃ (by simp)) hc12A (hwB w₁ (by simp)) (hwB w₂ (by simp)) (hpne (Or.inl ⟨hw01, hw02⟩))
        have d23_13 : b23 ≠ b13 := hne_pair hb23_lo hb13_lo hc23A (hwB w₂ (by simp)) (hwB w₃ (by simp)) hc13A (hwB w₁ (by simp)) (hwB w₃ (by simp)) (hpne (Or.inl ⟨hw12.symm, hw23⟩))
        have d23_12 : b23 ≠ b12 := hne_pair hb23_lo hb12_lo hc23A (hwB w₂ (by simp)) (hwB w₃ (by simp)) hc12A (hwB w₁ (by simp)) (hwB w₂ (by simp)) (hpne (Or.inr ⟨hw13.symm, hw23.symm⟩))
        have d13_12 : b13 ≠ b12 := hne_pair hb13_lo hb12_lo hc13A (hwB w₁ (by simp)) (hwB w₃ (by simp)) hc12A (hwB w₁ (by simp)) (hwB w₂ (by simp)) (hpne (Or.inr ⟨hw13.symm, hw23.symm⟩))
        rw [card_insert_of_notMem (by simp [d01_02, d01_03, d01_23, d01_13, d01_12]),
            card_insert_of_notMem (by simp [d02_03, d02_23, d02_13, d02_12]),
            card_insert_of_notMem (by simp [d03_23, d03_13, d03_12]),
            card_insert_of_notMem (by simp [d23_13, d23_12]),
            card_pair d13_12]
      exact (eq_of_subset_of_card_le hsub (by rw [hcard6, hM6])).symm
    have hc4_T1 (u : P) (hu : u ∈ B) : ∃ b ∈ T₁, c4 ∈ b ∧ u ∈ b := by
      have hne : c4 ≠ u := fun eq => (mem_sdiff.mp hu).2 (eq ▸ hc4A)
      obtain ⟨b, hbL, hc4b, hub⟩ := Frame.cover h c4 u hne
      have hb_not_E2 : b ∉ E2 L := by
        intro hbE
        have h2 : b.card = 2 := (mem_filter.mp hbE).2
        have hbeq : b = {c4, u} :=
          (eq_of_subset_of_card_le (insert_subset hc4b (singleton_subset_iff.mpr hub)) (by rw [card_pair hne, h2])).symm
        have hb0 : (b ∩ H).card = 0 := by
          rw [hbeq, card_eq_zero]
          ext w
          simp only [mem_inter, mem_insert, mem_singleton, notMem_empty, iff_false, not_and]
          rintro (rfl | rfl) hwH
          · exact (mem_sdiff.mp (hAW hc4A)).2 hwH
          · exact (mem_sdiff.mp (mem_sdiff.mp hu).1).2 hwH
        have : 0 < P₀.card := card_pos.mpr ⟨b, mem_filter.mpr ⟨hbE, hb0⟩⟩
        omega
      have hbK : b ∈ K := mem_filter.mpr ⟨hbL, by
        have h2 := Frame.size h b hbL
        by_contra hlt
        exact hb_not_E2 (mem_filter.mpr ⟨hbL, by omega⟩)⟩
      have hb_not_A : b ≠ A := fun eq => (mem_sdiff.mp hu).2 (eq ▸ hub)
      have hb_not_M : b ∉ M := by
        intro hbM
        have hc4_lo : c4 ∈ b \ H := mem_sdiff.mpr ⟨hc4b, (mem_sdiff.mp (hAW hc4A)).2⟩
        have hc4_nB : c4 ∉ B := fun hm => (mem_sdiff.mp hm).2 hc4A
        rw [hM_eq6, mem_insert, mem_insert, mem_insert, mem_insert, mem_insert, mem_singleton] at hbM
        rcases hbM with rfl | rfl | rfl | rfl | rfl | rfl
        · rw [hb01_lo] at hc4_lo; simp only [mem_insert, mem_singleton] at hc4_lo
          rcases hc4_lo with h' | h' | h'
          · exact hc4_ne.1 h'
          · exact hc4_nB (h' ▸ hwB w₀ (by simp))
          · exact hc4_nB (h' ▸ hwB w₁ (by simp))
        · rw [hb02_lo] at hc4_lo; simp only [mem_insert, mem_singleton] at hc4_lo
          rcases hc4_lo with h' | h' | h'
          · exact hc4_ne.2.1 h'
          · exact hc4_nB (h' ▸ hwB w₀ (by simp))
          · exact hc4_nB (h' ▸ hwB w₂ (by simp))
        · rw [hb03_lo] at hc4_lo; simp only [mem_insert, mem_singleton] at hc4_lo
          rcases hc4_lo with h' | h' | h'
          · exact hc4_ne.2.2 h'
          · exact hc4_nB (h' ▸ hwB w₀ (by simp))
          · exact hc4_nB (h' ▸ hwB w₃ (by simp))
        · rw [hb23_lo, he23] at hc4_lo; simp only [mem_insert, mem_singleton] at hc4_lo
          rcases hc4_lo with h' | h' | h'
          · exact hc4_ne.1 h'
          · exact hc4_nB (h' ▸ hwB w₂ (by simp))
          · exact hc4_nB (h' ▸ hwB w₃ (by simp))
        · rw [hb13_lo, he13] at hc4_lo; simp only [mem_insert, mem_singleton] at hc4_lo
          rcases hc4_lo with h' | h' | h'
          · exact hc4_ne.2.1 h'
          · exact hc4_nB (h' ▸ hwB w₁ (by simp))
          · exact hc4_nB (h' ▸ hwB w₃ (by simp))
        · rw [hb12_lo, he12] at hc4_lo; simp only [mem_insert, mem_singleton] at hc4_lo
          rcases hc4_lo with h' | h' | h'
          · exact hc4_ne.2.2 h'
          · exact hc4_nB (h' ▸ hwB w₁ (by simp))
          · exact hc4_nB (h' ▸ hwB w₂ (by simp))
      have hbT1 : b ∈ T₁ := by
        have hb_not_Q : b ∉ Q := by
          intro hbQ
          by_cases hbZ : b ∈ Z
          · rw [hZeq, mem_singleton] at hbZ; exact hb_not_A hbZ
          · exact hb_not_M (mem_union_left _ (hNJeq ▸ mem_sdiff.mpr ⟨hbQ, hbZ⟩))
        have hbT : b ∈ T := mem_sdiff.mpr ⟨hbK, hb_not_Q⟩
        exact mem_sdiff.mpr ⟨hbT, fun hbT0 => hb_not_M (mem_union_right _ hbT0)⟩
      exact ⟨b, hbT1, hc4b, hub⟩
    have hT1_sub : (T₁.filter fun b => c4 ∈ b).card = 4 := by
      have hle := card_le_card (filter_subset (fun b => c4 ∈ b) T₁)
      have hge : 4 ≤ (T₁.filter fun b => c4 ∈ b).card := by
        have hmap : B.card ≤ (T₁.filter fun b => c4 ∈ b).card := by
          apply card_le_card_of_injOn (fun u => if hu : u ∈ B then (hc4_T1 u hu).choose else ∅)
          · intro u hu
            have hu' : u ∈ B := mem_coe.mp hu
            simp only [dif_pos hu']
            exact mem_coe.mpr (mem_filter.mpr ⟨(hc4_T1 u hu').choose_spec.1, (hc4_T1 u hu').choose_spec.2.1⟩)
          · intro u hu v hv heq
            have hu' : u ∈ B := mem_coe.mp hu
            have hv' : v ∈ B := mem_coe.mp hv
            simp only [dif_pos hu', dif_pos hv'] at heq
            by_contra huv
            let b := (hc4_T1 u hu').choose
            have hbT1 : b ∈ T₁ := (hc4_T1 u hu').choose_spec.1
            have hc4b : c4 ∈ b := (hc4_T1 u hu').choose_spec.2.1
            have hub : u ∈ b := (hc4_T1 u hu').choose_spec.2.2
            have hvb : v ∈ b := by dsimp only [b]; rw [heq]; exact (hc4_T1 v hv').choose_spec.2.2
            have hne1 : c4 ≠ u := fun e => (mem_sdiff.mp hu').2 (e ▸ hc4A)
            have hne2 : c4 ≠ v := fun e => (mem_sdiff.mp hv').2 (e ▸ hc4A)
            have hsub3 : ({c4, u, v} : Block) ⊆ b \ H :=
              insert_subset (mem_sdiff.mpr ⟨hc4b, (mem_sdiff.mp (hAW hc4A)).2⟩)
                (insert_subset (mem_sdiff.mpr ⟨hub, (mem_sdiff.mp (mem_sdiff.mp hu').1).2⟩)
                  (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hvb, (mem_sdiff.mp (mem_sdiff.mp hv').1).2⟩)))
            have hcard3 := card_le_card hsub3
            rw [card_insert_of_notMem (by simp [hne1, hne2]), card_pair huv] at hcard3
            have hp := pieces H b
            have hb3 := hT3 b (sdiff_subset hbT1)
            have hbH1 := hT1_hit1 b hbT1
            omega
        omega
      omega
    have hT1_all_c4 : ∀ b ∈ T₁, c4 ∈ b := by
      have heq := eq_of_subset_of_card_le (filter_subset (fun b => c4 ∈ b) T₁) (by omega)
      intro b hb
      have hb' : b ∈ T₁.filter (fun x => c4 ∈ x) := heq.symm ▸ hb
      exact (mem_filter.mp hb').2
    have hinc_h2 : (inc T₁ h₂).card = 2 := by
      have heq : inc T h₂ = inc T₁ h₂ := by
        ext b
        simp only [inc, mem_filter, T₁, mem_sdiff]
        refine ⟨fun ⟨hbT, hb2⟩ => ⟨⟨hbT, fun hb0 => ?_⟩, hb2⟩, fun ⟨⟨hbT, _⟩, hb2⟩ => ⟨hbT, hb2⟩⟩
        have := (mem_filter.mp hb0).2
        have := card_pos.mpr (show (b ∩ H).Nonempty from ⟨h₂, mem_inter.mpr ⟨hb2, hh2_H⟩⟩)
        omega
      rw [← heq]; exact hh2_T2
    obtain ⟨d₁, d₂, hd12, hpair_d⟩ := card_eq_two.mp hinc_h2
    have hd1 : d₁ ∈ inc T₁ h₂ := hpair_d.symm ▸ mem_insert_self d₁ {d₂}
    have hd2 : d₂ ∈ inc T₁ h₂ := hpair_d.symm ▸ mem_insert_of_mem (mem_singleton_self d₂)
    have hh2_nc4 : h₂ ≠ c4 := fun eq => (mem_sdiff.mp (hAW hc4A)).2 (eq ▸ hh2_H)
    have hsub : ({h₂, c4} : Block) ⊆ d₁ ∩ d₂ :=
      insert_subset (mem_inter.mpr ⟨(mem_filter.mp hd1).2, (mem_filter.mp hd2).2⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨hT1_all_c4 d₁ (mem_filter.mp hd1).1,
          hT1_all_c4 d₂ (mem_filter.mp hd2).1⟩))
    have hc' := card_le_card hsub
    rw [card_pair hh2_nc4] at hc'
    have hl := Frame.linear h d₁ (hTL (sdiff_subset (mem_filter.mp hd1).1))
      d₂ (hTL (sdiff_subset (mem_filter.mp hd2).1)) hd12
    omega
  have hcanon : ∃ (a₀ a₁ a₂ a₃ p₀ p₁ p₂ p₃ : P),
      A = {a₀, a₁, a₂, a₃} ∧ B = {p₀, p₁, p₂, p₃} ∧
      [a₀, a₁, a₂, a₃].Nodup ∧ [p₀, p₁, p₂, p₃].Nodup ∧
      (∃ b ∈ M, b \ H = {a₀, p₀, p₁}) ∧ (∃ b ∈ M, b \ H = {a₀, p₂, p₃}) ∧
      (∃ b ∈ M, b \ H = {a₁, p₀, p₂}) ∧ (∃ b ∈ M, b \ H = {a₁, p₁, p₃}) ∧
      (∃ b ∈ M, b \ H = {a₂, p₀, p₃}) ∧ (∃ b ∈ M, b \ H = {a₃, p₁, p₂}) := by
    rcases hc12_or with he12 | he12
    · rcases hc13_or with he13 | he13
      · rcases hc23_or with he23 | he23
        · exact (hnot_all_eq ⟨he23, he13, he12⟩).elim
        · refine ⟨c03, c02, c01, c4, w₀, w₃, w₂, w₁,
            by rw [hAeq_c]; ext w; simp [or_comm, or_left_comm],
            by rw [hBeq]; ext w; simp [or_comm, or_left_comm],
            by simp [hc01_02, hc01_03, hc02_03, hc4_ne.1.symm, hc4_ne.2.1.symm, hc4_ne.2.2.symm,
              hc01_02.symm, hc01_03.symm, hc02_03.symm],
            by simp [hw01, hw02, hw03, hw12, hw13, hw23, hw12.symm, hw13.symm, hw23.symm],
            ⟨b03, hb03M, hb03_lo⟩,
            ⟨b12, hb12M, by rw [hb12_lo, he12, hswap3]⟩,
            ⟨b02, hb02M, hb02_lo⟩,
            ⟨b13, hb13M, by rw [hb13_lo, he13, hswap3]⟩,
            ⟨b01, hb01M, hb01_lo⟩,
            ⟨b23, hb23M, by rw [hb23_lo, he23, hswap3]⟩⟩
      · have he23 : c23 = c01 := hc23_or.resolve_right (fun h4 => hc23_13 (h4.trans he13.symm))
        refine ⟨c01, c03, c02, c4, w₀, w₁, w₃, w₂,
          by rw [hAeq_c]; ext w; simp [or_comm, or_left_comm],
          by rw [hBeq]; ext w; simp [or_comm, or_left_comm],
          by simp [hc01_02, hc01_03, hc02_03, hc4_ne.1.symm, hc4_ne.2.1.symm, hc4_ne.2.2.symm, hc02_03.symm],
          by simp [hw01, hw02, hw03, hw12, hw13, hw23, hw23.symm],
          ⟨b01, hb01M, hb01_lo⟩,
          ⟨b23, hb23M, by rw [hb23_lo, he23, hswap3]⟩,
          ⟨b03, hb03M, hb03_lo⟩,
          ⟨b12, hb12M, by rw [hb12_lo, he12]⟩,
          ⟨b02, hb02M, hb02_lo⟩,
          ⟨b13, hb13M, by rw [hb13_lo, he13]⟩⟩
    · have he13 : c13 = c02 := hc13_or.resolve_right (fun h4 => hc13_12 (h4.trans he12.symm))
      have he23 : c23 = c01 := hc23_or.resolve_right (fun h4 => hc23_12 (h4.trans he12.symm))
      refine ⟨c01, c02, c03, c4, w₀, w₁, w₂, w₃,
        hAeq_c, hBeq,
        by simp [hc01_02, hc01_03, hc02_03, hc4_ne.1.symm, hc4_ne.2.1.symm, hc4_ne.2.2.symm],
        by simp [hw01, hw02, hw03, hw12, hw13, hw23],
        ⟨b01, hb01M, hb01_lo⟩,
        ⟨b23, hb23M, by rw [hb23_lo, he23]⟩,
        ⟨b02, hb02M, hb02_lo⟩,
        ⟨b13, hb13M, by rw [hb13_lo, he13]⟩,
        ⟨b03, hb03M, hb03_lo⟩,
        ⟨b12, hb12M, by rw [hb12_lo, he12]⟩⟩
  obtain ⟨a₀, a₁, a₂, a₃, p₀, p₁, p₂, p₃, hAeq, hBeq', hndA, hndB,
    ⟨m0, hm0M, hm0_lo⟩, ⟨m1, hm1M, hm1_lo⟩, ⟨m2', hm2M, hm2_lo⟩,
    ⟨m3', hm3M, hm3_lo⟩, ⟨m4', hm4M, hm4_lo⟩, ⟨m5, hm5M, hm5_lo⟩⟩ := hcanon
  let vs : List P := [h₀, h₁, h₂, h₃, a₀, a₁, a₂, a₃, p₀, p₁, p₂, p₃]
  have hnd_vs : vs.Nodup := by
    have hH_nA (u v : P) (hu : u ∈ H) (hv : v ∈ A) : u ≠ v := fun eq => (mem_sdiff.mp (hAW hv)).2 (eq ▸ hu)
    have hH_nB (u v : P) (hu : u ∈ H) (hv : v ∈ B) : u ≠ v := fun eq => (mem_sdiff.mp (mem_sdiff.mp hv).1).2 (eq ▸ hu)
    have hA_nB (u v : P) (hu : u ∈ A) (hv : v ∈ B) : u ≠ v := fun eq => (mem_sdiff.mp hv).2 (eq ▸ hu)
    have h02 : h₀ ≠ h₂ := fun eq => (mem_sdiff.mp hh2_HT).2 (eq ▸ (hHQ_eq.symm ▸ mem_insert_self h₀ {h₁}))
    have h03 : h₀ ≠ h₃ := fun eq => (mem_sdiff.mp hh3_HT).2 (eq ▸ (hHQ_eq.symm ▸ mem_insert_self h₀ {h₁}))
    have h12 : h₁ ≠ h₂ := fun eq => (mem_sdiff.mp hh2_HT).2 (eq ▸ (hHQ_eq.symm ▸ mem_insert_of_mem (mem_singleton_self h₁)))
    have h13 : h₁ ≠ h₃ := fun eq => (mem_sdiff.mp hh3_HT).2 (eq ▸ (hHQ_eq.symm ▸ mem_insert_of_mem (mem_singleton_self h₁)))
    have ha (u : P) (hu : u ∈ ({a₀, a₁, a₂, a₃} : Block)) : u ∈ A := hAeq.symm ▸ hu
    have hb (u : P) (hu : u ∈ ({p₀, p₁, p₂, p₃} : Block)) : u ∈ B := hBeq'.symm ▸ hu
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hndA hndB
    simp only [vs, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true]
    refine ⟨⟨hh01, h02, h03,
        hH_nA _ _ hh0_H (ha a₀ (by simp)), hH_nA _ _ hh0_H (ha a₁ (by simp)),
        hH_nA _ _ hh0_H (ha a₂ (by simp)), hH_nA _ _ hh0_H (ha a₃ (by simp)),
        hH_nB _ _ hh0_H (hb p₀ (by simp)), hH_nB _ _ hh0_H (hb p₁ (by simp)),
        hH_nB _ _ hh0_H (hb p₂ (by simp)), hH_nB _ _ hh0_H (hb p₃ (by simp))⟩,
      ⟨h12, h13,
        hH_nA _ _ hh1_H (ha a₀ (by simp)), hH_nA _ _ hh1_H (ha a₁ (by simp)),
        hH_nA _ _ hh1_H (ha a₂ (by simp)), hH_nA _ _ hh1_H (ha a₃ (by simp)),
        hH_nB _ _ hh1_H (hb p₀ (by simp)), hH_nB _ _ hh1_H (hb p₁ (by simp)),
        hH_nB _ _ hh1_H (hb p₂ (by simp)), hH_nB _ _ hh1_H (hb p₃ (by simp))⟩,
      ⟨hh23,
        hH_nA _ _ hh2_H (ha a₀ (by simp)), hH_nA _ _ hh2_H (ha a₁ (by simp)),
        hH_nA _ _ hh2_H (ha a₂ (by simp)), hH_nA _ _ hh2_H (ha a₃ (by simp)),
        hH_nB _ _ hh2_H (hb p₀ (by simp)), hH_nB _ _ hh2_H (hb p₁ (by simp)),
        hH_nB _ _ hh2_H (hb p₂ (by simp)), hH_nB _ _ hh2_H (hb p₃ (by simp))⟩,
      ⟨hH_nA _ _ hh3_H (ha a₀ (by simp)), hH_nA _ _ hh3_H (ha a₁ (by simp)),
        hH_nA _ _ hh3_H (ha a₂ (by simp)), hH_nA _ _ hh3_H (ha a₃ (by simp)),
        hH_nB _ _ hh3_H (hb p₀ (by simp)), hH_nB _ _ hh3_H (hb p₁ (by simp)),
        hH_nB _ _ hh3_H (hb p₂ (by simp)), hH_nB _ _ hh3_H (hb p₃ (by simp))⟩,
      ⟨hndA.1.1, hndA.1.2.1, hndA.1.2.2,
        hA_nB _ _ (ha a₀ (by simp)) (hb p₀ (by simp)), hA_nB _ _ (ha a₀ (by simp)) (hb p₁ (by simp)),
        hA_nB _ _ (ha a₀ (by simp)) (hb p₂ (by simp)), hA_nB _ _ (ha a₀ (by simp)) (hb p₃ (by simp))⟩,
      ⟨hndA.2.1.1, hndA.2.1.2,
        hA_nB _ _ (ha a₁ (by simp)) (hb p₀ (by simp)), hA_nB _ _ (ha a₁ (by simp)) (hb p₁ (by simp)),
        hA_nB _ _ (ha a₁ (by simp)) (hb p₂ (by simp)), hA_nB _ _ (ha a₁ (by simp)) (hb p₃ (by simp))⟩,
      ⟨hndA.2.2.1,
        hA_nB _ _ (ha a₂ (by simp)) (hb p₀ (by simp)), hA_nB _ _ (ha a₂ (by simp)) (hb p₁ (by simp)),
        hA_nB _ _ (ha a₂ (by simp)) (hb p₂ (by simp)), hA_nB _ _ (ha a₂ (by simp)) (hb p₃ (by simp))⟩,
      ⟨hA_nB _ _ (ha a₃ (by simp)) (hb p₀ (by simp)), hA_nB _ _ (ha a₃ (by simp)) (hb p₁ (by simp)),
        hA_nB _ _ (ha a₃ (by simp)) (hb p₂ (by simp)), hA_nB _ _ (ha a₃ (by simp)) (hb p₃ (by simp))⟩,
      ⟨hndB.1.1, hndB.1.2.1, hndB.1.2.2⟩,
      ⟨hndB.2.1.1, hndB.2.1.2⟩,
      hndB.2.2.1⟩
  obtain ⟨e, he_val⟩ := equiv_of_list vs rfl hnd_vs
  have he0 : e 0 = h₀ := he_val 0
  have he1 : e 1 = h₁ := he_val 1
  have he2 : e 2 = h₂ := he_val 2
  have he3 : e 3 = h₃ := he_val 3
  have he4 : e 4 = a₀ := he_val 4
  have he5 : e 5 = a₁ := he_val 5
  have he6 : e 6 = a₂ := he_val 6
  have he7 : e 7 = a₃ := he_val 7
  have he8 : e 8 = p₀ := he_val 8
  have he9 : e 9 = p₁ := he_val 9
  have he10 : e 10 = p₂ := he_val 10
  have he11 : e 11 = p₃ := he_val 11
  let L' := renamed e L
  have hH_iff (i : P) : e i ∈ H ↔ i.val < 4 := by
    rw [hHeq]
    constructor
    · intro hi
      simp only [mem_insert, mem_singleton] at hi
      rcases hi with h0 | h1 | h2 | h3
      · have := e.injective (h0.trans he0.symm); subst this; decide
      · have := e.injective (h1.trans he1.symm); subst this; decide
      · have := e.injective (h2.trans he2.symm); subst this; decide
      · have := e.injective (h3.trans he3.symm); subst this; decide
    · intro hi
      have hi' : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by omega
      rcases hi' with h0 | h1 | h2 | h3
      · have : i = 0 := Fin.ext h0; simp [this, he0]
      · have : i = 1 := Fin.ext h1; simp [this, he1]
      · have : i = 2 := Fin.ext h2; simp [this, he2]
      · have : i = 3 := Fin.ext h3; simp [this, he3]
  have hA' : ({4, 5, 6, 7} : Block) ∈ L' :=
    (rename_mem e L _).mpr (by simpa [Finset.map_insert, he4, he5, he6, he7, ← hAeq] using hQL hAQ)
  let mVec : Fin 6 → Block := ![m0, m1, m2', m3', m4', m5]
  have hmVec_M (k : Fin 6) : mVec k ∈ M := by fin_cases k <;> assumption
  have hmVec_lo (k : Fin 6) :
      (mVec k \ H).map e.symm.toEmbedding =
        let t := betaBase6[k.val]
        {t.1, t.2.1, t.2.2} := by
    fin_cases k
    · change (m0 \ H).map e.symm.toEmbedding = {4, 8, 9}
      rw [hm0_lo, ← he4, ← he8, ← he9]; simp
    · change (m1 \ H).map e.symm.toEmbedding = {4, 10, 11}
      rw [hm1_lo, ← he4, ← he10, ← he11]; simp
    · change (m2' \ H).map e.symm.toEmbedding = {5, 8, 10}
      rw [hm2_lo, ← he5, ← he8, ← he10]; simp
    · change (m3' \ H).map e.symm.toEmbedding = {5, 9, 11}
      rw [hm3_lo, ← he5, ← he9, ← he11]; simp
    · change (m4' \ H).map e.symm.toEmbedding = {6, 8, 11}
      rw [hm4_lo, ← he6, ← he8, ← he11]; simp
    · change (m5 \ H).map e.symm.toEmbedding = {7, 9, 10}
      rw [hm5_lo, ← he7, ← he9, ← he10]; simp
  have hmVec_inj : Function.Injective mVec := by
    intro k₁ k₂ heq
    by_contra hne
    have hlo := congrArg (fun b => encode ((b \ H).map e.symm.toEmbedding)) heq
    rw [hmVec_lo k₁, hmVec_lo k₂, encode_triple, encode_triple] at hlo
    have hb1 := List.all_eq_true.mp betaBase6_disj_bool k₁ (List.mem_finRange k₁)
    have hb2 := List.all_eq_true.mp hb1 k₂ (List.mem_finRange k₂)
    simp [hne, hlo] at hb2
  have hM_surj (b : Block) (hb : b ∈ M) : ∃ k : Fin 6, mVec k = b := by
    have hsub : (univ.image mVec) ⊆ M := fun x hx => by
      obtain ⟨k, _, rfl⟩ := mem_image.mp hx; exact hmVec_M k
    have heq : univ.image mVec = M := eq_of_subset_of_card_le hsub
      (by rw [card_image_of_injective _ hmVec_inj, card_univ, Fintype.card_fin, hM6])
    obtain ⟨k, _, hk⟩ := mem_image.mp (heq.symm ▸ hb)
    exact ⟨k, hk⟩
  have hexJ (i : P) (hi : i = 0 ∨ i = 1) :
      ∃ k : Fin 6, mVec k ∈ J ∧ e i ∈ mVec k ∧
        (mVec k).map e.symm.toEmbedding =
          let t := betaBase6[k.val]
          {i, t.1, t.2.1, t.2.2} := by
    have hdeg1 : deg Q (e i) = 1 := by rcases hi with rfl | rfl <;> [exact he0.symm ▸ hh0_Q1; exact he1.symm ▸ hh1_Q1]
    have heiH : e i ∈ H := (hH_iff i).mpr (by rcases hi with rfl | rfl <;> decide)
    obtain ⟨q, hq_inc⟩ := card_pos.mp (show 0 < deg Q (e i) by omega)
    obtain ⟨hqQ, hq_ei⟩ := mem_filter.mp hq_inc
    have hqJ : q ∈ J := by
      rw [← hNJeq]
      exact mem_sdiff.mpr ⟨hqQ, fun hqz => by
        have := (mem_filter.mp hqz).2
        have := card_pos.mpr (show (q ∩ H).Nonempty from ⟨e i, mem_inter.mpr ⟨hq_ei, heiH⟩⟩)
        omega⟩
    obtain ⟨k, hk⟩ := hM_surj q (mem_union_left _ hqJ)
    subst hk
    have hqH1 : (mVec k ∩ H).card = 1 := (mem_filter.mp hqJ).2
    have hqH_eq : mVec k ∩ H = {e i} := eq_singleton_iff_unique_mem.mpr
      ⟨mem_inter.mpr ⟨hq_ei, heiH⟩, fun w hw => by
        by_contra hne
        have hs : ({w, e i} : Block) ⊆ mVec k ∩ H :=
          insert_subset hw (singleton_subset_iff.mpr (mem_inter.mpr ⟨hq_ei, heiH⟩))
        have := card_le_card hs; rw [card_pair hne] at this; omega⟩
    refine ⟨k, hqJ, hq_ei, ?_⟩
    have hs : mVec k = (mVec k \ H) ∪ (mVec k ∩ H) := (sdiff_union_inter _ H).symm
    calc (mVec k).map e.symm.toEmbedding
        = ((mVec k \ H) ∪ (mVec k ∩ H)).map e.symm.toEmbedding := by rw [← hs]
      _ = (mVec k \ H).map e.symm.toEmbedding ∪ (mVec k ∩ H).map e.symm.toEmbedding := Finset.map_union _ _
      _ = {betaBase6[k.val].1, betaBase6[k.val].2.1, betaBase6[k.val].2.2} ∪ {i} := by
          rw [hmVec_lo k, hqH_eq]; simp
      _ = {i, betaBase6[k.val].1, betaBase6[k.val].2.1, betaBase6[k.val].2.2} := by
          ext w; simp [or_comm, or_left_comm]
  obtain ⟨i0, hi0J, hi0_mem, hi0_eq⟩ := hexJ 0 (Or.inl rfl)
  obtain ⟨i1, hi1J, hi1_mem, hi1_eq⟩ := hexJ 1 (Or.inr rfl)
  have hi01 : i0 ≠ i1 := by
    intro eq; subst eq
    have hH1 : (mVec i0 ∩ H).card = 1 := (mem_filter.mp hi0J).2
    have hsub : ({h₀, h₁} : Block) ⊆ mVec i0 ∩ H :=
      insert_subset (mem_inter.mpr ⟨he0 ▸ hi0_mem, hh0_H⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨he1 ▸ hi1_mem, hh1_H⟩))
    have := card_le_card hsub; rw [card_pair hh01] at this; omega
  have hJ_eq2 : J = {mVec i0, mVec i1} := by
    symm
    apply eq_of_subset_of_card_le (insert_subset hi0J (singleton_subset_iff.mpr hi1J))
    rw [hJ2, card_pair (fun eq => hi01 (hmVec_inj eq))]
  have hk_T0 (k : Fin 6) (hk0 : k ≠ i0) (hk1 : k ≠ i1) :
      mVec k ∈ T₀ ∧ (mVec k).map e.symm.toEmbedding =
        let t := betaBase6[k.val]
        {t.1, t.2.1, t.2.2} := by
    have hnotJ : mVec k ∉ J := by
      rw [hJ_eq2, mem_insert, mem_singleton]
      rintro (h1 | h1)
      · exact hk0 (hmVec_inj h1)
      · exact hk1 (hmVec_inj h1)
    have hkT0 : mVec k ∈ T₀ := (mem_union.mp (hmVec_M k)).resolve_left hnotJ
    have h0 : mVec k ∩ H = ∅ := card_eq_zero.mp (mem_filter.mp hkT0).2
    have hs : mVec k = mVec k \ H := by
      have := (sdiff_union_inter (mVec k) H).symm
      rw [h0, union_empty] at this; exact this
    refine ⟨hkT0, ?_⟩
    conv_lhs => rw [hs]
    exact hmVec_lo k
  have hBeta7_cov : ∀ m ∈ betaBase7, ∃ b ∈ L', decode m ⊆ b ∧ ∀ i : P, i = 2 ∨ i = 3 → i ∉ b := by
    intro m hm
    simp only [betaBase7, List.mem_cons] at hm
    rcases hm with rfl | hm6
    · refine ⟨{4, 5, 6, 7}, hA', ?_, fun i hi => by rcases hi with rfl | rfl <;> decide⟩
      rw [show m4 4 5 6 7 = encode ({4, 5, 6, 7} : Block) from (encode_quad 4 5 6 7).symm, decode_encode]
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hm6
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ht
      let kf : Fin 6 := ⟨k, hk⟩
      refine ⟨(mVec kf).map e.symm.toEmbedding,
        (rename_mem e L _).mpr (by simpa [map_map] using hML (hmVec_M kf)), ?_, ?_⟩
      · have hsub : (mVec kf \ H).map e.symm.toEmbedding ⊆ (mVec kf).map e.symm.toEmbedding :=
          map_subset_map.mpr sdiff_subset
        rw [hmVec_lo kf] at hsub
        rwa [← encode_triple, decode_encode]
      · intro i hi hmem
        obtain ⟨z, hz, hze⟩ := mem_map.mp hmem
        have hz_eq : z = e i := by rw [← hze]; exact (e.apply_symm_apply z).symm
        subst hz_eq
        rcases mem_union.mp (hmVec_M kf) with hJ | hT0
        · have hqQ : mVec kf ∈ Q := sdiff_subset (filter_subset _ _ hJ)
          have hpos : 0 < deg Q (e i) := card_pos.mpr ⟨mVec kf, mem_filter.mpr ⟨hqQ, hz⟩⟩
          rcases hi with rfl | rfl
          · rw [he2] at hpos; omega
          · rw [he3] at hpos; omega
        · have := (mem_filter.mp hT0).2
          have heiH : e i ∈ H := (hH_iff i).mpr (by rcases hi with rfl | rfl <;> decide)
          have := card_pos.mpr (show (mVec kf ∩ H).Nonempty from ⟨e i, mem_inter.mpr ⟨hz, heiH⟩⟩)
          omega
  have hT1_of_hi (i : P) (hi : i = 2 ∨ i = 3) :
      ∃ a b : P × P,
        a ∈ betaRem4 ∧ b ∈ betaRem4 ∧ a ≠ b ∧ pairDisj a b = true ∧
        ({i, a.1, a.2} : Block) ∈ L' ∧ ({i, b.1, b.2} : Block) ∈ L' ∧
        ∀ c ∈ T₁, e i ∈ c → c.map e.symm.toEmbedding = {i, a.1, a.2} ∨
          c.map e.symm.toEmbedding = {i, b.1, b.2} := by
    have heiH : e i ∈ H := (hH_iff i).mpr (by rcases hi with rfl | rfl <;> decide)
    have hdegT2 : deg T (e i) = 2 := by
      rcases hi with rfl | rfl <;> [exact he2.symm ▸ hh2_T2; exact he3.symm ▸ hh3_T2]
    have hinc_eq : inc T (e i) = inc T₁ (e i) := by
      ext b
      simp only [inc, mem_filter, T₁, mem_sdiff]
      refine ⟨fun ⟨hbT, hbi⟩ => ⟨⟨hbT, fun hb0 => ?_⟩, hbi⟩, fun ⟨⟨hbT, _⟩, hbi⟩ => ⟨hbT, hbi⟩⟩
      have := (mem_filter.mp hb0).2
      have := card_pos.mpr (show (b ∩ H).Nonempty from ⟨e i, mem_inter.mpr ⟨hbi, heiH⟩⟩)
      omega
    have hcard2 : (inc T₁ (e i)).card = 2 := by rw [← hinc_eq]; exact hdegT2
    obtain ⟨c₁, c₂, hc12, hpair_c⟩ := card_eq_two.mp hcard2
    have extract_pair (c : Block) (hc_in : c ∈ inc T₁ (e i)) :
        ∃ p : P × P, p ∈ betaRem4 ∧ c.map e.symm.toEmbedding = {i, p.1, p.2} := by
      obtain ⟨hcT1, hcei⟩ := mem_filter.mp hc_in
      have hcT : c ∈ T := sdiff_subset hcT1
      have hc3 : c.card = 3 := hT3 c hcT
      have hcH1 : (c ∩ H).card = 1 := hT1_hit1 c hcT1
      have hclo2 : (c \ H).card = 2 := by have := pieces H c; omega
      let c' := c.map e.symm.toEmbedding
      have hc'_L' : c' ∈ L' := (rename_mem e L c').mpr (by simpa [c', map_map] using hTL hcT)
      have hlo'_card : ((c \ H).map e.symm.toEmbedding).card = 2 := by rw [card_map, hclo2]
      obtain ⟨u, v, huv, hlo_eq⟩ := card_eq_two.mp hlo'_card
      have hlt : ∃ p1 p2 : P, p1 < p2 ∧ ({u, v} : Block) = {p1, p2} := by
        rcases lt_or_gt_of_ne huv with h1 | h1
        · exact ⟨u, v, h1, rfl⟩
        · exact ⟨v, u, h1, pair_comm u v⟩
      obtain ⟨p1, p2, hp12, hp_eq⟩ := hlt
      rw [hp_eq] at hlo_eq
      have hp_lo (w : P) (hw : w ∈ ({p1, p2} : Block)) : 4 ≤ w.val ∧ w ∈ c' := by
        have hw' : w ∈ (c \ H).map e.symm.toEmbedding := hlo_eq.symm ▸ hw
        obtain ⟨z, hz, rfl⟩ := mem_map.mp hw'
        have hzH : z ∉ H := (mem_sdiff.mp hz).2
        have hge : 4 ≤ (e.symm z).val := by
          by_contra hlt4
          have hz' : e (e.symm z) ∈ H := (hH_iff (e.symm z)).mpr (by omega)
          exact hzH (by simpa using hz')
        exact ⟨hge, mem_map.mpr ⟨z, (mem_sdiff.mp hz).1, rfl⟩⟩
      have hciH : c ∩ H = {e i} := eq_singleton_iff_unique_mem.mpr
        ⟨mem_inter.mpr ⟨hcei, heiH⟩, fun w hw => by
          by_contra hne
          have hs : ({w, e i} : Block) ⊆ c ∩ H :=
            insert_subset hw (singleton_subset_iff.mpr (mem_inter.mpr ⟨hcei, heiH⟩))
          have := card_le_card hs; rw [card_pair hne] at this; omega⟩
      have hc'_eq : c' = {i, p1, p2} := by
        have hs : c = (c \ H) ∪ (c ∩ H) := (sdiff_union_inter c H).symm
        calc c' = ((c \ H) ∪ (c ∩ H)).map e.symm.toEmbedding := by rw [← hs]
          _ = (c \ H).map e.symm.toEmbedding ∪ (c ∩ H).map e.symm.toEmbedding := Finset.map_union _ _
          _ = {p1, p2} ∪ {i} := by rw [hlo_eq, hciH]; simp
          _ = {i, p1, p2} := by ext w; simp [or_comm, or_left_comm]
      have hprem : (p1, p2) ∈ betaRem4 := by
        apply beta_uncovered_in_rem4 p1 p2 (hp_lo p1 (by simp)).1 hp12
        intro m hm
        by_contra hboth
        simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq] at hboth
        obtain ⟨b, hbL', hsub_b, hni_b⟩ := hBeta7_cov m hm
        have hne_cb : c' ≠ b := fun eq => hni_b i hi (eq ▸ hc'_eq ▸ by simp)
        have hsub : ({p1, p2} : Block) ⊆ c' ∩ b :=
          insert_subset (mem_inter.mpr ⟨(hp_lo p1 (by simp)).2, hsub_b (mem_filter.mpr ⟨mem_univ _, hboth.1⟩)⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨(hp_lo p2 (by simp)).2,
              hsub_b (mem_filter.mpr ⟨mem_univ _, hboth.2⟩)⟩))
        have hcard := card_le_card hsub
        rw [card_pair hp12.ne] at hcard
        have hl := rename_linear e h c' hc'_L' b hbL' hne_cb
        omega
      exact ⟨(p1, p2), hprem, hc'_eq⟩
    have hc1_in : c₁ ∈ inc T₁ (e i) := hpair_c.symm ▸ mem_insert_self c₁ {c₂}
    have hc2_in : c₂ ∈ inc T₁ (e i) := hpair_c.symm ▸ mem_insert_of_mem (mem_singleton_self c₂)
    obtain ⟨p₁, hp1_rem, hc1_eq⟩ := extract_pair c₁ hc1_in
    obtain ⟨p₂, hp2_rem, hc2_eq⟩ := extract_pair c₂ hc2_in
    have hc1'_L' : ({i, p₁.1, p₁.2} : Block) ∈ L' := by
      rw [← hc1_eq]; exact (rename_mem e L _).mpr (by simpa [map_map] using hTL (sdiff_subset (mem_filter.mp hc1_in).1))
    have hc2'_L' : ({i, p₂.1, p₂.2} : Block) ∈ L' := by
      rw [← hc2_eq]; exact (rename_mem e L _).mpr (by simpa [map_map] using hTL (sdiff_subset (mem_filter.mp hc2_in).1))
    have hc12' : ({i, p₁.1, p₁.2} : Block) ≠ ({i, p₂.1, p₂.2} : Block) := by
      rw [← hc1_eq, ← hc2_eq]; exact fun eq => hc12 (map_injective _ eq)
    have hdisj12 : pairDisj p₁ p₂ = true := by
      simp only [pairDisj, beq_iff_eq]
      apply Nat.eq_of_testBit_eq
      intro k
      by_contra hboth
      simp only [Nat.testBit_and, Nat.zero_testBit, Bool.not_eq_false, Bool.and_eq_true] at hboth
      have hk1 : p₁.1.val = k ∨ p₁.2.val = k := by
        simpa [m2, Nat.testBit_or, Nat.testBit_two_pow] using hboth.1
      have hk2 : p₂.1.val = k ∨ p₂.2.val = k := by
        simpa [m2, Nat.testBit_or, Nat.testBit_two_pow] using hboth.2
      have hklt : k < 12 := by rcases hk1 with rfl | rfl <;> exact Fin.isLt _
      let w : P := ⟨k, hklt⟩
      have hw1 : w ∈ ({i, p₁.1, p₁.2} : Block) := by
        rcases hk1 with h1 | h1
        · have : p₁.1 = w := Fin.ext h1; simp [this]
        · have : p₁.2 = w := Fin.ext h1; simp [this]
      have hw2 : w ∈ ({i, p₂.1, p₂.2} : Block) := by
        rcases hk2 with h2 | h2
        · have : p₂.1 = w := Fin.ext h2; simp [this]
        · have : p₂.2 = w := Fin.ext h2; simp [this]
      have hwi : w ≠ i := by
        have h4 : 4 ≤ w.val := by
          change 4 ≤ k
          have hs := betaRem4_spec hp1_rem
          rcases hk1 with h1 | h1
          · rw [← h1]; exact hs.2.1
          · rw [← h1]; exact hs.2.2
        intro eq
        have hv : w.val = i.val := congrArg Fin.val eq
        rcases hi with rfl | rfl <;> omega
      have hsub : ({i, w} : Block) ⊆ ({i, p₁.1, p₁.2} : Block) ∩ ({i, p₂.1, p₂.2} : Block) :=
        insert_subset (mem_inter.mpr ⟨by simp, by simp⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨hw1, hw2⟩))
      have hcard := card_le_card hsub
      rw [card_pair hwi.symm] at hcard
      have hl := rename_linear e h _ hc1'_L' _ hc2'_L' hc12'
      omega
    have hp12_ne : p₁ ≠ p₂ := fun eq => hc12' (by rw [eq])
    refine ⟨p₁, p₂, hp1_rem, hp2_rem, hp12_ne, hdisj12, hc1'_L', hc2'_L', fun c hcT1 hcei => ?_⟩
    have : c ∈ inc T₁ (e i) := mem_filter.mpr ⟨hcT1, hcei⟩
    rw [hpair_c, mem_insert, mem_singleton] at this
    exact this.imp (fun h => by rw [h]; exact hc1_eq) (fun h => by rw [h]; exact hc2_eq)
  obtain ⟨u₁, u₂, hu1r, hu2r, hu12, hud, hu1L, hu2L, hu_all⟩ := hT1_of_hi 2 (Or.inl rfl)
  obtain ⟨v₁, v₂, hv1r, hv2r, hv12, hvd, hv1L, hv2L, hv_all⟩ := hT1_of_hi 3 (Or.inr rfl)
  have hdiff23 {p q : P × P} (hp : ({2, p.1, p.2} : Block) ∈ L')
      (hq : ({3, q.1, q.2} : Block) ∈ L') (hpr : p ∈ betaRem4) : p ≠ q := by
    intro eq; subst eq
    have hsp := betaRem4_spec hpr
    have hne_blk : ({2, p.1, p.2} : Block) ≠ ({3, p.1, p.2} : Block) := by
      intro heq
      have h2_in : (2 : P) ∈ ({3, p.1, p.2} : Block) := heq ▸ by simp
      simp only [mem_insert, mem_singleton] at h2_in
      rcases h2_in with h | h | h
      · exact (by decide : (2 : P) ≠ 3) h
      · have := congrArg Fin.val h; omega
      · have := congrArg Fin.val h; omega
    have hsub : ({p.1, p.2} : Block) ⊆ ({2, p.1, p.2} : Block) ∩ ({3, p.1, p.2} : Block) :=
      insert_subset (mem_inter.mpr ⟨by simp, by simp⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨by simp, by simp⟩))
    have hc' := card_le_card hsub
    rw [card_pair hsp.1.ne] at hc'
    have hl := rename_linear e h _ hp _ hq hne_blk
    omega
  have huv11 : u₁ ≠ v₁ := hdiff23 hu1L hv1L hu1r
  have huv12 : u₁ ≠ v₂ := hdiff23 hu1L hv2L hu1r
  have huv21 : u₂ ≠ v₁ := hdiff23 hu2L hv1L hu2r
  have huv22 : u₂ ≠ v₂ := hdiff23 hu2L hv2L hu2r
  obtain ⟨sp, hsp_mem, hu_sp, hv_sp⟩ :=
    classify_beta_t1 hu1r hu2r hv1r hv2r hu12 hv12 huv11 huv12 huv21 huv22 hud hvd
  let large := betaLarge i0 i1 sp
  have hmem_beta : large ∈ betaList := mem_betaList_of i0 i1 hi01 sp hsp_mem
  have hBack : ∀ m ∈ large, decode m ∈ L' ∧ 3 ≤ (decode m).card := by
    intro m hm
    unfold large betaLarge at hm
    rcases List.mem_append.mp hm with hm_front | hm_t1
    · rcases List.mem_append.mp hm_front with hm_q | hm_t0
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm_q
        rcases hm_q with rfl | rfl | rfl
        · rw [show m4 4 5 6 7 = encode ({4, 5, 6, 7} : Block) from (encode_quad 4 5 6 7).symm, decode_encode]
          have hc4 : ({4, 5, 6, 7} : Block).card = 4 := by
            have := hQ4 A hAQ; rw [← card_map e.symm.toEmbedding, hAeq, ← he4, ← he5, ← he6, ← he7] at this; simpa using this
          exact ⟨hA', by omega⟩
        · rw [show m4 0 betaBase6[i0.val].1.val betaBase6[i0.val].2.1.val betaBase6[i0.val].2.2.val =
            encode ({0, betaBase6[i0.val].1, betaBase6[i0.val].2.1, betaBase6[i0.val].2.2} : Block) from
            (encode_quad 0 _ _ _).symm, decode_encode, ← hi0_eq]
          refine ⟨(rename_mem e L _).mpr (by simpa [map_map] using hML (hmVec_M i0)), ?_⟩
          rw [card_map, hQ4 _ (sdiff_subset (filter_subset _ _ hi0J))]; omega
        · rw [show m4 1 betaBase6[i1.val].1.val betaBase6[i1.val].2.1.val betaBase6[i1.val].2.2.val =
            encode ({1, betaBase6[i1.val].1, betaBase6[i1.val].2.1, betaBase6[i1.val].2.2} : Block) from
            (encode_quad 1 _ _ _).symm, decode_encode, ← hi1_eq]
          refine ⟨(rename_mem e L _).mpr (by simpa [map_map] using hML (hmVec_M i1)), ?_⟩
          rw [card_map, hQ4 _ (sdiff_subset (filter_subset _ _ hi1J))]; omega
      · obtain ⟨k, hk_f, rfl⟩ := List.mem_map.mp hm_t0
        have hk_ne : k ≠ i0 ∧ k ≠ i1 := by
          have := (List.mem_filter.mp hk_f).2
          simp only [Bool.and_eq_true, bne_iff_ne] at this
          exact this
        have ⟨hkT0, hk_eq⟩ := hk_T0 k hk_ne.1 hk_ne.2
        rw [← encode_triple, decode_encode, ← hk_eq]
        refine ⟨(rename_mem e L _).mpr (by simpa [map_map] using hML (hmVec_M k)), ?_⟩
        rw [card_map, hT3 _ (filter_subset _ _ hkT0)]
    · have hu_mem (p : P × P) (hp : p ∈ ({sp.1, sp.2.1} : Finset (P × P))) :
          ({2, p.1, p.2} : Block) ∈ L' ∧ ({2, p.1, p.2} : Block).card = 3 := by
        rw [← hu_sp, mem_insert, mem_singleton] at hp
        have hcard3 (q : P × P) (hq : q ∈ betaRem4) : ({2, q.1, q.2} : Block).card = 3 := by
          have hs := betaRem4_spec hq
          have hn1 : (2 : P) ≠ q.1 := fun eq => by rw [← eq] at hs; omega
          have hn2 : (2 : P) ≠ q.2 := fun eq => by rw [← eq] at hs; omega
          rw [card_insert_of_notMem (by simp [hn1, hn2]), card_pair hs.1.ne]
        rcases hp with hp1 | hp2
        · rw [hp1]; exact ⟨hu1L, hcard3 u₁ hu1r⟩
        · rw [hp2]; exact ⟨hu2L, hcard3 u₂ hu2r⟩
      have hv_mem (p : P × P) (hp : p ∈ ({sp.2.2.1, sp.2.2.2} : Finset (P × P))) :
          ({3, p.1, p.2} : Block) ∈ L' ∧ ({3, p.1, p.2} : Block).card = 3 := by
        rw [← hv_sp, mem_insert, mem_singleton] at hp
        have hcard3 (q : P × P) (hq : q ∈ betaRem4) : ({3, q.1, q.2} : Block).card = 3 := by
          have hs := betaRem4_spec hq
          have hn1 : (3 : P) ≠ q.1 := fun eq => by rw [← eq] at hs; omega
          have hn2 : (3 : P) ≠ q.2 := fun eq => by rw [← eq] at hs; omega
          rw [card_insert_of_notMem (by simp [hn1, hn2]), card_pair hs.1.ne]
        rcases hp with hp1 | hp2
        · rw [hp1]; exact ⟨hv1L, hcard3 v₁ hv1r⟩
        · rw [hp2]; exact ⟨hv2L, hcard3 v₂ hv2r⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm_t1
      rcases hm_t1 with rfl | rfl | rfl | rfl
      · rw [show m3 2 sp.1.1.val sp.1.2.val = encode ({2, sp.1.1, sp.1.2} : Block) from (encode_triple 2 _ _).symm, decode_encode]
        exact ⟨(hu_mem sp.1 (by simp)).1, by rw [(hu_mem sp.1 (by simp)).2]⟩
      · rw [show m3 2 sp.2.1.1.val sp.2.1.2.val = encode ({2, sp.2.1.1, sp.2.1.2} : Block) from (encode_triple 2 _ _).symm, decode_encode]
        exact ⟨(hu_mem sp.2.1 (by simp)).1, by rw [(hu_mem sp.2.1 (by simp)).2]⟩
      · rw [show m3 3 sp.2.2.1.1.val sp.2.2.1.2.val = encode ({3, sp.2.2.1.1, sp.2.2.1.2} : Block) from (encode_triple 3 _ _).symm, decode_encode]
        exact ⟨(hv_mem sp.2.2.1 (by simp)).1, by rw [(hv_mem sp.2.2.1 (by simp)).2]⟩
      · rw [show m3 3 sp.2.2.2.1.val sp.2.2.2.2.val = encode ({3, sp.2.2.2.1, sp.2.2.2.2} : Block) from (encode_triple 3 _ _).symm, decode_encode]
        exact ⟨(hv_mem sp.2.2.2 (by simp)).1, by rw [(hv_mem sp.2.2.2 (by simp)).2]⟩
  have hL3 : ∀ b ∈ L', 3 ≤ b.card → encode b ∈ large := by
    intro b hb hb3
    let c := b.map e.toEmbedding
    have hcL : c ∈ L := (rename_mem e L b).mp hb
    have hb_eq : b = c.map e.symm.toEmbedding := by simp [c, map_map]
    have hcK : c ∈ K := mem_filter.mpr ⟨hcL, by simpa [c] using hb3⟩
    by_cases hcZ : c ∈ Z
    · rw [hZeq, mem_singleton] at hcZ; subst hcZ
      have : b = {4, 5, 6, 7} := by rw [hb_eq, hAeq, ← he4, ← he5, ← he6, ← he7]; simp
      rw [this, encode_quad]
      simp [large, betaLarge]
    · by_cases hcM : c ∈ M
      · obtain ⟨k, hk⟩ := hM_surj c hcM
        rw [← hk] at hb_eq
        by_cases hk0 : k = i0
        · subst hk0
          rw [hb_eq, hi0_eq, encode_quad]
          simp [large, betaLarge]
        · by_cases hk1 : k = i1
          · subst hk1
            rw [hb_eq, hi1_eq, encode_quad]
            simp [large, betaLarge]
          · have ⟨_, hk_eq⟩ := hk_T0 k hk0 hk1
            rw [hb_eq, hk_eq, encode_triple]
            unfold large betaLarge
            apply List.mem_append_left
            apply List.mem_append_right
            exact List.mem_map.mpr ⟨k, List.mem_filter.mpr ⟨List.mem_finRange k, by simp [hk0, hk1]⟩, rfl⟩
      · have hcQ : c ∉ Q := fun hq' => hcM (mem_union_left _ (hNJeq ▸ mem_sdiff.mpr ⟨hq', hcZ⟩))
        have hcT : c ∈ T := mem_sdiff.mpr ⟨hcK, hcQ⟩
        have hcT1 : c ∈ T₁ := mem_sdiff.mpr ⟨hcT, fun ht0 => hcM (mem_union_right _ ht0)⟩
        obtain ⟨hv, hvh⟩ := card_pos.mp (show 0 < (c ∩ H).card by rw [hT1_hit1 c hcT1]; decide)
        obtain ⟨hvc, hvH⟩ := mem_inter.mp hvh
        rw [hHeq, mem_insert, mem_insert, mem_insert, mem_singleton] at hvH
        unfold large betaLarge
        apply List.mem_append_right
        rcases hvH with hv0 | hv1 | hv2 | hv3
        · have : 0 < deg T h₀ := card_pos.mpr ⟨c, mem_filter.mpr ⟨hcT, hv0 ▸ hvc⟩⟩; omega
        · have : 0 < deg T h₁ := card_pos.mpr ⟨c, mem_filter.mpr ⟨hcT, hv1 ▸ hvc⟩⟩; omega
        · rcases hu_all c hcT1 (he2.symm ▸ hv2 ▸ hvc) with h2 | h2
          · have hm : u₁ ∈ ({sp.1, sp.2.1} : Finset (P × P)) := hu_sp ▸ mem_insert_self u₁ {u₂}
            rw [mem_insert, mem_singleton] at hm
            rw [hb_eq, h2, encode_triple]
            rcases hm with h' | h' <;> simp [h']
          · have hm : u₂ ∈ ({sp.1, sp.2.1} : Finset (P × P)) := hu_sp ▸ mem_insert_of_mem (mem_singleton_self u₂)
            rw [mem_insert, mem_singleton] at hm
            rw [hb_eq, h2, encode_triple]
            rcases hm with h' | h' <;> simp [h']
        · rcases hv_all c hcT1 (he3.symm ▸ hv3 ▸ hvc) with h3 | h3
          · have hm : v₁ ∈ ({sp.2.2.1, sp.2.2.2} : Finset (P × P)) := hv_sp ▸ mem_insert_self v₁ {v₂}
            rw [mem_insert, mem_singleton] at hm
            rw [hb_eq, h3, encode_triple]
            rcases hm with h' | h' <;> simp [h']
          · have hm : v₂ ∈ ({sp.2.2.1, sp.2.2.2} : Finset (P × P)) := hv_sp ▸ mem_insert_of_mem (mem_singleton_self v₂)
            rw [mem_insert, mem_singleton] at hm
            rw [hb_eq, h3, encode_triple]
            rcases hm with h' | h' <;> simp [h']
  exact close_of_colorable hc
    (completeMasks_sound h e hL3 hBack (List.all_eq_true.mp beta_ok large hmem_beta))

/- Main refutation for H3: eliminate Q.card = 4 and route Q.card = 3 to case_alpha / case_beta. -/

set_option maxHeartbeats 2000000 in
theorem impossible {L S : Space} (h : Frame L) (hc : CriticalCore L S)
    (hH : (highPoints S).card = 4) (he : (E2 L).card = 24)
    (hqLo : 3 ≤ (E19FourHighProfiles.quads L).card)
    (hqHi : (E19FourHighProfiles.quads L).card ≤ 4)
    (hcount : (L3 L).card + (E19FourHighProfiles.quads L).card = 14) : False := by
  have h9 := E19FourHighNoEight.no_eight_in_high h hc hH
  let H := highPoints S
  let Q := E19FourHighProfiles.quads L
  let K := L3 L
  let T := K \ Q
  let Z := Q.filter fun b => (b ∩ H).card = 0
  let N := Q \ Z
  let J := N.filter fun b => (b ∩ H).card = 1
  let T₀ := T.filter fun b => (b ∩ H).card = 0
  let mQ := ∑ b ∈ Q, (b ∩ H).card
  let mT := ∑ b ∈ T, (b ∩ H).card
  change 3 ≤ Q.card at hqLo
  change Q.card ≤ 4 at hqHi
  change K.card + Q.card = 14 at hcount
  have hW : (univ \ H : Block).card = 8 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hH]
  have hQL : Q ⊆ L := filter_subset _ _
  have hQ4 (b : Block) (hb : b ∈ Q) : b.card = 4 := (mem_filter.mp hb).2
  have hQK : Q ⊆ K := fun b hb => mem_filter.mpr ⟨hQL hb, by have := hQ4 b hb; omega⟩
  have hTL : T ⊆ L := sdiff_subset.trans (filter_subset _ _)
  have hT3 (b : Block) (hb : b ∈ T) : b.card = 3 := by
    obtain ⟨hbK, hbQ⟩ := mem_sdiff.mp hb
    have hbL := hTL hb
    have hlo : 3 ≤ b.card := (mem_filter.mp hbK).2
    have hhi := Frame.size_le h b hbL
    have hn : b.card ≠ 4 := fun eq => hbQ (mem_filter.mpr ⟨hbL, eq⟩)
    omega
  have hdegSplit (v : P) : deg T v + deg Q v = deg K v := by
    have hs : inc Q v ⊆ inc K v := filter_subset_filter _ hQK
    have hi : inc T v = inc K v \ inc Q v := by
      ext b; simp only [inc, mem_filter, mem_sdiff, T]; tauto
    change (inc T v).card + (inc Q v).card = (inc K v).card
    rw [hi, card_sdiff_of_subset hs]
    exact Nat.sub_add_cancel (card_le_card hs)
  have hvBud (v : P) (hv : v ∈ H) :
      deg T v + 2 * deg Q v ≤ 2 ∧ deg Q v ≤ 1 ∧
        deg (E2 L) v + 2 * deg T v + 3 * deg Q v = 11 := by
    have hb := high_budget h hc (h9 v hv)
    change deg L v + deg K v + deg Q v = 11 ∧ deg Q v ≤ 1 ∧
      deg (E2 L) v + 2 * deg K v + deg Q v = 11 at hb
    have hm : deg S v ≤ deg L v := card_le_card (filter_subset_filter _ (CriticalCore.sub hc))
    have hs := hdegSplit v
    have := h9 v hv
    omega
  have hmQ_eq : (∑ v ∈ H, deg Q v) = mQ := E19FourHighQuad.incident_sum Q H
  have hmT_eq : (∑ v ∈ H, deg T v) = mT := E19FourHighQuad.incident_sum T H
  have hSumBud : mT + 2 * mQ ≤ 8 := by
    rw [← hmT_eq, ← hmQ_eq, mul_sum, ← sum_add_distrib]
    calc
      ∑ v ∈ H, (deg T v + 2 * deg Q v) ≤ ∑ _v ∈ H, 2 := sum_le_sum fun v hv => (hvBud v hv).1
      _ = 8 := by rw [sum_const, smul_eq_mul, hH]
  have hSumE2 : (∑ v ∈ H, deg (E2 L) v) + 2 * mT + 3 * mQ = 44 := by
    rw [← hmT_eq, ← hmQ_eq, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    calc
      ∑ v ∈ H, (deg (E2 L) v + 2 * deg T v + 3 * deg Q v) = ∑ _v ∈ H, 11 :=
        sum_congr rfl fun v hv => (hvBud v hv).2.2
      _ = 44 := by rw [sum_const, smul_eq_mul, hH]
  have ⟨hPairB, hI6⟩ := pair_sum_bound H hH he
  have hmQ_le2 : mQ ≤ 2 := by omega
  have hnpos (b : Block) (hb : b ∈ N) : 1 ≤ (b ∩ H).card := by
    have hx := mem_sdiff.mp hb
    by_contra! hh
    exact hx.2 (mem_filter.mpr ⟨hx.1, by omega⟩)
  have hNJ := singleton_hits N (show N ⊆ Q from sdiff_subset) hnpos
  change N.card + (N \ J).card ≤ mQ at hNJ
  have hNdiff : N.card = Q.card - Z.card := card_sdiff_of_subset (filter_subset _ _)
  have hZleQ : Z.card ≤ Q.card := card_le_card (filter_subset _ _)
  have hJdiff : (N \ J).card = N.card - J.card := card_sdiff_of_subset (filter_subset _ _)
  have hJleN : J.card ≤ N.card := card_le_card (filter_subset _ _)
  have hTcard : T.card = K.card - Q.card := card_sdiff_of_subset hQK
  have hTlow : T.card ≤ mT + T₀.card := by
    have hl (b : Block) (_ : b ∈ T) :
        (1 : Nat) ≤ (b ∩ H).card + (if (b ∩ H).card = 0 then 1 else 0) := by
      split_ifs <;> omega
    have hl' := sum_le_sum hl
    simp only [sum_add_distrib, sum_const, smul_eq_mul, mul_one, sum_boole, Nat.cast_id] at hl'
    exact hl'
  have hZ_le2 : Z.card ≤ 2 ∧ (2 ≤ Z.card → J.card + T₀.card ≤ 3) := by
    by_cases hz2 : 2 ≤ Z.card
    · obtain ⟨A, hA, B, hB, hAB⟩ := one_lt_card.mp (show 1 < Z.card by omega)
      obtain ⟨hA, ha0⟩ := mem_filter.mp hA
      obtain ⟨hB, hb0⟩ := mem_filter.mp hB
      have ⟨hrest, hlim, _⟩ := two_empty_quads h hQL
        (show N ⊆ Q from sdiff_subset) (show J ⊆ N from filter_subset _ _)
        ((show T₀ ⊆ T from filter_subset _ _).trans hTL) hQ4
        (fun b hb => (mem_filter.mp hb).2)
        (fun b hb => hT3 b (mem_filter.mp hb).1)
        (fun b hb => (mem_filter.mp hb).2) hW hA hB hAB ha0 hb0
      have hsub : Z ⊆ {A, B} := fun b hb =>
        mem_insert.mpr ((hrest b (mem_filter.mp hb).1 (mem_filter.mp hb).2).imp id mem_singleton.mpr)
      have hcard := card_le_card hsub
      rw [card_pair hAB] at hcard
      exact ⟨hcard, fun _ => hlim⟩
    · exact ⟨by omega, fun h => by omega⟩
  rcases (show Q.card = 3 ∨ Q.card = 4 by omega) with hq3 | hq4
  · have hk11 : K.card = 11 := by omega
    have hz12 : Z.card = 1 ∨ Z.card = 2 := by omega
    rcases hz12 with hz1 | hz2
    · exact case_beta h hc hH he hq3 hk11 h9 hz1
    · exact case_alpha h hc hH hq3 hk11 h9 hz2
  · have hz2 : Z.card = 2 := by omega
    have hlim := hZ_le2.2 (by omega)
    omega

end E19TwentyFour

theorem OMA.solution :
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1.H3 := by
  intro L S h he hqLo hqHi hcount _ _
  exact E19TwentyFour.impossible
    (E19FourHighProfiles.Obstruction.frame h)
    (E19FourHighProfiles.Obstruction.core h)
    (E19FourHighProfiles.Obstruction.four h)
    he hqLo hqHi hcount
