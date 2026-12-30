import OMAReductions.R_arxiv_1908_05879_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_arxiv_1908_05879_R1_H2_R1_H2_R1_H2_R1_H1
open Finset SimpleGraph

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

open OMA.S_arxiv_1908_05879 OMA.R_arxiv_1908_05879_R1_H2_R1_H2_R1_H2_R1

/-- A nonspanning diameter path with all remaining vertices adjacent to it. -/
def HasSpine {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ (a b : V) (p : G.Walk a b), p.IsPath ∧ p.length = G.diam ∧
    (∃ x, x ∉ p.support) ∧
    ∀ x, x ∈ p.support ∨ ∃ y ∈ p.support, G.Adj x y

def gap (i j : ℕ) : ℕ := max i j - min i j

lemma gap_comm (i j : ℕ) : gap i j = gap j i := by
  simp [gap, max_comm, min_comm]

structure Spine (G : SimpleGraph V) (D : ℕ) where
  P : Finset V
  q : V → ℕ
  q_le : ∀ x, q x ≤ D
  witness : ∀ i ≤ D, ∃ x ∈ P, q x = i
  card : P.card = D + 1
  off : ∃ x, x ∉ P
  metric : ∀ x y, x ≠ y → G.dist x y = gap (q x) (q y) +
    (if x ∈ P then 0 else 1) + (if y ∈ P then 0 else 1)

variable {D : ℕ} (S : Spine G D)

def Spine.t (x : V) : ℕ := if x ∈ S.P then 0 else 1

lemma Spine.metric' {x y : V} (h : x ≠ y) :
    G.dist x y = gap (S.q x) (S.q y) + S.t x + S.t y := S.metric x y h

lemma Spine.t_le (x : V) : S.t x ≤ 1 := by
  unfold Spine.t
  split <;> omega

lemma Spine.on_iff (x : V) : x ∈ S.P ↔ S.t x = 0 := by
  by_cases h : x ∈ S.P <;> simp [Spine.t, h]

lemma Spine.off_iff (x : V) : x ∉ S.P ↔ S.t x = 1 := by
  by_cases h : x ∈ S.P <;> simp [Spine.t, h]

lemma Spine.unique_on (hG : G.Connected) {x y : V} (hx : S.t x = 0)
    (hy : S.t y = 0) (hq : S.q x = S.q y) : x = y := by
  by_contra hn
  exact hn (hG.dist_eq_zero_iff.mp (by simp [S.metric' hn, hx, hy, hq, gap]))

def Spine.reverse : Spine G D where
  P := S.P
  q := fun x => D - S.q x
  q_le := fun _ => Nat.sub_le .. 
  witness := by
    intro i hi
    obtain ⟨x, hx, hq⟩ := S.witness (D - i) (Nat.sub_le ..)
    exact ⟨x, hx, by omega⟩
  card := S.card
  off := S.off
  metric := by
    intro x y h
    rw [S.metric x y h]
    have hx := S.q_le x
    have hy := S.q_le y
    unfold gap
    omega

lemma path_dist (hT : G.IsTree) {u v : V} (p : G.Walk u v) (hp : p.IsPath) :
    G.dist u v = p.length := by
  obtain ⟨r, hr, hlen⟩ := hT.connected.exists_path_of_dist u v
  rw [(hT.existsUnique_path u v).unique hp hr, hlen]

lemma subpath (hT : G.IsTree) {a b : V} {p : G.Walk a b} (hp : p.IsPath)
    {x y : V} (hx : x ∈ p.support) (hy : y ∈ p.support) :
    ∃ r : G.Walk x y, r.IsPath ∧ r.support ⊆ p.support ∧
      r.length = gap (G.dist a x) (G.dist a y) := by
  have forward : ∀ {u v}, u ∈ p.support → v ∈ p.support →
      G.dist a u ≤ G.dist a v →
      ∃ r : G.Walk u v, r.IsPath ∧ r.support ⊆ p.support ∧
        r.length = gap (G.dist a u) (G.dist a v) := by
    intro u v hu hv horder
    have hpre := hp.takeUntil hv
    have hlenU := path_dist hT (p.takeUntil u hu) (hp.takeUntil hu)
    have hlenV := path_dist hT (p.takeUntil v hv) hpre
    have hmem : u ∈ (p.takeUntil v hv).support := by
      rw [Walk.mem_support_iff_exists_getVert]
      refine ⟨(p.takeUntil u hu).length, ?_, by omega⟩
      rw [p.getVert_takeUntil hv (by omega), p.getVert_length_takeUntil hu]
    let r := (p.takeUntil v hv).dropUntil u hmem
    refine ⟨r, hpre.dropUntil hmem, ?_, ?_⟩
    · exact List.Subset.trans (Walk.support_dropUntil_subset_support _ _)
        (Walk.support_takeUntil_subset_support _ _)
    · have hu' := path_dist hT ((p.takeUntil v hv).takeUntil u hmem) (hpre.takeUntil hmem)
      have hd := Walk.length_dropUntil (p.takeUntil v hv) hmem
      rw [← Walk.length_takeUntil _ hmem] at hd
      change r.length = _
      change r.length = _ at hd
      unfold gap
      omega
  rcases le_total (G.dist a x) (G.dist a y) with h | h
  · exact forward hx hy h
  · obtain ⟨r, hr, hs, hl⟩ := forward hy hx h
    exact ⟨r.reverse, hr.reverse, by simpa using hs, by simpa [gap_comm, hl]⟩

theorem spine_of_path (hT : G.IsTree) (h : HasSpine G) :
    Nonempty (Spine G G.diam) := by
  obtain ⟨a, b, p, hp, hD, hoff, hattach⟩ := h
  have hbase : ∀ x, ∃ y ∈ p.support,
      if x ∈ p.support then x = y else G.Adj x y := by
    intro x
    rcases hattach x with hx | ⟨y, hy, he⟩
    · exact ⟨x, hx, by simp [hx]⟩
    · by_cases hx : x ∈ p.support
      · exact ⟨x, hx, by simp [hx]⟩
      · exact ⟨y, hy, by simpa [hx] using he⟩
  choose base hb hbe using hbase
  have heq : ∀ x ∈ p.support, base x = x := fun x hx => by
    simpa [hx, eq_comm] using hbe x
  have hadd : ∀ x, x ∉ p.support → G.Adj x (base x) := fun x hx => by
    simpa [hx] using hbe x
  refine ⟨{
    P := p.support.toFinset
    q := fun x => G.dist a (base x)
    q_le := ?_
    witness := ?_
    card := ?_
    off := by simpa using hoff
    metric := ?_ }⟩
  · intro x
    rw [path_dist hT (p.takeUntil (base x) (hb x)) (hp.takeUntil (hb x)), ← hD]
    exact Walk.length_takeUntil_le_length p (hb x)
  · intro i hi
    have hi' : i ≤ p.length := by omega
    have hx : p.getVert i ∈ p.support := Walk.getVert_mem_support _ _
    refine ⟨p.getVert i, by simpa using hx, ?_⟩
    rw [heq _ hx, path_dist hT (p.takeUntil _ hx) (hp.takeUntil hx)]
    have hget := p.getVert_length_takeUntil hx
    exact (hp.getVert_injOn (by have := p.length_takeUntil_le_length hx; simpa)
      hi' hget)
  · rw [List.toFinset_card_of_nodup hp.support_nodup, Walk.length_support, hD]
  · intro x y hne
    simp only [List.mem_toFinset]
    obtain ⟨r, hr, hs, hl⟩ := subpath hT hp (hb x) (hb y)
    obtain ⟨s, hsp, hss, hsl⟩ : ∃ s : G.Walk x (base y), s.IsPath ∧
        s.support ⊆ x :: p.support ∧ s.length = r.length + (if x ∈ p.support then 0 else 1) := by
      by_cases hx : x ∈ p.support
      · have he := heq x hx
        let s := r.copy he rfl
        exact ⟨s, by simpa [s] using hr, fun z hz => List.mem_cons_of_mem _ (hs (by simpa [s] using hz)), by simp [s, hx]⟩
      · have hn : x ∉ r.support := fun hx' => hx (hs hx')
        refine ⟨.cons (hadd x hx) r, (Walk.cons_isPath_iff _ _).mpr ⟨hr, hn⟩, ?_, by simp [hx]⟩
        simp only [Walk.support_cons]
        exact List.cons_subset_cons _ hs
    by_cases hy : y ∈ p.support
    · have he := heq y hy
      have hsd := path_dist hT (s.copy rfl he) (by simpa using hsp)
      simp only [Walk.length_copy] at hsd
      rw [hsd, hsl, hl]
      simp [hy]
    · have hn : y ∉ s.support := fun hz =>
        (List.mem_cons.mp (hss hz)).elim (fun h => hne h.symm) hy
      rw [path_dist hT (s.concat (hadd y hy).symm) (hsp.concat hn _),
        Walk.length_concat, hsl, hl]
      simp [hy]

lemma map_sum (W : Finset V) (f : V → ℕ) : (W.val.map f).sum = ∑ w ∈ W, f w :=
  Finset.sum_map_val _ _

lemma map_count (W : Finset V) (f : V → ℕ) (k : ℕ) :
    (W.val.map f).count k = (W.filter (fun w => f w = k)).card := by
  induction W using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.cons_val, Multiset.map_cons, Multiset.count_cons, ih, Finset.filter_cons]
    by_cases h : f a = k
    · simp [h, ha]
    · simp [h, Ne.symm h]

lemma profile_mem (hG : G.Connected) {W : Finset V} {x y : V}
    (he : W.val.map (G.dist x) = W.val.map (G.dist y)) : x ∈ W ↔ y ∈ W := by
  have hh := congrArg (fun m : Multiset ℕ => 0 ∈ m) he
  simpa only [Multiset.mem_map, hG.dist_eq_zero_iff, eq_comm (a := x), eq_comm (a := y), exists_eq_right,
    Finset.mem_val] using Iff.of_eq hh

lemma profile_erase_pair (hG : G.Connected) {W : Finset V} {x y : V} (hxy : x ≠ y)
    (he : W.val.map (G.dist x) = W.val.map (G.dist y)) :
    ((W.erase x).erase y).val.map (G.dist x) = ((W.erase x).erase y).val.map (G.dist y) := by
  have hm := profile_mem hG he
  by_cases hx : x ∈ W
  · have hy := hm.mp hx
    have hye : y ∈ W.erase x := Finset.mem_erase.mpr ⟨hxy.symm, hy⟩
    obtain ⟨Q, hQ⟩ : ∃ Q : Finset V, Q = (W.erase x).erase y := ⟨_, rfl⟩
    have hW : insert x (insert y Q) = W := by rw [hQ, insert_erase hye, insert_erase hx]
    have hxQ : x ∉ insert y Q := by rw [hQ, insert_erase hye]; simp
    have hyQ : y ∉ Q := by simp [hQ]
    simp only [← hW, Finset.insert_val_of_notMem hxQ, Finset.insert_val_of_notMem hyQ] at he
    rw [← hQ]
    rw [Multiset.map_cons, Multiset.map_cons, Multiset.map_cons, Multiset.map_cons,
      SimpleGraph.dist_self, SimpleGraph.dist_self,
      show G.dist y x = G.dist x y from SimpleGraph.dist_comm,
      Multiset.cons_swap (G.dist x y) 0] at he
    simpa only [Multiset.cons_inj_right] using he
  · have hy : y ∉ W := fun hy => hx (hm.mpr hy)
    simpa [erase_eq_of_notMem hx, erase_eq_of_notMem hy] using he

lemma twins_split (hG : G.Connected) {W : Finset V} (hW : IsMResolving G W)
    {x y : V} (hxy : x ≠ y)
    (hd : ∀ z, z ≠ x → z ≠ y → G.dist x z = G.dist y z) :
    x ∈ W ↔ y ∉ W := by
  have hn : ((W.erase x).erase y).val.map (G.dist x) =
      ((W.erase x).erase y).val.map (G.dist y) := by
    apply Multiset.map_congr rfl
    intro z hz
    have hz' := Finset.mem_erase.mp (Finset.mem_val.mp hz)
    exact hd z (Finset.mem_erase.mp hz'.2).1 hz'.1
  by_cases hx : x ∈ W <;> by_cases hy : y ∈ W
  · exfalso
    have hye : y ∈ W.erase x := Finset.mem_erase.mpr ⟨hxy.symm, hy⟩
    have hW' : insert x (insert y ((W.erase x).erase y)) = W := by
      rw [insert_erase hye, insert_erase hx]
    have hxQ : x ∉ insert y ((W.erase x).erase y) := by rw [insert_erase hye]; simp
    apply hW x y hxy
    rw [← hW']
    simp only [Finset.insert_val_of_notMem hxQ, Finset.insert_val_of_notMem (by simp : y ∉ (W.erase x).erase y)]
    simp only [Multiset.map_cons, SimpleGraph.dist_self,
      show G.dist y x = G.dist x y from SimpleGraph.dist_comm, hn]
    exact Multiset.cons_swap _ _ _
  · simp [hx, hy]
  · simp [hx, hy]
  · exact (hW x y hxy (by simpa [erase_eq_of_notMem hx, erase_eq_of_notMem hy] using hn)).elim

lemma Spine.twin_off {x y : V} (hx : S.t x = 1) (hy : S.t y = 1)
    (hq : S.q x = S.q y) (z : V) (hzx : z ≠ x) (hzy : z ≠ y) :
    G.dist x z = G.dist y z := by rw [S.metric' hzx.symm, S.metric' hzy.symm, hx, hy, hq]

lemma Spine.tip_metric {a b : V} (ha : S.t a = 0) (hb : S.t b = 0)
    (haq : S.q a = 0) (hbq : S.q b = D) (x : V) :
    G.dist x a = S.q x + S.t x ∧ G.dist x b = D - S.q x + S.t x := by
  constructor
  · by_cases h : x = a
    · subst x
      simp [ha, haq]
    · rw [S.metric' h, ha, haq]
      simp [gap]
  · by_cases h : x = b
    · subst x
      simp [hb, hbq]
    · rw [S.metric' h, hb, hbq]
      have := S.q_le x
      unfold gap
      omega

lemma Spine.off_interior (hD : D = G.diam) (hG : G.Connected) {x : V} (hx : S.t x = 1) :
    0 < S.q x ∧ S.q x < D := by
  obtain ⟨a, ha, haq⟩ := S.witness 0 (Nat.zero_le _)
  obtain ⟨b, hb, hbq⟩ := S.witness D le_rfl
  have ht := S.tip_metric ((S.on_iff a).mp ha) ((S.on_iff b).mp hb) haq hbq x
  haveI : Nonempty V := hG.nonempty
  have hfin := SimpleGraph.connected_iff_ediam_ne_top.mp hG
  have h₁ : G.dist x a ≤ D := hD ▸ SimpleGraph.dist_le_diam hfin
  have h₂ : G.dist x b ≤ D := hD ▸ SimpleGraph.dist_le_diam hfin
  omega

lemma Spine.tip_twin {a x : V} (ha : S.t a = 0) (haq : S.q a = 0)
    (hx : S.t x = 1) (hxq : S.q x = 1)
    (hpos : ∀ z, S.t z = 1 → 0 < S.q z) (hG : G.Connected)
    (z : V) (hza : z ≠ a) (hzx : z ≠ x) : G.dist a z = G.dist x z := by
  have hq : 0 < S.q z := by
    by_contra! hn
    have htz := S.t_le z
    by_cases ht : S.t z = 0
    · exact hza (S.unique_on hG ht ha (by omega))
    · have := hpos z (by omega)
      omega
  rw [S.metric' hza.symm, S.metric' hzx.symm, ha, haq, hx, hxq]
  unfold gap
  omega

lemma Spine.left_mixed (hG : G.Connected) {a : V} {W : Finset V}
    (ha : S.t a = 0) (haq : S.q a = 0) (haW : a ∈ W)
    (hnear : ∀ z, S.t z = 1 → S.q z = 1 → z ∉ W)
    {x y : V} (hx : S.t x = 0) (hy : S.t y = 1)
    (hq : S.q y = S.q x + 1) :
    W.val.map (G.dist x) ≠ W.val.map (G.dist y) := by
  intro he
  have hxy : x ≠ y := by intro h; subst y; omega
  by_cases hxa : x = a
  · subst x
    have hyW := (profile_mem hG he).mp haW
    exact hnear y hy (by omega) hyW
  · have hya : y ≠ a := by intro h; subst y; omega
    have haa : a ∈ (W.erase x).erase y := by simp [haW, Ne.symm hxa, Ne.symm hya]
    have hsum := congrArg Multiset.sum (profile_erase_pair hG hxy he)
    rw [map_sum, map_sum] at hsum
    have hlt : (∑ z ∈ (W.erase x).erase y, G.dist x z) <
        ∑ z ∈ (W.erase x).erase y, G.dist y z := by
      apply Finset.sum_lt_sum
      · intro z hz
        have hz' := Finset.mem_erase.mp hz
        rw [S.metric' (Finset.mem_erase.mp hz'.2).1.symm, S.metric' hz'.1.symm, hx, hy]
        unfold gap
        omega
      · refine ⟨a, haa, ?_⟩
        rw [S.metric' hxa, S.metric' hya, haq, ha, hx, hy]
        unfold gap
        omega
    exact (ne_of_lt hlt) hsum

def Spine.e (x : V) : ℕ := max (S.q x) (D - S.q x) + S.t x

lemma Spine.dist_le_e (hpos : ∀ w, S.t w = 1 → 0 < S.q w ∧ S.q w < D)
    (x w : V) : G.dist x w ≤ S.e x := by
  by_cases h : x = w
  · simp [h]
  · rw [S.metric' h]
    have hq := S.q_le w
    have ht := S.t_le w
    have htw : S.t w = 1 → 0 < S.q w ∧ S.q w < D := hpos w
    unfold Spine.e gap
    omega

lemma Spine.equal_e (hpos : ∀ w, S.t w = 1 → 0 < S.q w ∧ S.q w < D)
    {a b : V} {W : Finset V} (ha : S.t a = 0) (hb : S.t b = 0)
    (haq : S.q a = 0) (hbq : S.q b = D) (ham : a ∈ W) (hbm : b ∈ W)
    {x y : V} (he : W.val.map (G.dist x) = W.val.map (G.dist y)) : S.e x = S.e y := by
  have member : ∀ x, S.e x ∈ W.val.map (G.dist x) := by
    intro x
    obtain ⟨hxa, hxb⟩ := S.tip_metric ha hb haq hbq x
    by_cases h : S.q x ≤ D - S.q x
    · exact Multiset.mem_map.mpr ⟨b, hbm, by simp [Spine.e, max_eq_right h, hxb]⟩
    · exact Multiset.mem_map.mpr ⟨a, ham, by simp [Spine.e, max_eq_left (by omega : D - S.q x ≤ S.q x), hxa]⟩
  have le_of_mem : ∀ x k, k ∈ W.val.map (G.dist x) → k ≤ S.e x := by
    intro x k hk
    obtain ⟨w, _, rfl⟩ := Multiset.mem_map.mp hk
    exact S.dist_le_e hpos x w
  exact le_antisymm (le_of_mem y _ (he ▸ member x)) (le_of_mem x _ (he.symm ▸ member y))

lemma Spine.same_left (hG : G.Connected) {a : V} {W : Finset V}
    (ha : S.t a = 0) (haq : S.q a = 0) (haW : a ∈ W)
    (hnear : ∀ z, S.t z = 1 → S.q z = 1 → z ∉ W)
    (hsplit : ∀ x y, x ≠ y → S.t x = 1 → S.t y = 1 → S.q x = S.q y →
      (x ∈ W ↔ y ∉ W)) {x y : V} (hxy : x ≠ y)
    (hxq : 2 * S.q x ≤ D) (hyq : 2 * S.q y ≤ D)
    (he : S.e x = S.e y) :
    W.val.map (G.dist x) ≠ W.val.map (G.dist y) := by
  intro hf
  have hm := profile_mem hG hf
  have hx := S.t_le x
  have hy := S.t_le y
  have hqr := S.q_le x
  have hqs := S.q_le y
  unfold Spine.e at he
  by_cases hxt : S.t x = 0 <;> by_cases hyt : S.t y = 0
  · exact hxy (S.unique_on hG hxt hyt (by omega))
  · exact S.left_mixed hG ha haq haW hnear hxt (by omega) (by omega) hf
  · exact S.left_mixed hG ha haq haW hnear hyt (by omega) (by omega) hf.symm
  · have hs := hsplit x y hxy (by omega) (by omega) (by omega)
    tauto

lemma Spine.e_reverse (x : V) : S.reverse.e x = S.e x := by
  change max (D - S.q x) (D - (D - S.q x)) + S.t x = S.e x
  have := S.q_le x
  unfold Spine.e
  omega

lemma Spine.dist_mod_two (x w : V) :
    G.dist x w % 2 = (S.q x + S.t x + S.q w + S.t w) % 2 := by
  by_cases h : x = w
  · subst w
    simp only [SimpleGraph.dist_self]
    omega
  · rw [S.metric' h]
    unfold gap
    omega

lemma Spine.odd_opposite {W : Finset V} (hW : W.card % 2 = 1) (hD : D % 2 = 1)
    {x y : V} (hx : 2 * S.q x < D) (hy : D < 2 * S.q y) (he : S.e x = S.e y) :
    W.val.map (G.dist x) ≠ W.val.map (G.dist y) := by
  intro hf
  have hxq := S.q_le x
  have hyq := S.q_le y
  have hpar : (S.q x + S.t x) % 2 ≠ (S.q y + S.t y) % 2 := by
    unfold Spine.e at he
    omega
  have hp : ∀ w, G.dist x w % 2 = 0 ↔ ¬ G.dist y w % 2 = 0 := by
    intro w
    rw [S.dist_mod_two, S.dist_mod_two]
    omega
  have hc := congrArg (fun m : Multiset ℕ => (m.map (fun k => k % 2)).count 0) hf
  simp only [Multiset.map_map, Function.comp_def, map_count] at hc
  have hfilter : W.filter (fun w => G.dist x w % 2 = 0) =
      W.filter (fun w => ¬ G.dist y w % 2 = 0) := by
    ext w
    simp [hp w]
  rw [hfilter] at hc
  have hadd := Finset.card_filter_add_card_filter_not (s := W) (fun w => G.dist y w % 2 = 0)
  omega

def Spine.depth (r : ℕ) (x : V) : ℕ := gap (S.q x) r + S.t x

lemma Spine.depth_reverse {r : ℕ} (hD : D = 2 * r) (x : V) :
    S.reverse.depth r x = S.depth r x := by
  have := S.q_le x
  change gap (D - S.q x) r + S.t x = _
  unfold Spine.depth gap
  omega

lemma Spine.depth_e {r : ℕ} (hD : D = 2 * r) (x : V) :
    S.e x = r + S.depth r x := by
  have := S.q_le x
  unfold Spine.depth Spine.e gap
  omega

lemma Spine.cross_filter {r : ℕ} (hD : D = 2 * r) (hr : 2 ≤ r)
    {a b : V} (ha : S.t a = 0) (haq : S.q a = 0)
    (hbq : S.q b = D) {W : Finset V}
    (htips : ∀ w ∈ W, w = a ∨ w = b ∨ S.depth r w < r)
    {x : V} (hxq : S.q x < r) :
    W.filter (fun w => G.dist x w = S.depth r x + r - 1) =
      W.filter (fun w => r ≤ S.q w ∧ S.depth r w = r - 1) := by
  ext w
  simp only [mem_filter]
  refine and_congr_right (fun hw => ?_)
  have hq := S.q_le w
  have ht := S.t_le x
  by_cases hside : r ≤ S.q w
  · have hne : x ≠ w := by intro h; subst w; omega
    rw [S.metric' hne]
    unfold Spine.depth gap
    omega
  · have hlow : G.dist x w < S.depth r x + r - 1 := by
      by_cases hsame : x = w
      · subst w
        simp only [SimpleGraph.dist_self]
        omega
      · rw [S.metric' hsame]
        rcases htips w hw with rfl | rfl | hlo
        · unfold Spine.depth gap
          omega
        · omega
        · unfold Spine.depth gap at *
          omega
    simp [hside, ne_of_lt hlow]

def Spine.sideCount (r : ℕ) (W : Finset V) (left : Bool) : ℕ :=
  (W.filter (fun w => S.depth r w = r - 1 ∧
    if left then S.q w < r else r < S.q w)).card

lemma Spine.even_opposite (hG : G.Connected) {r : ℕ} (hD : D = 2 * r) (hr : 2 ≤ r)
    {a b : V} (ha : S.t a = 0) (haq : S.q a = 0)
    (hb : S.t b = 0) (hbq : S.q b = D) {W : Finset V}
    (htips : ∀ w ∈ W, w = a ∨ w = b ∨ S.depth r w < r)
    (hs : S.sideCount r W true ≠ S.sideCount r W false)
    {x y : V} (hxq : S.q x < r) (hyq : r < S.q y) (he : S.e x = S.e y) :
    W.val.map (G.dist x) ≠ W.val.map (G.dist y) := by
  intro hf
  have hed : S.depth r x = S.depth r y := by
    rw [S.depth_e hD, S.depth_e hD] at he
    omega
  have hc := congrArg (fun m : Multiset ℕ => m.count (S.depth r x + r - 1)) hf
  rw [map_count, map_count, S.cross_filter hD hr ha haq hbq htips hxq, hed] at hc
  have hreverse : W.filter (fun w => G.dist y w = S.depth r y + r - 1) =
      W.filter (fun w => S.q w ≤ r ∧ S.depth r w = r - 1) := by
    have hb' : S.reverse.q b = 0 := by change D - S.q b = 0; omega
    have ha' : S.reverse.q a = D := by change D - S.q a = D; omega
    have hy' : S.reverse.q y < r := by change D - S.q y < r; omega
    have htip' : ∀ w ∈ W, w = b ∨ w = a ∨ S.reverse.depth r w < r := by
      intro w hw
      rw [S.depth_reverse hD]
      exact (htips w hw).elim (fun h => Or.inr (Or.inl h))
        (fun h => h.elim Or.inl (fun h => Or.inr (Or.inr h)))
    rw [← S.depth_reverse hD y, S.reverse.cross_filter hD hr hb hb' ha' htip' hy']
    ext w
    simp only [mem_filter, S.depth_reverse hD]
    change (w ∈ W ∧ r ≤ D - S.q w ∧ S.depth r w = r - 1) ↔
      (w ∈ W ∧ S.q w ≤ r ∧ S.depth r w = r - 1)
    have hwq := S.q_le w
    have hi : r ≤ D - S.q w ↔ S.q w ≤ r := by omega
    simp only [hi]
  rw [hreverse] at hc
  let C := W.filter (fun w => S.depth r w = r - 1 ∧ S.q w = r)
  have union_eq : ∀ side : Bool,
      W.filter (fun w => (if side then S.q w ≤ r else r ≤ S.q w) ∧ S.depth r w = r - 1) =
      W.filter (fun w => S.depth r w = r - 1 ∧
        if side then S.q w < r else r < S.q w) ∪ C := by
    intro side
    ext w
    by_cases hw : w ∈ W <;> by_cases hd : S.depth r w = r - 1 <;>
      cases side <;> simp [C, hw, hd] <;> omega
  have card_eq : ∀ side : Bool,
      (W.filter (fun w => (if side then S.q w ≤ r else r ≤ S.q w) ∧
        S.depth r w = r - 1)).card = S.sideCount r W side + C.card := by
    intro side
    rw [union_eq, Finset.card_union_of_disjoint]
    · rfl
    · apply Finset.disjoint_left.mpr
      intro w h₁ h₂
      have hq := (mem_filter.mp h₂).2.2
      have hside := (mem_filter.mp h₁).2.2
      cases side <;> simp_all
  have h₁ := card_eq false
  have h₂ := card_eq true
  simp only [Bool.false_eq_true, Bool.true_eq, if_false, if_true] at h₁ h₂
  omega

lemma Spine.resolving (hG : G.Connected) (hD : 3 ≤ D)
    (hpos : ∀ z, S.t z = 1 → 0 < S.q z ∧ S.q z < D)
    {a b : V} (ha : S.t a = 0) (haq : S.q a = 0) (hb : S.t b = 0) (hbq : S.q b = D)
    {W : Finset V} (haW : a ∈ W) (hbW : b ∈ W)
    (hnear : ∀ z, S.t z = 1 → (S.q z = 1 ∨ S.q z + 1 = D) → z ∉ W)
    (hsplit : ∀ x y, x ≠ y → S.t x = 1 → S.t y = 1 → S.q x = S.q y →
      (x ∈ W ↔ y ∉ W))
    (hodd : D % 2 = 1 → W.card % 2 = 1)
    (heven : ∀ r, D = 2 * r → (∀ w ∈ W, w = a ∨ w = b ∨ S.depth r w < r) ∧
      S.sideCount r W true ≠ S.sideCount r W false) :
    IsMResolving G W := by
  have oriented : ∀ x y, x ≠ y → S.q x ≤ S.q y →
      W.val.map (G.dist x) ≠ W.val.map (G.dist y) := by
    intro x y hxy horder hf
    have he := S.equal_e hpos ha hb haq hbq haW hbW hf
    by_cases hl : 2 * S.q y ≤ D
    · exact S.same_left hG ha haq haW (fun z ht hq => hnear z ht (Or.inl hq))
        hsplit hxy (by omega) hl he hf
    by_cases hr : D ≤ 2 * S.q x
    · have hq (w : V) : S.reverse.q w = D - S.q w := rfl
      have ht (w : V) : S.reverse.t w = S.t w := rfl
      refine S.reverse.same_left hG hb (by rw [hq, hbq]; omega) hbW ?_ ?_ hxy
        (by rw [hq]; omega) (by rw [hq]; omega) (by simpa [S.e_reverse]) hf
      · intro z hz hzq
        rw [hq] at hzq
        exact hnear z hz (Or.inr (by omega))
      · intro u v huvs hu hv huv
        rw [hq, hq] at huv
        have huq := S.q_le u
        have hvq := S.q_le v
        exact hsplit u v huvs hu hv (by omega)
    by_cases ho : D % 2 = 1
    · exact S.odd_opposite (hodd ho) ho (by omega) (by omega) he hf
    let r := D / 2
    have hDr : D = 2 * r := by dsimp [r]; omega
    obtain ⟨ht, hs⟩ := heven r hDr
    exact S.even_opposite hG hDr (by omega) ha haq hb hbq ht hs (by omega) (by omega) he hf
  intro x y hxy
  rcases le_total (S.q x) (S.q y) with h | h
  · exact oriented x y hxy h
  · exact fun hf => oriented y x hxy.symm h hf.symm

lemma Spine.sideCount_insert (r : ℕ) (W : Finset V) {a : V} (ha : a ∉ W) (side : Bool) :
    S.sideCount r (insert a W) side = S.sideCount r W side +
      (if S.depth r a = r - 1 ∧ (if side then S.q a < r else r < S.q a) then 1 else 0) := by
  let p := fun w => S.depth r w = r - 1 ∧ (if side then S.q w < r else r < S.q w)
  change ((insert a W).filter p).card = (W.filter p).card + (if p a then 1 else 0)
  by_cases hp : p a
  · have he : (insert a W).filter p = insert a (W.filter p) := by
      ext x
      by_cases h : x = a
      · subst x; simp [hp]
      · simp [h]
    have ha' : a ∉ W.filter p := fun h => ha (mem_filter.mp h).1
    rw [he, card_insert_of_notMem ha', if_pos hp]
  · have he : (insert a W).filter p = W.filter p := by
      ext x
      by_cases h : x = a
      · subst x; simp [hp]
      · simp [h]
    simp [he, hp]

theorem Spine.bound (S : Spine G D) (hG : G.Connected) (hD : 3 ≤ D) (hd : D = G.diam)
    {W : Finset V} (hW : IsMResolving G W) :
    ∃ U : Finset V, IsMResolving G U ∧ U.card + D ≤ Fintype.card V + 1 := by
  obtain ⟨a, ha, haq⟩ := S.witness 0 (Nat.zero_le _)
  obtain ⟨b, hb, hbq⟩ := S.witness D le_rfl
  obtain ⟨a₁, ha₁, ha₁q⟩ := S.witness 1 (by omega)
  obtain ⟨b₁, hb₁, hb₁q⟩ := S.witness (D - 1) (by omega)
  have hta := (S.on_iff a).mp ha
  have htb := (S.on_iff b).mp hb
  have hta₁ := (S.on_iff a₁).mp ha₁
  have htb₁ := (S.on_iff b₁).mp hb₁
  have hpos := fun z => S.off_interior hd hG (x := z)
  have hsplit : ∀ x y, x ≠ y → S.t x = 1 → S.t y = 1 → S.q x = S.q y →
      (x ∈ W ↔ y ∉ W) := fun x y hn hx hy hq =>
    twins_split hG hW hn (S.twin_off hx hy hq)
  have hleft : ∀ x, S.t x = 1 → S.q x = 1 → (a ∈ W ↔ x ∉ W) := by
    intro x hx hq
    have hn : a ≠ x := by intro he; subst x; omega
    exact twins_split hG hW hn (S.tip_twin hta haq hx hq (fun z hz => (hpos z hz).1) hG)
  have hright : ∀ x, S.t x = 1 → S.q x + 1 = D → (b ∈ W ↔ x ∉ W) := by
    intro x hx hq
    have hn : b ≠ x := by intro he; subst x; omega
    have hq' : S.reverse.q x = 1 := by change D - S.q x = 1; omega
    have hb' : S.reverse.q b = 0 := by change D - S.q b = 0; omega
    apply twins_split hG hW hn (S.reverse.tip_twin htb hb' hx hq' ?_ hG)
    intro z hz
    change 0 < D - S.q z
    exact Nat.sub_pos_of_lt (hpos z hz).2
  have hinter : ∀ x y, x ≠ y → S.t x = 1 → S.t y = 1 → S.q x = S.q y →
      1 < S.q x ∧ S.q x + 1 < D := by
    intro x y hn hx hy hq
    have hp := hpos x hx
    have hsp := hsplit x y hn hx hy hq
    constructor
    · by_contra! hl
      have hv := hleft x hx (by omega)
      have hw := hleft y hy (by omega)
      tauto
    · by_contra! hr
      have hv := hright x hx (by omega)
      have hw := hright y hy (by omega)
      tauto
  let T := W.filter (fun x => S.t x = 1 ∧ 1 < S.q x ∧ S.q x + 1 < D ∧
      ∃ y, x ≠ y ∧ S.t y = 1 ∧ S.q x = S.q y)
  have hTt : ∀ x ∈ T, S.t x = 1 := fun x hx => (mem_filter.mp hx).2.1
  have hTsplit : ∀ x y, x ≠ y → S.t x = 1 → S.t y = 1 → S.q x = S.q y →
      (x ∈ T ↔ y ∉ T) := by
    intro x y hn hx hy hq
    obtain ⟨hi, hj⟩ := hinter x y hn hx hy hq
    have hxT : x ∈ T ↔ x ∈ W := by
      simp [T, hx, hi, hj, show ∃ z, x ≠ z ∧ S.t z = 1 ∧ S.q x = S.q z from ⟨y, hn, hy, hq⟩]
    have hyT : y ∈ T ↔ y ∈ W := by
      simp [T, hy, show 1 < S.q y by omega, show S.q y + 1 < D by omega,
        show ∃ z, y ≠ z ∧ S.t z = 1 ∧ S.q y = S.q z from ⟨x, hn.symm, hx, hq.symm⟩]
    rw [hxT, hyT]
    exact hsplit x y hn hx hy hq
  have hTsub : T ⊆ univ \ S.P := by
    intro x hx
    simp [(S.off_iff x).mpr (hTt x hx)]
  have hTcard : T.card < Fintype.card V - (D + 1) := by
    rw [← S.card, ← Finset.card_univ, ← card_sdiff_of_subset (subset_univ S.P)]
    apply card_lt_card
    obtain ⟨x, hx⟩ := S.off
    have hn : ∃ z ∉ T, z ∈ univ \ S.P := by
      by_cases hxT : x ∈ T
      · obtain ⟨y, hxy, hyt, hq⟩ := (mem_filter.mp hxT).2.2.2.2
        exact ⟨y, (hTsplit x y hxy ((S.off_iff x).mp hx) hyt hq).mp hxT,
          by simp [(S.off_iff y).mpr hyt]⟩
      · exact ⟨x, hxT, by simp [hx]⟩
    obtain ⟨z, hz, hz'⟩ := hn
    exact Finset.ssubset_iff.mpr ⟨z, hz, insert_subset hz' hTsub⟩
  let K := insert a (insert b T)
  have hKcard : K.card ≤ T.card + 2 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right (card_insert_le _ _) 1)
  have hKa : a ∈ K := by simp [K]
  have hKb : b ∈ K := by simp [K]
  have hKt : ∀ x, S.t x = 1 → (x ∈ K ↔ x ∈ T) := by
    intro x hx
    have hax : x ≠ a := by intro he; subst x; omega
    have hbx : x ≠ b := by intro he; subst x; omega
    simp [K, hax, hbx]
  have hfinish : ∀ U : Finset V, a ∈ U → b ∈ U →
      (∀ x, S.t x = 1 → (x ∈ U ↔ x ∈ T)) → U.card ≤ T.card + 3 →
      (D % 2 = 1 → U.card % 2 = 1) →
      (∀ r, D = 2 * r → (∀ w ∈ U, w = a ∨ w = b ∨ S.depth r w < r) ∧
        S.sideCount r U true ≠ S.sideCount r U false) →
      ∃ U : Finset V, IsMResolving G U ∧ U.card + D ≤ Fintype.card V + 1 := by
    intro U hau hbu hU hg ho he
    refine ⟨U, S.resolving hG hD hpos hta haq htb hbq hau hbu ?_ ?_ ho he, by omega⟩
    · intro z hz hnear hzU
      have hT := (mem_filter.mp ((hU z hz).mp hzU)).2
      rcases hnear with h | h <;> omega
    · intro x y hn hx hy hq
      rw [hU x hx, hU y hy]
      exact hTsplit x y hn hx hy hq
  have not_a₁ : a₁ ∉ K := by
    intro hm
    rcases (show a₁ = a ∨ a₁ = b ∨ a₁ ∈ T by simpa [K] using hm) with he | he | he
    · rw [he] at ha₁q; omega
    · rw [he] at ha₁q; omega
    · have := hTt a₁ he; omega
  have not_b₁ : b₁ ∉ K := by
    intro hm
    rcases (show b₁ = a ∨ b₁ = b ∨ b₁ ∈ T by simpa [K] using hm) with he | he | he
    · rw [he] at hb₁q; omega
    · rw [he] at hb₁q; omega
    · have := hTt b₁ he; omega
  have finish_insert : ∀ m, S.t m = 0 → m ∉ K →
      (D % 2 = 1 → (K.card + 1) % 2 = 1) →
      (∀ r, D = 2 * r → (∀ w ∈ insert m K, w = a ∨ w = b ∨ S.depth r w < r) ∧
        S.sideCount r (insert m K) true ≠ S.sideCount r (insert m K) false) →
      ∃ U : Finset V, IsMResolving G U ∧ U.card + D ≤ Fintype.card V + 1 := by
    intro m hm hmk ho he
    refine hfinish (insert m K) (mem_insert_of_mem hKa) (mem_insert_of_mem hKb) ?_
      (by rw [card_insert_of_notMem hmk]; omega) (by rwa [card_insert_of_notMem hmk]) he
    intro x hx
    have hxm : x ≠ m := by intro he; subst x; omega
    simpa [hxm] using hKt x hx
  by_cases ho : D % 2 = 1
  · by_cases hodd : K.card % 2 = 1
    · exact hfinish K hKa hKb hKt (by omega) (fun _ => hodd) (by omega)
    · exact finish_insert a₁ hta₁ not_a₁ (by omega) (by omega)
  · let r := D / 2
    have hr : D = 2 * r := by dsimp [r]; omega
    have hdepthK : ∀ w ∈ K, w = a ∨ w = b ∨ S.depth r w < r := by
      intro w hk
      rcases (show w = a ∨ w = b ∨ w ∈ T by simpa [K] using hk) with he | he | he
      · exact Or.inl he
      · exact Or.inr (Or.inl he)
      · have ht := (mem_filter.mp he).2
        right; right
        unfold Spine.depth gap
        omega
    have hleftDepth : S.depth r a₁ = r - 1 := by unfold Spine.depth gap; omega
    have hrightDepth : S.depth r b₁ = r - 1 := by unfold Spine.depth gap; omega
    by_cases hsize : S.sideCount r K false ≤ S.sideCount r K true
    · apply finish_insert a₁ hta₁ not_a₁ (by omega)
      intro k hk
      have he : k = r := by omega
      subst k
      refine ⟨?_, ?_⟩
      · intro w hw
        rcases mem_insert.mp hw with rfl | hw
        · exact Or.inr (Or.inr (by omega))
        · exact hdepthK w hw
      · rw [S.sideCount_insert _ _ not_a₁, S.sideCount_insert _ _ not_a₁]
        simp [hleftDepth, show S.q a₁ < r by omega, show ¬r < S.q a₁ by omega]
        omega
    · apply finish_insert b₁ htb₁ not_b₁ (by omega)
      intro k hk
      have he : k = r := by omega
      subst k
      refine ⟨?_, ?_⟩
      · intro w hw
        rcases mem_insert.mp hw with rfl | hw
        · exact Or.inr (Or.inr (by omega))
        · exact hdepthK w hw
      · rw [S.sideCount_insert _ _ not_b₁, S.sideCount_insert _ _ not_b₁]
        simp [hrightDepth, show ¬S.q b₁ < r by omega, show r < S.q b₁ by omega]
        omega

theorem caterpillar_bound (hT : G.IsTree) (hD : 3 ≤ G.diam) (h : HasSpine G)
    {W : Finset V} (hW : IsMResolving G W) :
    ∃ U : Finset V, IsMResolving G U ∧ U.card + G.diam ≤ Fintype.card V + 1 := by
  obtain ⟨S⟩ := spine_of_path hT h
  exact S.bound hT.connected hD rfl hW

lemma balanced_tips (hT : G.IsTree) (h : HasSpine G) (hD : G.diam = 2) :
    ∃ B : Finset V, ∃ a b : V, a ≠ b ∧ B.val.map (G.dist a) = B.val.map (G.dist b) ∧
      ∀ w : V, w ∉ B → G.dist a w = G.dist b w := by
  obtain ⟨S⟩ := spine_of_path hT h
  obtain ⟨a, ha, haq⟩ := S.witness 0 (Nat.zero_le _)
  obtain ⟨b, hb, hbq⟩ := S.witness G.diam le_rfl
  have hat := (S.on_iff a).mp ha
  have hbt := (S.on_iff b).mp hb
  have hab : a ≠ b := by intro he; rw [he] at haq; omega
  refine ⟨{a, b}, a, b, hab, ?_, ?_⟩
  · simp only [Finset.insert_val_of_notMem (by simpa using hab : a ∉ ({b} : Finset V)),
      Finset.singleton_val, Multiset.map_cons, Multiset.map_singleton, SimpleGraph.dist_self,
      show G.dist b a = G.dist a b from SimpleGraph.dist_comm]
    exact Multiset.cons_swap _ _ _
  · intro w hw
    have hwa : w ≠ a := fun he => hw (by simp [he])
    have hwb : w ≠ b := fun he => hw (by simp [he])
    have hq := S.q_le w
    have ht := S.t_le w
    have hqw : S.q w = 1 := by
      by_cases hwt : S.t w = 0
      · have hn₁ : S.q w ≠ 0 := fun he => hwa (S.unique_on hT.connected hwt hat (he.trans haq.symm))
        have hn₂ : S.q w ≠ 2 := fun he => hwb (S.unique_on hT.connected hwt hbt (by omega))
        omega
      · exact (by have := S.off_interior rfl hT.connected (x := w) (by omega); omega)
    obtain ⟨h₁, h₂⟩ := S.tip_metric hat hbt haq hbq w
    rw [SimpleGraph.dist_comm (u := a), SimpleGraph.dist_comm (u := b)]
    omega

end OMA.P_arxiv_1908_05879_R1_H2_R1_H2_R1_H2_R1_H1

open OMA.R_arxiv_1908_05879_R1_H2_R1_H2_R1_H2_R1 OMA.P_arxiv_1908_05879_R1_H2_R1_H2_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_arxiv_1908_05879_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro V _ _ G hT hSp hSparse W hW
  have hgt : 1 < G.diam := hSparse 0 Fin.elim0
    (fun i => Fin.elim0 i) (fun {i} => Fin.elim0 i)
  have hD : 3 ≤ G.diam := by
    by_contra! hs
    obtain ⟨B, a, b, hab, hB, hOut⟩ := balanced_tips hT hSp (by omega)
    have hgt' := hSparse 1 (fun _ => B) (fun _ => ⟨a, b, hab, hB, hOut⟩)
      (fun {i j} hij => (hij (Subsingleton.elim i j)).elim)
    omega
  exact caterpillar_bound hT hD hSp hW
