import OMAReductions.R_Erdos552_erdos_552_parts_ii_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_Erdos552_erdos_552_parts_ii_R1_H3_R1_H2
open SimpleGraph Finset
open scoped Classical

-- The four-cycle embedding follows the merged Erdos552.erdos_552.parts.ii.R1.H2.
/-- Two distinct vertices with two distinct common neighbours span a four-cycle. -/
theorem c4_of_two_common {V : Type*} (G : SimpleGraph V) {a b x y : V}
    (hab : a ≠ b) (hxy : x ≠ y) (hax : G.Adj a x) (hbx : G.Adj b x)
    (hay : G.Adj a y) (hby : G.Adj b y) : (cycleGraph 4).IsContained G := by
  have h1 : a ≠ x := G.ne_of_adj hax
  have h2 : a ≠ y := G.ne_of_adj hay
  have h3 : b ≠ x := G.ne_of_adj hbx
  have h4 : b ≠ y := G.ne_of_adj hby
  let F : Fin 4 → V := ![a, x, b, y]
  have hinj : Function.Injective F := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp [F] at h ⊢ <;>
      first
      | exact h1 h | exact h1 h.symm | exact h2 h | exact h2 h.symm
      | exact h3 h | exact h3 h.symm | exact h4 h | exact h4 h.symm
      | exact hab h | exact hab h.symm | exact hxy h | exact hxy h.symm
  have hmap : ∀ i j : Fin 4, (cycleGraph 4).Adj i j → G.Adj (F i) (F j) := by
    intro i j h
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd h (by decide)
      | (simp only [F, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, Fin.zero_eta,
          Fin.mk_one, Fin.reduceFinMk]
         first
         | exact hax | exact hax.symm | exact hbx | exact hbx.symm
         | exact hay | exact hay.symm | exact hby | exact hby.symm)
  exact ⟨⟨⟨F, fun {i j} h => hmap i j h⟩, hinj⟩⟩

variable {N d : ℕ}

private lemma pruning (G : SimpleGraph (Fin (N+1))) [inst : DecidableRel G.Adj]
    (low : ∀ v, d + 1 ≤ G.degree v) :
    ∃ F ≤ G, ∀ [DecidableRel F.Adj], (∀ v, d+1 ≤ F.degree v) ∧
      ∀ x y, d+1 < F.degree x → d+1 < F.degree y → ¬ F.Adj x y := by
  classical
  let C : Set (SimpleGraph (Fin (N+1))) :=
    {F | F ≤ G ∧ ∀ [DecidableRel F.Adj] (v), d+1 ≤ F.degree v}
  have hg : G ∈ C := by
    refine ⟨le_rfl, ?_⟩
    intro inst'
    cases Subsingleton.elim inst inst'
    exact low
  obtain ⟨F,⟨sub,lo⟩,minimal⟩ := C.toFinite.exists_minimal ⟨G,hg⟩
  refine ⟨F,sub,?_⟩
  intro instF
  refine ⟨lo,?_⟩
  intro x y hx hy edge
  let D := F.deleteEdges {s(x,y)}
  have le : D ≤ F := F.deleteEdges_le _
  have mem : D ∈ C := by
    refine ⟨le.trans sub,?_⟩
    intro instD v
    have keep (w : Fin (N+1)) (hw : w ∈ F.neighborFinset v)
        (h1 : v = x → w ≠ y) (h2 : v = y → w ≠ x) :
        w ∈ D.neighborFinset v := by
      rw [mem_neighborFinset, show D = F.deleteEdges {s(x,y)} from rfl, deleteEdges_adj]
      refine ⟨(mem_neighborFinset ..).mp hw,?_⟩
      simp only [Set.mem_singleton_iff, Sym2.eq_iff]
      exact fun h => h.elim (fun a => h1 a.1 a.2) (fun a => h2 a.1 a.2)
    rw [← card_neighborFinset_eq_degree]
    by_cases vx : v = x
    · have inc : (F.neighborFinset v).erase y ⊆ D.neighborFinset v := by
        intro w hw
        obtain ⟨ne,m⟩ := mem_erase.mp hw
        exact keep w m (fun _ => ne) (fun vy => (edge.ne (vx.symm.trans vy)).elim)
      refine le_trans ?_ (card_le_card inc)
      rw [vx, card_erase_of_mem ((mem_neighborFinset ..).mpr edge), card_neighborFinset_eq_degree]
      omega
    by_cases vy : v = y
    · have inc : (F.neighborFinset v).erase x ⊆ D.neighborFinset v := by
        intro w hw
        obtain ⟨ne,m⟩ := mem_erase.mp hw
        exact keep w m (fun h => (vx h).elim) (fun _ => ne)
      refine le_trans ?_ (card_le_card inc)
      rw [vy, card_erase_of_mem ((mem_neighborFinset ..).mpr edge.symm), card_neighborFinset_eq_degree]
      omega
    have inc : F.neighborFinset v ⊆ D.neighborFinset v :=
      fun w hw => keep w hw (fun h => (vx h).elim) (fun h => (vy h).elim)
    exact (lo v).trans (card_le_card inc)
  have back : F ≤ D := minimal mem le
  have h : (F.deleteEdges {s(x,y)}).Adj x y := back edge
  exact (deleteEdges_adj.mp h).2 (Set.mem_singleton _)

private lemma orderCode {a b i j : ℕ} (hi : i < N+1) (hj : j < N+1) :
    a*(N+1)+i ≤ b*(N+1)+j ↔ a < b ∨ a = b ∧ i ≤ j := by
  constructor
  · intro h
    rcases lt_trichotomy a b with lt | eq | gt
    · exact .inl lt
    · exact .inr ⟨eq, by subst b; omega⟩
    · have hh := Nat.mul_le_mul_right (N+1) gt
      rw [Nat.succ_mul] at hh
      omega
  · rintro (lt | ⟨rfl,le⟩)
    · have hh := Nat.mul_le_mul_right (N+1) lt
      rw [Nat.succ_mul] at hh
      omega
    · omega

private lemma rows_card (v : Fin (N+1)) (e : Fin N → Fin (N+1))
    (inj : Function.Injective e) (avoid : ∀ i, e i ≠ v)
    (onto : ∀ x, x ≠ v → ∃ i, e i = x)
    (G : SimpleGraph (Fin (N+1))) [DecidableRel G.Adj] (x : Fin (N+1)) :
    (univ.filter (fun j => G.Adj x (e j))).card = ((G.neighborFinset x).erase v).card := by
  rw [← card_image_of_injective _ inj]
  congr 1
  ext y
  simp only [mem_image, mem_filter, mem_univ, true_and, mem_erase, mem_neighborFinset]
  constructor
  · rintro ⟨i,h,rfl⟩
    exact ⟨avoid i,h⟩
  · rintro ⟨ne,h⟩
    obtain ⟨i,rfl⟩ := onto y ne
    exact ⟨i,h,rfl⟩

private lemma arrange (v : Fin (N+1)) (key : Fin (N+1) → ℕ) :
    ∃ e : Fin N → Fin (N+1), Function.Injective e ∧ (∀ i, e i ≠ v) ∧
      (∀ x, x ≠ v → ∃ i, e i = x) ∧ Monotone (fun i => key (e i)) := by
  let f := key ∘ v.succAbove
  let σ := Tuple.sort f
  refine ⟨v.succAbove ∘ σ, Fin.succAbove_right_injective.comp σ.injective,
    fun i => Fin.succAbove_ne v (σ i), ?_, Tuple.monotone_sort f⟩
  intro x hx
  obtain ⟨z,hz⟩ := Fin.exists_succAbove_eq hx
  exact ⟨σ.symm z,by simpa [Function.comp_apply] using hz⟩

private lemma ordering (G : SimpleGraph (Fin (N+1)))
    (free : ¬ (cycleGraph 4).IsContained G) (v : Fin (N+1)) :
    ∃ e : Fin N → Fin (N+1), Function.Injective e ∧ (∀ i, e i ≠ v) ∧
      (∀ x, x ≠ v → ∃ i, e i = x) ∧
      (∀ i j, G.Adj v (e i) → ¬ G.Adj v (e j) → i < j) ∧
      (∀ i j, G.Adj v (e i) → G.Adj v (e j) → i < j →
        ∀ x, G.Adj v (e x) → G.Adj (e j) (e x) →
          ∃ y, G.Adj v (e y) ∧ G.Adj (e i) (e y)) ∧
      (∀ i j, G.Adj v (e i) → G.Adj v (e j) → i < j → G.Adj (e i) (e j) →
        ∀ z, G.Adj v (e z) → i < z → z < j → False) ∧
      (∀ i j, G.Adj v (e i) → G.Adj v (e j) → i < j →
        ∀ x, G.Adj (e i) (e x) → ¬ G.Adj v (e x) →
        ∀ y, G.Adj (e j) (e y) → ¬ G.Adj v (e y) → x < y) ∧
      (∀ i, G.Adj v (e i) → ∀ x, G.Adj (e i) (e x) → ¬ G.Adj v (e x) →
        ∀ y, ¬ G.Adj v (e y) → y < x → ∃ j, G.Adj v (e j) ∧ G.Adj (e j) (e y)) := by
  classical
  let has (x : Fin (N+1)) := ∃ y, G.Adj v y ∧ G.Adj x y
  let par (x : Fin (N+1)) := if h : has x then Classical.choose h else v
  have spec {x} (h : has x) : G.Adj v (par x) ∧ G.Adj x (par x) := by
    rw [show par x = Classical.choose h by simp [par,h]]
    exact Classical.choose_spec h
  have uniq {x a b} (ne : x ≠ v) (ha : G.Adj v a) (hb : G.Adj v b)
      (xa : G.Adj x a) (xb : G.Adj x b) : a = b := by
    by_contra ab
    exact free (c4_of_two_common G ne ab xa ha xb hb)
  have parent {x y} (ne : x ≠ v) (hy : G.Adj v y) (xy : G.Adj x y) : par x = y := by
    have h := spec (x := x) ⟨y,hy,xy⟩
    exact uniq ne h.1 hy h.2 xy
  let tag (x : Fin (N+1)) := if has x then min x.val (par x).val else N+1
  let code (x : Fin (N+1)) := tag x * (N+1) + x.val
  let B := (N+2)*(N+1)
  have small (x) : code x < B := by
    have le : tag x ≤ N+1 := by unfold tag; split <;> omega
    have h := Nat.mul_le_mul_right (N+1) le
    unfold code B
    rw [show N+2 = (N+1)+1 by rfl, Nat.succ_mul]
    omega
  have cmp {x y} : code x ≤ code y ↔ tag x < tag y ∨ tag x = tag y ∧ x.val ≤ y.val :=
    orderCode x.isLt y.isLt
  have pairTag {x y} (hx : G.Adj v x) (hy : G.Adj v y) (xy : G.Adj x y) :
      tag x = min x.val y.val := by
    have h : has x := ⟨y,hy,xy⟩
    simp only [tag, if_pos h, parent hx.ne.symm hy xy]
  let key (x : Fin (N+1)) :=
    if G.Adj v x then code x else if has x then B + code (par x) else B+B
  obtain ⟨e,inj,avoid,onto,mono⟩ := arrange v key
  have child {x i} (hx : ¬ G.Adj v (e x)) (hi : G.Adj v (e i)) (ix : G.Adj (e i) (e x)) :
      key (e x) = B + code (e i) := by
    have h : has (e x) := ⟨e i,hi,ix.symm⟩
    simp only [key, if_neg hx, if_pos h, parent (avoid x) hi ix.symm]
  have codes {i j} (hi : G.Adj v (e i)) (hj : G.Adj v (e j)) (lt : i < j) :
      code (e i) < code (e j) := by
    have le : key (e i) ≤ key (e j) := mono lt.le
    simp only [key, if_pos hi, if_pos hj] at le
    refine lt_of_le_of_ne le ?_
    intro eq
    have a := cmp.mp eq.le
    have b := cmp.mp eq.ge
    exact lt.ne (inj (Fin.ext (by omega)))
  have tags {i j} (hi : G.Adj v (e i)) (hj : G.Adj v (e j)) (lt : i < j) :
      tag (e i) ≤ tag (e j) := by
    have := cmp.mp (codes hi hj lt).le
    omega
  refine ⟨e,inj,avoid,onto,?_,?_,?_,?_,?_⟩
  · intro i j hi hj
    apply lt_of_not_ge
    intro ji
    have h : key (e j) ≤ key (e i) := mono ji
    simp only [key, if_neg hj, if_pos hi] at h
    have := small (e i)
    split at h <;> omega
  · intro i j hi hj lt x hx jx
    have h := tags hi hj lt
    rw [pairTag hj hx jx] at h
    have u : has (e i) := by
      by_contra hn
      simp only [tag, if_neg hn] at h
      omega
    obtain ⟨y,hy,iy⟩ := u
    obtain ⟨z,rfl⟩ := onto y hy.ne.symm
    exact ⟨z,hy,iy⟩
  · intro i j hi hj lt ij z hz iz zj
    have a := tags hi hz iz
    have b := tags hz hj zj
    rw [pairTag hi hj ij] at a
    rw [pairTag hj hi ij.symm, min_comm] at b
    have h : has (e z) := by
      by_contra hn
      simp only [tag, if_neg hn] at b
      omega
    have m := spec h
    have val : min (e z).val (par (e z)).val = min (e i).val (e j).val := by
      simpa only [tag, if_pos h] using le_antisymm b a
    have u : e z ≠ e i := fun he => iz.ne (inj he.symm)
    have w : e z ≠ e j := fun he => zj.ne (inj he)
    have hpar : par (e z) = e i ∨ par (e z) = e j := by omega
    rcases hpar with eq|eq
    · rw [eq] at m
      exact w (uniq (avoid i) hz hj m.2.symm ij)
    · rw [eq] at m
      exact u (uniq (avoid j) hz hi m.2.symm ij.symm)
  · intro i j hi hj lt x ix hx y jy hy
    apply lt_of_not_ge
    intro yx
    have h : key (e y) ≤ key (e x) := mono yx
    rw [child hx hi ix, child hy hj jy] at h
    exact (codes hi hj lt).not_ge (Nat.le_of_add_le_add_left h)
  · intro i hi x ix hx y hy yx
    have h : key (e y) ≤ key (e x) := mono yx.le
    rw [child hx hi ix] at h
    have u : has (e y) := by
      by_contra hn
      simp only [key, if_neg hy, if_neg hn] at h
      have := small (e i)
      omega
    obtain ⟨a,ha,ya⟩ := u
    obtain ⟨j,rfl⟩ := onto a ha.ne.symm
    exact ⟨j,ha,ya.symm⟩

end OMA.P_Erdos552_erdos_552_parts_ii_R1_H3_R1_H2

open OMA.P_Erdos552_erdos_552_parts_ii_R1_H3_R1_H2 SimpleGraph Finset in
theorem OMA.solution : OMA.R_Erdos552_erdos_552_parts_ii_R1_H3_R1.H2 := by
  classical
  intro N d G inst free low
  obtain ⟨F,sub,h⟩ := pruning G low
  have no4 : ¬ (cycleGraph 4).IsContained F := fun h4 => free (h4.mono_right sub)
  obtain ⟨lo,tight⟩ := @h (inferInstance : DecidableRel F.Adj)
  obtain ⟨v,_,maxi⟩ := exists_max_image (univ : Finset (Fin (N+1))) (fun u => F.degree u) univ_nonempty
  obtain ⟨e,inj,avoid,onto,first,paired,nextTo,blocks,gaps⟩ := ordering F no4 v
  let S := univ.filter (fun i => F.Adj v (e i))
  let A := fun i => univ.filter (fun j => F.Adj (e i) (e j))
  have ms {i} : i ∈ S ↔ F.Adj v (e i) := by simp [S]
  have ma {i j} : j ∈ A i ↔ F.Adj (e i) (e j) := by simp [A]
  have size : S.card = F.degree v := by
    unfold S
    rw [rows_card v e inj avoid onto F v, erase_eq_of_notMem (by simp), card_neighborFinset_eq_degree]
  have small {i} (hi : i ∈ S) : (A i).card = d := by
    have adj := ms.mp hi
    have le : F.degree (e i) ≤ d+1 := by
      by_contra! gt
      exact tight v (e i) (lt_of_lt_of_le gt (maxi _ (mem_univ _))) gt adj
    unfold A
    rw [rows_card v e inj avoid onto F (e i), card_erase_of_mem ((mem_neighborFinset ..).mpr adj.symm),
      card_neighborFinset_eq_degree]
    have := lo (e i)
    omega
  have outside {i} (hi : i ∉ S) : (A i).card = F.degree (e i) := by
    have ne : v ∉ F.neighborFinset (e i) := fun m =>
      hi (ms.mpr ((mem_neighborFinset ..).mp m).symm)
    unfold A
    rw [rows_card v e inj avoid onto F (e i), erase_eq_of_notMem ne, card_neighborFinset_eq_degree]
  have disj : (S : Set (Fin N)).PairwiseDisjoint A := by
    intro i hi j hj ne
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact no4 (c4_of_two_common F (inj.ne ne) (avoid x) (ma.mp hx) (ma.mp hy)
      (ms.mp hi).symm (ms.mp hj).symm)
  have budget : S.card * d ≤ N := by
    calc
      S.card * d = ∑ _i ∈ S, d := by simp
      _ = ∑ i ∈ S, (A i).card := sum_congr rfl fun _ m => (small m).symm
      _ = (S.biUnion A).card := (card_biUnion disj).symm
      _ ≤ N := by simpa using card_le_univ (S.biUnion A)
  refine ⟨S,A,(lo v).trans_eq size.symm,budget,?_,fun _ hi => small hi,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i hi j hj
    exact first i j (ms.mp hi) (mt ms.mpr hj)
  · intro i hi
    rw [outside hi,size]
    exact ⟨lo _,maxi _ (mem_univ _)⟩
  · exact fun i h => (ma.mp h).ne rfl
  · exact fun i j => ma.trans ((F.adj_comm _ _).trans ma.symm)
  · intro i j ne
    apply Finset.card_le_one.mpr
    intro x hx y hy
    obtain ⟨ix,jx⟩ := mem_inter.mp hx
    obtain ⟨iy,jy⟩ := mem_inter.mp hy
    by_contra xy
    exact no4 (c4_of_two_common F (inj.ne ne) (inj.ne xy)
      (ma.mp ix) (ma.mp jx) (ma.mp iy) (ma.mp jy))
  · exact fun _ hi _ hj ne => disj hi hj ne
  · intro i j hi hj hji
    rw [outside (i := i) (fun m => by have := small m; omega)] at hi
    rw [outside (i := j) (fun m => by have := small m; omega)] at hj
    exact tight _ _ hj hi (ma.mp hji)
  · intro i hi j hj lt x hx jx
    obtain ⟨y,hy,iy⟩ := paired i j (ms.mp hi) (ms.mp hj) lt x (ms.mp hx) (ma.mp jx)
    exact ⟨y,ms.mpr hy,ma.mpr iy⟩
  · intro i hi j hj lt ij z hz
    exact nextTo i j (ms.mp hi) (ms.mp hj) lt (ma.mp ij) z (ms.mp hz)
  · intro i hi j hj lt x ix hx y jy hy
    exact blocks i j (ms.mp hi) (ms.mp hj) lt x (ma.mp ix) (mt ms.mpr hx)
      y (ma.mp jy) (mt ms.mpr hy)
  · intro i hi x ix hx y hy yx
    obtain ⟨j,hj,jy⟩ := gaps i (ms.mp hi) x (ma.mp ix) (mt ms.mpr hx) y (mt ms.mpr hy) yx
    exact ⟨j,ms.mpr hj,ma.mpr jy⟩
