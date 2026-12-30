import OMAReductions.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1_H2_R1_H2_R1_H1_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy
/-!
Every odd cubic permutation graph (two disjoint odd cycles of equal length 2 * k + 1 joined by
a perfect matching induced by a permutation) admits a five-perfect-matching cover.
The proof takes the cross-matching M0 together with four matchings M(u) using one cross-edge
each, selected by the pigeonhole principle on Fin (2 * k + 1) x Fin (2 * k + 1).
-/

namespace OMA.P_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3

open SimpleGraph BergeFulkersonConjecture Finset

def nearRel {k : ℕ} (u a b : Fin (2 * k + 1)) : Prop :=
  ((a - u).val % 2 = 1 ∧ b = a + 1) ∨ ((b - u).val % 2 = 1 ∧ a = b + 1)

lemma val_sub_one_of_ne_zero {n : ℕ} [NeZero n] (x : Fin n) (hx : x.val ≠ 0) :
    (x - 1).val = x.val - 1 := by
  rcases n with _ | _ | m
  · exact False.elim (NeZero.ne 0 rfl)
  · have := x.isLt; omega
  · have h1' : (1 : Fin (m + 2)).val = 1 := by
      change 1 % (m + 2) = 1
      exact Nat.mod_eq_of_lt (by omega)
    rw [Fin.val_sub, h1']
    have hxlt : x.val < m + 2 := x.isLt
    have : m + 2 - 1 + x.val = (m + 2) + (x.val - 1) := by omega
    rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

lemma val_sub_one_of_zero {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    ((0 : Fin n) - 1).val = n - 1 := by
  have h1 : (1 : Fin n).val = 1 := by
    change 1 % n = 1
    exact Nat.mod_eq_of_lt (by omega)
  rw [Fin.val_sub, h1]
  simp [Nat.mod_eq_of_lt (by omega : n - 1 < n)]

lemma add_one_ne_sub_one {k : ℕ} (hk : 1 ≤ k) (a : Fin (2 * k + 1)) :
    a + 1 ≠ a - 1 := by
  intro h
  have h2 : (1 : Fin (2 * k + 1)) + 1 = 0 := by
    have : (a + 1) - (a - 1) = 0 := sub_eq_zero.mpr h
    calc (1 : Fin (2 * k + 1)) + 1 = (a + 1) - (a - 1) := by abel
      _ = 0 := this
  have hval := congrArg Fin.val h2
  have h1v : (1 : Fin (2 * k + 1)).val = 1 := by
    change 1 % (2 * k + 1) = 1
    exact Nat.mod_eq_of_lt (by omega)
  rw [Fin.val_add, h1v] at hval
  change (1 + 1) % (2 * k + 1) = 0 at hval
  rw [Nat.mod_eq_of_lt (by omega)] at hval
  omega

lemma nearRel_not_left {k : ℕ} (hk : 1 ≤ k) (u b : Fin (2 * k + 1)) :
    ¬ nearRel u u b := by
  rintro (⟨hodd, _⟩ | ⟨hodd, hbu⟩)
  · simp at hodd
  · have hb : b = u - 1 := by rw [hbu]; abel
    rw [hb] at hodd
    have hsub : (u - 1) - u = (0 : Fin (2 * k + 1)) - 1 := by abel
    rw [hsub, val_sub_one_of_zero (by omega)] at hodd
    omega

lemma nearRel_existsUnique {k : ℕ} (u a : Fin (2 * k + 1)) (ha : a ≠ u) :
    ∃! b, nearRel u a b := by
  have hsub_ne : (a - u).val ≠ 0 := by
    intro h0
    apply ha
    exact sub_eq_zero.mp (Fin.ext h0)
  by_cases hodd : (a - u).val % 2 = 1
  · refine ⟨a + 1, Or.inl ⟨hodd, rfl⟩, ?_⟩
    rintro b (⟨_, rfl⟩ | ⟨hb_odd, hab⟩)
    · rfl
    · have hb : b = a - 1 := by rw [hab]; abel
      rw [hb] at hb_odd
      have h1 : (a - 1) - u = (a - u) - 1 := by abel
      rw [h1, val_sub_one_of_ne_zero (a - u) hsub_ne] at hb_odd
      omega
  · refine ⟨a - 1, Or.inr ⟨?_, by abel⟩, ?_⟩
    · have h1 : (a - 1) - u = (a - u) - 1 := by abel
      rw [h1, val_sub_one_of_ne_zero (a - u) hsub_ne]
      omega
    · rintro b (⟨h', _⟩ | ⟨_, hab⟩)
      · exact False.elim (hodd h')
      · rw [hab]; abel

lemma nearHit_card {k : ℕ} (u : Fin (2 * k + 1)) :
    (Finset.univ.filter fun i : Fin (2 * k + 1) => (i - u).val % 2 = 1).card = k := by
  let f : Fin k → Fin (2 * k + 1) := fun t => u + ⟨2 * t.val + 1, by omega⟩
  have hfinj : Function.Injective f := by
    intro t1 t2 h
    have h1 := add_left_cancel h
    have hv := congrArg Fin.val h1
    dsimp at hv
    exact Fin.ext (by omega)
  have heq : (Finset.univ.filter fun i : Fin (2 * k + 1) => (i - u).val % 2 = 1) =
      Finset.univ.image f := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hodd
      have hlt : (i - u).val < 2 * k + 1 := (i - u).isLt
      refine ⟨⟨(i - u).val / 2, by omega⟩, ?_⟩
      dsimp only [f]
      have hval : (⟨2 * ((i - u).val / 2) + 1, by omega⟩ : Fin (2 * k + 1)) = i - u := by
        apply Fin.ext; dsimp; omega
      rw [hval]
      abel
    · rintro ⟨t, rfl⟩
      have hsub : f t - u = ⟨2 * t.val + 1, by omega⟩ := by dsimp only [f]; abel
      rw [hsub]
      dsimp
      omega
  rw [heq, Finset.card_image_of_injective _ hfinj, Finset.card_fin]

lemma nearHit_unique_miss {k : ℕ} (u w : Fin (2 * k + 1))
    (hw : (w - u).val % 2 ≠ 1) (hw1 : ((w - 1) - u).val % 2 ≠ 1) : w = u := by
  by_contra hne
  have hsub_ne : (w - u).val ≠ 0 := fun h0 => hne (sub_eq_zero.mp (Fin.ext h0))
  have h1 : (w - 1) - u = (w - u) - 1 := by abel
  rw [h1, val_sub_one_of_ne_zero (w - u) hsub_ne] at hw1
  omega

lemma nearHit_union_card_ge {k : ℕ} (hk : 1 ≤ k) (u v : Fin (2 * k + 1)) (huv : u ≠ v) :
    k + 1 ≤ (Finset.univ.filter fun i : Fin (2 * k + 1) =>
      (i - u).val % 2 = 1 ∨ (i - v).val % 2 = 1).card := by
  let Su := Finset.univ.filter fun i : Fin (2 * k + 1) => (i - u).val % 2 = 1
  let Sv := Finset.univ.filter fun i : Fin (2 * k + 1) => (i - v).val % 2 = 1
  have hunion : (Finset.univ.filter fun i : Fin (2 * k + 1) =>
      (i - u).val % 2 = 1 ∨ (i - v).val % 2 = 1) = Su ∪ Sv := by
    ext i; simp [Su, Sv]
  rw [hunion]
  have hne : Su ≠ Sv := by
    intro heq
    have hu1 : u ∉ Su := by simp [Su]
    have hu2 : u - 1 ∉ Su := by
      simp only [Su, Finset.mem_filter, Finset.mem_univ, true_and]
      have hsub : (u - 1) - u = (0 : Fin (2 * k + 1)) - 1 := by abel
      rw [hsub, val_sub_one_of_zero (by omega)]
      omega
    rw [heq] at hu1 hu2
    simp only [Sv, Finset.mem_filter, Finset.mem_univ, true_and] at hu1 hu2
    exact huv (nearHit_unique_miss v u hu1 hu2)
  have hnot : ¬ Sv ⊆ Su := by
    intro hsub
    exact hne (Finset.eq_of_subset_of_card_le hsub (by rw [nearHit_card u, nearHit_card v])).symm
  obtain ⟨x, hxSv, hxSu⟩ := Finset.not_subset.mp hnot
  have hsub_ins : insert x Su ⊆ Su ∪ Sv := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hySu
    · exact Finset.mem_union_right _ hxSv
    · exact Finset.mem_union_left _ hySu
  calc k + 1 = Su.card + 1 := by rw [nearHit_card u]
    _ = (insert x Su).card := (Finset.card_insert_of_notMem hxSu).symm
    _ ≤ (Su ∪ Sv).card := Finset.card_le_card hsub_ins

lemma nearHit_adj_covers {k : ℕ} (i t : Fin (2 * k + 1)) (ht : t ≠ i) :
    (t - i).val % 2 = 1 ∨ (t - (i + 1)).val % 2 = 1 := by
  have hsub_ne : (t - i).val ≠ 0 := fun h0 => ht (sub_eq_zero.mp (Fin.ext h0))
  have h1 : t - (i + 1) = (t - i) - 1 := by abel
  rw [h1, val_sub_one_of_ne_zero (t - i) hsub_ne]
  omega

theorem proof :
    OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1_H2_R1_H2_R1_H1_R1_H4_R1.H3 := by
  classical
  intro V _ _ G _ hcub hperm
  obtain ⟨k, e1, e2, π, hk, hdisj, hcover, hadj⟩ := hperm
  have hdisj_pt : ∀ i j : Fin (2 * k + 1), e1 i ≠ e2 j := by
    intro i j h
    exact (Finset.disjoint_left.mp hdisj) (Finset.mem_image_of_mem e1 (Finset.mem_univ i))
      (h ▸ Finset.mem_image_of_mem e2 (Finset.mem_univ j))
  have hnb1 : ∀ i : Fin (2 * k + 1),
      G.neighborFinset (e1 i) = {e1 (i + 1), e1 (i - 1), e2 (π i)} := by
    intro i
    apply (Finset.eq_of_subset_of_card_le _ _).symm
    · intro w hw
      rw [G.mem_neighborFinset]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · exact (hadj i).1
      · have h := (hadj (i - 1)).1
        have heq : (i - 1) + 1 = i := by abel
        rw [heq] at h
        exact h.symm
      · exact (hadj i).2.2
    · rw [G.card_neighborFinset_eq_degree, hcub (e1 i)]
      have h12 : e1 (i + 1) ≠ e1 (i - 1) := fun h => add_one_ne_sub_one hk i (e1.injective h)
      have h13 : e1 (i + 1) ≠ e2 (π i) := hdisj_pt _ _
      have h23 : e1 (i - 1) ≠ e2 (π i) := hdisj_pt _ _
      rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
        Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
  have hnb2 : ∀ j : Fin (2 * k + 1),
      G.neighborFinset (e2 j) = {e2 (j + 1), e2 (j - 1), e1 (π.symm j)} := by
    intro j
    apply (Finset.eq_of_subset_of_card_le _ _).symm
    · intro w hw
      rw [G.mem_neighborFinset]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · exact (hadj j).2.1
      · have h := (hadj (j - 1)).2.1
        have heq : (j - 1) + 1 = j := by abel
        rw [heq] at h
        exact h.symm
      · have h := (hadj (π.symm j)).2.2
        simpa using h.symm
    · rw [G.card_neighborFinset_eq_degree, hcub (e2 j)]
      have h12 : e2 (j + 1) ≠ e2 (j - 1) := fun h => add_one_ne_sub_one hk j (e2.injective h)
      have h13 : e2 (j + 1) ≠ e1 (π.symm j) := (hdisj_pt _ _).symm
      have h23 : e2 (j - 1) ≠ e1 (π.symm j) := (hdisj_pt _ _).symm
      rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
        Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
  let M0 : G.Subgraph :=
    { verts := Set.univ
      Adj v w := (∃ i, v = e1 i ∧ w = e2 (π i)) ∨ (∃ i, w = e1 i ∧ v = e2 (π i))
      adj_sub := by
        rintro v w (⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩)
        · exact (hadj i).2.2
        · exact (hadj i).2.2.symm
      edge_vert _ := Set.mem_univ _
      symm := ⟨fun _ _ h => h.symm⟩ }
  have hM0 : M0.IsPerfectMatching := by
    rw [Subgraph.isPerfectMatching_iff]
    intro v
    rcases hcover v with hv | hv
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
      refine ⟨e2 (π i), Or.inl ⟨i, rfl, rfl⟩, ?_⟩
      rintro w (⟨i', hi', rfl⟩ | ⟨i', _, hcontr⟩)
      · rw [e1.injective hi']
      · exact False.elim (hdisj_pt i (π i') hcontr)
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
      refine ⟨e1 (π.symm j), Or.inr ⟨π.symm j, rfl, by simp⟩, ?_⟩
      rintro w (⟨i', hcontr, _⟩ | ⟨i', rfl, hj'⟩)
      · exact False.elim (hdisj_pt i' j hcontr.symm)
      · have : i' = π.symm j := by
          apply π.injective
          simpa using (e2.injective hj').symm
        rw [this]
  let M (u : Fin (2 * k + 1)) : G.Subgraph :=
    { verts := Set.univ
      Adj v w :=
        (v = e1 u ∧ w = e2 (π u)) ∨ (v = e2 (π u) ∧ w = e1 u) ∨
        (∃ a b, v = e1 a ∧ w = e1 b ∧ nearRel u a b) ∨
        (∃ a b, v = e2 a ∧ w = e2 b ∧ nearRel (π u) a b)
      adj_sub := by
        rintro v w (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨a, b, rfl, rfl, hr⟩ | ⟨a, b, rfl, rfl, hr⟩)
        · exact (hadj u).2.2
        · exact (hadj u).2.2.symm
        · rcases hr with ⟨_, rfl⟩ | ⟨_, rfl⟩
          · exact (hadj a).1
          · exact (hadj b).1.symm
        · rcases hr with ⟨_, rfl⟩ | ⟨_, rfl⟩
          · exact (hadj a).2.1
          · exact (hadj b).2.1.symm
      edge_vert _ := Set.mem_univ _
      symm := ⟨by
        rintro v w (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨a, b, rfl, rfl, hr⟩ | ⟨a, b, rfl, rfl, hr⟩)
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr (Or.inr (Or.inl ⟨b, a, rfl, rfl, hr.symm⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨b, a, rfl, rfl, hr.symm⟩))⟩ }
  have hM : ∀ u, (M u).IsPerfectMatching := by
    intro u
    rw [Subgraph.isPerfectMatching_iff]
    intro v
    rcases hcover v with hv | hv
    · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hv
      by_cases hau : a = u
      · subst hau
        refine ⟨e2 (π a), Or.inl ⟨rfl, rfl⟩, ?_⟩
        rintro w (⟨_, rfl⟩ | ⟨h1, _⟩ | ⟨a', b', ha', rfl, hr⟩ | ⟨a', _, h1, _⟩)
        · rfl
        · exact False.elim (hdisj_pt a (π a) h1)
        · rcases e1.injective ha' with rfl
          exact False.elim (nearRel_not_left hk a b' hr)
        · exact False.elim (hdisj_pt a a' h1)
      · obtain ⟨b, hrb, huniq⟩ := nearRel_existsUnique u a hau
        refine ⟨e1 b, Or.inr (Or.inr (Or.inl ⟨a, b, rfl, rfl, hrb⟩)), ?_⟩
        rintro w (⟨h1, _⟩ | ⟨h1, _⟩ | ⟨a', b', ha', rfl, hr⟩ | ⟨a', _, h1, _⟩)
        · exact False.elim (hau (e1.injective h1))
        · exact False.elim (hdisj_pt a (π u) h1)
        · rw [← e1.injective ha'] at hr
          rw [huniq b' hr]
        · exact False.elim (hdisj_pt a a' h1)
    · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hv
      by_cases hau : a = π u
      · subst hau
        refine ⟨e1 u, Or.inr (Or.inl ⟨rfl, rfl⟩), ?_⟩
        rintro w (⟨h1, _⟩ | ⟨_, rfl⟩ | ⟨a', _, h1, _⟩ | ⟨a', b', ha', rfl, hr⟩)
        · exact False.elim (hdisj_pt u (π u) h1.symm)
        · rfl
        · exact False.elim (hdisj_pt a' (π u) h1.symm)
        · rcases e2.injective ha' with rfl
          exact False.elim (nearRel_not_left hk (π u) b' hr)
      · obtain ⟨b, hrb, huniq⟩ := nearRel_existsUnique (π u) a hau
        refine ⟨e2 b, Or.inr (Or.inr (Or.inr ⟨a, b, rfl, rfl, hrb⟩)), ?_⟩
        rintro w (⟨h1, _⟩ | ⟨h1, _⟩ | ⟨a', _, h1, _⟩ | ⟨a', b', ha', rfl, hr⟩)
        · exact False.elim (hdisj_pt u a h1.symm)
        · exact False.elim (hau (e2.injective h1))
        · exact False.elim (hdisj_pt a' a h1.symm)
        · rw [← e2.injective ha'] at hr
          rw [huniq b' hr]
  let A : Finset (Fin (2 * k + 1) × Fin (2 * k + 1)) :=
    Finset.univ.filter fun p =>
      (p.1 - π.symm p.2).val % 2 = 1 ∨ (p.1 - π.symm (p.2 + 1)).val % 2 = 1
  let B : Finset (Fin (2 * k + 1) × Fin (2 * k + 1)) :=
    Finset.univ.filter fun p =>
      (p.2 - π p.1).val % 2 = 1 ∨ (p.2 - π (p.1 + 1)).val % 2 = 1
  have h1ne : ∀ x : Fin (2 * k + 1), x ≠ x + 1 := by
    intro x h
    have h0 : (1 : Fin (2 * k + 1)) = 0 := by
      have : (x + 1) - x = 0 := sub_eq_zero.mpr h.symm
      calc (1 : Fin (2 * k + 1)) = (x + 1) - x := by abel
        _ = 0 := this
    have hv := congrArg Fin.val h0
    change 1 % (2 * k + 1) = 0 at hv
    rw [Nat.mod_eq_of_lt (by omega)] at hv
    omega
  have hAcard : (2 * k + 1) * (k + 1) ≤ A.card := by
    have hsum : A.card = ∑ j : Fin (2 * k + 1),
        (Finset.univ.filter fun i : Fin (2 * k + 1) =>
          (i - π.symm j).val % 2 = 1 ∨ (i - π.symm (j + 1)).val % 2 = 1).card := by
      simp only [A, Finset.card_filter, Fintype.sum_prod_type_right]
    rw [hsum]
    calc (2 * k + 1) * (k + 1) = ∑ _j : Fin (2 * k + 1), (k + 1) := by simp
      _ ≤ _ := Finset.sum_le_sum fun j _ =>
          nearHit_union_card_ge hk (π.symm j) (π.symm (j + 1)) (fun h => h1ne j (π.symm.injective h))
  have hBcard : (2 * k + 1) * (k + 1) ≤ B.card := by
    have hsum : B.card = ∑ i : Fin (2 * k + 1),
        (Finset.univ.filter fun j : Fin (2 * k + 1) =>
          (j - π i).val % 2 = 1 ∨ (j - π (i + 1)).val % 2 = 1).card := by
      simp only [B, Finset.card_filter, Fintype.sum_prod_type]
    rw [hsum]
    calc (2 * k + 1) * (k + 1) = ∑ _i : Fin (2 * k + 1), (k + 1) := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ =>
          nearHit_union_card_ge hk (π i) (π (i + 1)) (fun h => h1ne i (π.injective h))
  have hUcard : (A ∪ B).card ≤ (2 * k + 1) * (2 * k + 1) := by
    calc (A ∪ B).card ≤ Fintype.card (Fin (2 * k + 1) × Fin (2 * k + 1)) := Finset.card_le_univ _
      _ = (2 * k + 1) * (2 * k + 1) := by simp
  have hABpos : 0 < (A ∩ B).card := by
    have hinc := Finset.card_union_add_card_inter A B
    nlinarith
  obtain ⟨⟨i0, j0⟩, hmem⟩ := Finset.card_pos.mp hABpos
  have hmemA := (Finset.mem_filter.mp (Finset.mem_inter.mp hmem).1).2
  have hmemB := (Finset.mem_filter.mp (Finset.mem_inter.mp hmem).2).2
  let fam : Fin 5 → G.Subgraph
    | 0 => M0
    | 1 => M i0
    | 2 => M (i0 + 1)
    | 3 => M (π.symm j0)
    | _ => M (π.symm (j0 + 1))
  refine ⟨fam, ?_, ?_⟩
  · intro idx
    fin_cases idx
    · exact hM0
    · exact hM i0
    · exact hM (i0 + 1)
    · exact hM (π.symm j0)
    · exact hM (π.symm (j0 + 1))
  · intro e
    induction e using Sym2.inductionOn with
    | _ v w =>
      intro hvw
      have hvw' : G.Adj v w := G.mem_edgeSet.mp hvw
      rcases hcover v with hv | hv
      · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hv
        have hw : w ∈ G.neighborFinset (e1 t) := (G.mem_neighborFinset _ _).mpr hvw'
        rw [hnb1 t] at hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl
        · by_cases hti : t = i0
          · subst hti
            rcases hmemA with h3 | h4
            · exact ⟨3, Subgraph.mem_edgeSet.2 (Or.inr (Or.inr (Or.inl ⟨t, t + 1, rfl, rfl, Or.inl ⟨h3, rfl⟩⟩)))⟩
            · exact ⟨4, Subgraph.mem_edgeSet.2 (Or.inr (Or.inr (Or.inl ⟨t, t + 1, rfl, rfl, Or.inl ⟨h4, rfl⟩⟩)))⟩
          · rcases nearHit_adj_covers i0 t hti with h1 | h2
            · exact ⟨1, Subgraph.mem_edgeSet.2 (Or.inr (Or.inr (Or.inl ⟨t, t + 1, rfl, rfl, Or.inl ⟨h1, rfl⟩⟩)))⟩
            · exact ⟨2, Subgraph.mem_edgeSet.2 (Or.inr (Or.inr (Or.inl ⟨t, t + 1, rfl, rfl, Or.inl ⟨h2, rfl⟩⟩)))⟩
        · obtain ⟨s, rfl⟩ : ∃ s, s + 1 = t := ⟨t - 1, by abel⟩
          have hs1 : s + 1 - 1 = s := by abel
          rw [hs1]
          by_cases hsi : s = i0
          · subst hsi
            rcases hmemA with h3 | h4
            · exact ⟨3, Subgraph.mem_edgeSet.2 (Or.inr (Or.inr (Or.inl ⟨s + 1, s, rfl, rfl, Or.inr ⟨h3, rfl⟩⟩)))⟩
            · exact ⟨4, Subgraph.mem_edgeSet.2 (Or.inr (Or.inr (Or.inl ⟨s + 1, s, rfl, rfl, Or.inr ⟨h4, rfl⟩⟩)))⟩
          · rcases nearHit_adj_covers i0 s hsi with h1 | h2
            · exact ⟨1, Subgraph.mem_edgeSet.2 (Or.inr (Or.inr (Or.inl ⟨s + 1, s, rfl, rfl, Or.inr ⟨h1, rfl⟩⟩)))⟩
            · exact ⟨2, Subgraph.mem_edgeSet.2 (Or.inr (Or.inr (Or.inl ⟨s + 1, s, rfl, rfl, Or.inr ⟨h2, rfl⟩⟩)))⟩
        · exact ⟨0, Subgraph.mem_edgeSet.2 (Or.inl ⟨t, rfl, rfl⟩)⟩
      · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hv
        have hw : w ∈ G.neighborFinset (e2 t) := (G.mem_neighborFinset _ _).mpr hvw'
        rw [hnb2 t] at hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl
        · by_cases htj : t = j0
          · subst htj
            rcases hmemB with h1 | h2
            · exact ⟨1, Subgraph.mem_edgeSet.2 (Or.inr (Or.inr (Or.inr ⟨t, t + 1, rfl, rfl, Or.inl ⟨h1, rfl⟩⟩)))⟩
            · exact ⟨2, Subgraph.mem_edgeSet.2 (Or.inr (Or.inr (Or.inr ⟨t, t + 1, rfl, rfl, Or.inl ⟨h2, rfl⟩⟩)))⟩
          · rcases nearHit_adj_covers j0 t htj with h3 | h4
            · exact ⟨3, Subgraph.mem_edgeSet.2 (Or.inr (Or.inr (Or.inr ⟨t, t + 1, rfl, rfl, Or.inl ⟨by simpa using h3, rfl⟩⟩)))⟩
            · exact ⟨4, Subgraph.mem_edgeSet.2 (Or.inr (Or.inr (Or.inr ⟨t, t + 1, rfl, rfl, Or.inl ⟨by simpa using h4, rfl⟩⟩)))⟩
        · obtain ⟨s, rfl⟩ : ∃ s, s + 1 = t := ⟨t - 1, by abel⟩
          have hs1 : s + 1 - 1 = s := by abel
          rw [hs1]
          by_cases hsj : s = j0
          · subst hsj
            rcases hmemB with h1 | h2
            · exact ⟨1, Subgraph.mem_edgeSet.2 (Or.inr (Or.inr (Or.inr ⟨s + 1, s, rfl, rfl, Or.inr ⟨h1, rfl⟩⟩)))⟩
            · exact ⟨2, Subgraph.mem_edgeSet.2 (Or.inr (Or.inr (Or.inr ⟨s + 1, s, rfl, rfl, Or.inr ⟨h2, rfl⟩⟩)))⟩
          · rcases nearHit_adj_covers j0 s hsj with h3 | h4
            · exact ⟨3, Subgraph.mem_edgeSet.2 (Or.inr (Or.inr (Or.inr ⟨s + 1, s, rfl, rfl, Or.inr ⟨by simpa using h3, rfl⟩⟩)))⟩
            · exact ⟨4, Subgraph.mem_edgeSet.2 (Or.inr (Or.inr (Or.inr ⟨s + 1, s, rfl, rfl, Or.inr ⟨by simpa using h4, rfl⟩⟩)))⟩
        · exact ⟨0, Subgraph.mem_edgeSet.2 (Or.inr ⟨π.symm t, rfl, by simp⟩)⟩

end OMA.P_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3

theorem OMA.solution :
    OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1_H2_R1_H2_R1_H1_R1_H4_R1.H3 :=
  OMA.P_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3.proof
