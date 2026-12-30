import OMAReductions.R_g_dmn_metric_regularity_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @GusEllerm

namespace OMA.Proof_g_dmn_metric_regularity_R1_H2_R1_H2_R1_H2_R1_H1

open Finset

private def walkWeight {m : ℕ} (F : Fin m → Fin m → ℝ) : Fin m → List (Fin m) → ℝ
  | _, [] => 0
  | x, y :: ys => F x y + walkWeight F y ys

private def walkEnd {m : ℕ} : Fin m → List (Fin m) → Fin m
  | x, [] => x
  | _, y :: ys => walkEnd y ys

private lemma walkEnd_append {m : ℕ} (x : Fin m) (l₁ l₂ : List (Fin m)) :
    walkEnd x (l₁ ++ l₂) = walkEnd (walkEnd x l₁) l₂ := by
  induction l₁ generalizing x with
  | nil => rfl
  | cons y ys ih => exact ih y

private lemma walkWeight_append {m : ℕ} (F : Fin m → Fin m → ℝ) (x : Fin m)
    (l₁ l₂ : List (Fin m)) :
    walkWeight F x (l₁ ++ l₂) = walkWeight F x l₁ + walkWeight F (walkEnd x l₁) l₂ := by
  induction l₁ generalizing x with
  | nil => simp [walkWeight, walkEnd]
  | cons y ys ih =>
    simp only [List.cons_append, walkWeight, walkEnd, ih y, add_assoc]

private lemma walkEnd_ne_nil {m : ℕ} (x : Fin m) (l : List (Fin m)) (hl : l ≠ []) :
    walkEnd x l = l.getLast hl := by
  induction l generalizing x with
  | nil => exact (hl rfl).elim
  | cons y ys ih =>
    cases ys with
    | nil => rfl
    | cons z zs =>
      simp only [walkEnd, List.getLast_cons (List.cons_ne_nil z zs)]
      exact ih y (List.cons_ne_nil z zs)

private lemma walkWeight_eq_sum_fin {m : ℕ} (F : Fin m → Fin m → ℝ) (x : Fin m)
    (l : List (Fin m)) (hl : 0 < l.length) :
    walkWeight F x l =
      F x (l[0]'hl) +
        ∑ i : Fin (l.length - 1),
          F (l[i.1]'(by omega)) (l[i.1 + 1]'(by omega)) := by
  induction l generalizing x with
  | nil => simp at hl
  | cons y ys ih =>
    cases ys with
    | nil => simp [walkWeight]
    | cons z zs =>
      have hys : 0 < (z :: zs).length := by simp
      have hrec := ih y hys
      simp only [walkWeight, List.getElem_cons_zero] at hrec ⊢
      rw [hrec]
      have hsum : (∑ i : Fin ((y :: z :: zs).length - 1),
            F ((y :: z :: zs)[i.1]'(by omega)) ((y :: z :: zs)[i.1 + 1]'(by omega))) =
          F y z + ∑ i : Fin ((z :: zs).length - 1),
            F ((z :: zs)[i.1]'(by omega)) ((z :: zs)[i.1 + 1]'(by omega)) := by
        change (∑ i : Fin (zs.length + 1),
            F ((y :: z :: zs)[i.1]'(by simp)) ((y :: z :: zs)[i.1 + 1]'(by simp; omega))) =
          F y z + ∑ i : Fin zs.length,
            F ((z :: zs)[i.1]'(by simp)) ((z :: zs)[i.1 + 1]'(by simp))
        rw [Fin.sum_univ_succ]
        simp
      linarith

private lemma closed_nodup_nonpos {m : ℕ} (F : Fin m → Fin m → ℝ)
    (hdiag : ∀ i, F i i = 0)
    (hperm : ∀ σ : Equiv.Perm (Fin m), (∑ i, F i (σ i)) ≤ 0)
    (x : Fin m) (l : List (Fin m)) (hnd : l.Nodup) (hend : walkEnd x l = x) :
    walkWeight F x l ≤ 0 := by
  cases l with
  | nil => simp [walkWeight]
  | cons y ys =>
    let L := y :: ys
    have hL_ne : L ≠ [] := List.cons_ne_nil y ys
    have hL_pos : 0 < L.length := by simp [L]
    have hlast : L[L.length - 1]'(by omega) = x := by
      have h1 := walkEnd_ne_nil x L hL_ne
      rw [hend] at h1
      rw [← List.getLast_eq_getElem hL_ne]
      exact h1.symm
    let σ : Equiv.Perm (Fin m) :=
      { toFun := fun z =>
          if hz : z ∈ L then L[(L.idxOf z + 1) % L.length]'(Nat.mod_lt _ hL_pos) else z
        invFun := fun z =>
          if hz : z ∈ L then L[(L.idxOf z + L.length - 1) % L.length]'(Nat.mod_lt _ hL_pos) else z
        left_inv := fun z => by
          by_cases hz : z ∈ L
          · have hlt : L.idxOf z < L.length := List.idxOf_lt_length_iff.mpr hz
            have hmem : L[(L.idxOf z + 1) % L.length]'(Nat.mod_lt _ hL_pos) ∈ L :=
              List.getElem_mem _
            have hidx1 : L.idxOf (L[(L.idxOf z + 1) % L.length]'(Nat.mod_lt _ hL_pos)) =
                (L.idxOf z + 1) % L.length := List.Nodup.idxOf_getElem hnd _ (Nat.mod_lt _ hL_pos)
            have hmod : ((L.idxOf z + 1) % L.length + L.length - 1) % L.length = L.idxOf z := by
              by_cases h1 : L.idxOf z + 1 < L.length
              · rw [Nat.mod_eq_of_lt h1]
                have : L.idxOf z + 1 + L.length - 1 = L.idxOf z + L.length := by omega
                rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
              · have heq : L.idxOf z + 1 = L.length := by omega
                rw [heq, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]
                omega
            simp only [hz, ↓reduceDIte, hmem, hidx1, hmod, List.getElem_idxOf]
          · simp [hz]
        right_inv := fun z => by
          by_cases hz : z ∈ L
          · have hlt : L.idxOf z < L.length := List.idxOf_lt_length_iff.mpr hz
            have hmem : L[(L.idxOf z + L.length - 1) % L.length]'(Nat.mod_lt _ hL_pos) ∈ L :=
              List.getElem_mem _
            have hidx1 : L.idxOf (L[(L.idxOf z + L.length - 1) % L.length]'(Nat.mod_lt _ hL_pos)) =
                (L.idxOf z + L.length - 1) % L.length := List.Nodup.idxOf_getElem hnd _ (Nat.mod_lt _ hL_pos)
            have hmod : ((L.idxOf z + L.length - 1) % L.length + 1) % L.length = L.idxOf z := by
              by_cases h0 : L.idxOf z = 0
              · have hinner : (0 + L.length - 1) % L.length = L.length - 1 := by
                  rw [zero_add]; exact Nat.mod_eq_of_lt (by omega)
                rw [h0, hinner, show L.length - 1 + 1 = L.length by omega, Nat.mod_self]
              · have hinner : (L.idxOf z + L.length - 1) % L.length = L.idxOf z - 1 := by
                  rw [show L.idxOf z + L.length - 1 = (L.idxOf z - 1) + L.length by omega,
                    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                rw [hinner, show L.idxOf z - 1 + 1 = L.idxOf z by omega, Nat.mod_eq_of_lt hlt]
            simp only [hz, ↓reduceDIte, hmem, hidx1, hmod, List.getElem_idxOf]
          · simp [hz] }
    have hsum_eq : (∑ i : Fin m, F i (σ i)) = walkWeight F x L := by
      have hzero : ∀ i ∈ (univ : Finset (Fin m)), i ∉ L.toFinset → F i (σ i) = 0 := by
        intro i _ hi
        have hni : i ∉ L := by simpa using hi
        simp [σ, hni, hdiag]
      rw [← Finset.sum_subset (Finset.subset_univ L.toFinset) hzero]
      have hset : L.toFinset = (univ : Finset (Fin L.length)).image (fun r : Fin L.length => L[r.1]) := by
        ext z
        simp only [List.mem_toFinset, mem_image, mem_univ, true_and]
        constructor
        · intro hz
          exact ⟨⟨L.idxOf z, List.idxOf_lt_length_iff.mpr hz⟩, List.getElem_idxOf _⟩
        · rintro ⟨r, rfl⟩
          exact List.getElem_mem _
      have hinj : Function.Injective (fun r : Fin L.length => L[r.1]) := by
        intro r₁ r₂ h
        have := (List.Nodup.getElem_inj_iff hnd).mp h
        exact Fin.ext this
      rw [hset, Finset.sum_image (fun _ _ _ _ h => hinj h)]
      have hstep : ∀ r : Fin L.length,
          F (L[r.1]) (σ (L[r.1])) = F (L[r.1]) (L[(r.1 + 1) % L.length]'(Nat.mod_lt _ hL_pos)) := by
        intro r
        have hmem : L[r.1] ∈ L := List.getElem_mem _
        have hidx : L.idxOf (L[r.1]) = r.1 := List.Nodup.idxOf_getElem hnd r.1 r.2
        simp only [σ, Equiv.coe_fn_mk, hmem, ↓reduceDIte, hidx]
      simp_rw [hstep]
      rw [walkWeight_eq_sum_fin F x L hL_pos]
      -- Split Fin L.length sum into last index (L.length - 1) and indices < L.length - 1
      let lastIdx : Fin L.length := ⟨L.length - 1, by omega⟩
      rw [← Finset.add_sum_erase _ _ (mem_univ lastIdx)]
      have hlast_term : F (L[lastIdx.1]) (L[(lastIdx.1 + 1) % L.length]'(Nat.mod_lt _ hL_pos)) =
          F x (L[0]'hL_pos) := by
        have hmod : (lastIdx.1 + 1) % L.length = 0 := by
          dsimp [lastIdx]
          have : L.length - 1 + 1 = L.length := by omega
          rw [this, Nat.mod_self]
        simp only [hmod]
        dsimp only [lastIdx]
        rw [hlast]
      rw [hlast_term]
      congr 1
      let emb : Fin (L.length - 1) → Fin L.length := fun r => ⟨r.1, by omega⟩
      have hemb_inj : Function.Injective emb := fun a b h => Fin.ext (by simpa [emb] using congrArg Fin.val h)
      have herase : univ.erase lastIdx = (univ : Finset (Fin (L.length - 1))).image emb := by
        ext r
        simp only [mem_erase, mem_univ, and_true, mem_image, true_and]
        constructor
        · intro hne
          have hlt : r.1 < L.length - 1 := by
            have : r.1 ≠ L.length - 1 := fun h => hne (Fin.ext h)
            omega
          exact ⟨⟨r.1, hlt⟩, Fin.ext rfl⟩
        · rintro ⟨s, rfl⟩ h
          have : s.1 = L.length - 1 := congrArg Fin.val h
          omega
      rw [herase, Finset.sum_image (fun _ _ _ _ h => hemb_inj h)]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hmod : (r.1 + 1) % L.length = r.1 + 1 := Nat.mod_eq_of_lt (by omega)
      simp only [emb, hmod]
    rw [← hsum_eq]
    exact hperm σ

private lemma closed_walk_nonpos {m : ℕ} (F : Fin m → Fin m → ℝ)
    (hdiag : ∀ i, F i i = 0)
    (hperm : ∀ σ : Equiv.Perm (Fin m), (∑ i, F i (σ i)) ≤ 0) :
    ∀ k : ℕ, ∀ (x : Fin m) (l : List (Fin m)),
      l.length = k → walkEnd x l = x → walkWeight F x l ≤ 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro x l hlen hend
    by_cases hnd : l.Nodup
    · exact closed_nodup_nonpos F hdiag hperm x l hnd hend
    · have hex : ∃ (p q : ℕ) (hp : p < l.length) (hq : q < l.length), p < q ∧ l[p] = l[q] := by
        simp only [List.nodup_iff_injective_getElem, Function.Injective, not_forall] at hnd
        obtain ⟨⟨p, hp⟩, ⟨q, hq⟩, heq, hne⟩ := hnd
        have hpq : p ≠ q := fun h => hne (Fin.ext h)
        rcases lt_or_gt_of_ne hpq with hlt | hgt
        · exact ⟨p, q, hp, hq, hlt, heq⟩
        · exact ⟨q, p, hq, hp, hgt, heq.symm⟩
      obtain ⟨p, q, hp, hq, hpq, heq⟩ := hex
      let l₁ := l.take (p + 1)
      let l₂ := (l.drop (p + 1)).take (q - p)
      let l₃ := l.drop (q + 1)
      have hdecomp : l = l₁ ++ (l₂ ++ l₃) := by
        have h1 : l = l.take (p + 1) ++ l.drop (p + 1) := (List.take_append_drop (p + 1) l).symm
        have h2 : l.drop (p + 1) = l₂ ++ l₃ := by
          have htd := (List.take_append_drop (q - p) (l.drop (p + 1))).symm
          rw [List.drop_drop, show p + 1 + (q - p) = q + 1 by omega] at htd
          exact htd
        rw [h1, h2]
      have hl₁_len : l₁.length = p + 1 := by simp [l₁]; omega
      have hl₂_len : l₂.length = q - p := by simp [l₂]; omega
      have hl₃_len : l₃.length = l.length - (q + 1) := by simp [l₃]
      have hl₁_ne : l₁ ≠ [] := by
        intro h; have h0 : l₁.length = 0 := by rw [h]; rfl
        omega
      have hl₂_ne : l₂ ≠ [] := by
        intro h; have h0 : l₂.length = 0 := by rw [h]; rfl
        omega
      have hend1 : walkEnd x l₁ = l[p] := by
        rw [walkEnd_ne_nil x l₁ hl₁_ne, List.getLast_eq_getElem hl₁_ne]
        simp [l₁, hl₁_len]
      have hend2 : walkEnd (l[p]) l₂ = l[p] := by
        rw [walkEnd_ne_nil _ l₂ hl₂_ne, List.getLast_eq_getElem hl₂_ne]
        simp only [l₂, hl₂_len, List.getElem_take, List.getElem_drop]
        have hidx : p + 1 + (q - p - 1) = q := by omega
        simp only [hidx]
        exact heq.symm
      have hend13 : walkEnd x (l₁ ++ l₃) = x := by
        rw [walkEnd_append, hend1]
        have htot : walkEnd x l = walkEnd (l[p]) l₃ := by
          have h1 := congrArg (walkEnd x) hdecomp
          rw [h1, walkEnd_append, walkEnd_append, hend1, hend2]
        rw [← htot, hend]
      have hwt : walkWeight F x l = walkWeight F x (l₁ ++ l₃) + walkWeight F (l[p]) l₂ := by
        have hwt_l : walkWeight F x l = walkWeight F x (l₁ ++ (l₂ ++ l₃)) :=
          congrArg (walkWeight F x) hdecomp
        rw [hwt_l, walkWeight_append, walkWeight_append, walkWeight_append, hend1, hend2]
        ring
      have h2_le : walkWeight F (l[p]) l₂ ≤ 0 :=
        ih l₂.length (by omega) (l[p]) l₂ rfl hend2
      have h13_le : walkWeight F x (l₁ ++ l₃) ≤ 0 :=
        ih (l₁ ++ l₃).length (by simp [hl₁_len, hl₃_len]; omega) x (l₁ ++ l₃) rfl hend13
      linarith

private lemma exists_short_walk_ge {m : ℕ} (F : Fin m → Fin m → ℝ)
    (hdiag : ∀ i, F i i = 0)
    (hperm : ∀ σ : Equiv.Perm (Fin m), (∑ i, F i (σ i)) ≤ 0) :
    ∀ k : ℕ, ∀ (x : Fin m) (l : List (Fin m)), l.length = k →
      ∃ l' : List (Fin m), l'.length < m ∧ walkEnd x l' = walkEnd x l ∧
        walkWeight F x l ≤ walkWeight F x l' := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro x l hlen
    by_cases hlt : l.length < m
    · exact ⟨l, hlt, rfl, le_refl _⟩
    · have hm_le : m ≤ l.length := by omega
      let L : List (Fin m) := x :: l
      have hL_len : Fintype.card (Fin m) < L.length := by simp [L]; omega
      have hnot_nd : ¬ L.Nodup := by
        intro hnd
        have hle := List.Nodup.length_le_card hnd
        omega
      have hex : ∃ (p q : ℕ) (hp : p < L.length) (hq : q < L.length), p < q ∧ L[p] = L[q] := by
        simp only [List.nodup_iff_injective_getElem, Function.Injective, not_forall] at hnot_nd
        obtain ⟨⟨p, hp⟩, ⟨q, hq⟩, heq, hne⟩ := hnot_nd
        have hpq : p ≠ q := fun h => hne (Fin.ext h)
        rcases lt_or_gt_of_ne hpq with h1 | h2
        · exact ⟨p, q, hp, hq, h1, heq⟩
        · exact ⟨q, p, hq, hp, h2, heq.symm⟩
      obtain ⟨p, q, hp, hq, hpq, heq⟩ := hex
      -- In l = L.tail: prefix l₁ = l.take p (ends at L[p]), cycle l₂ = (l.drop p).take (q - p) (ends at L[q] = L[p]), suffix l₃ = l.drop q
      let l₁ := l.take p
      let l₂ := (l.drop p).take (q - p)
      let l₃ := l.drop q
      have hdecomp : l = l₁ ++ (l₂ ++ l₃) := by
        have h1 : l = l.take p ++ l.drop p := (List.take_append_drop p l).symm
        have h2 : l.drop p = l₂ ++ l₃ := by
          have htd := (List.take_append_drop (q - p) (l.drop p)).symm
          rw [List.drop_drop, show p + (q - p) = q by omega] at htd
          exact htd
        rw [h1, h2]
      have hl₁_len : l₁.length = p := by simp [l₁]; simp [L] at hq; omega
      have hl₂_len : l₂.length = q - p := by simp [l₂]; simp [L] at hq; omega
      have hl₃_len : l₃.length = l.length - q := by simp [l₃]
      have hl₂_ne : l₂ ≠ [] := by
        intro h; have h0 : l₂.length = 0 := by rw [h]; rfl
        omega
      have hend1 : walkEnd x l₁ = L[p] := by
        cases p with
        | zero => simp [l₁, walkEnd, L]
        | succ p' =>
          have hl₁_ne : l₁ ≠ [] := by
            intro h; have h0 : l₁.length = 0 := by rw [h]; rfl
            omega
          rw [walkEnd_ne_nil x l₁ hl₁_ne, List.getLast_eq_getElem hl₁_ne]
          simp [l₁, hl₁_len, L]
      have hend2 : walkEnd (L[p]) l₂ = L[p] := by
        rw [walkEnd_ne_nil _ l₂ hl₂_ne, List.getLast_eq_getElem hl₂_ne]
        simp only [l₂, hl₂_len, List.getElem_take, List.getElem_drop]
        have hq_pos : 0 < q := by omega
        have hidx : p + (q - p - 1) = q - 1 := by omega
        simp only [hidx]
        have hLq : L[q] = l[q - 1]'(by simp [L] at hq; omega) := by
          cases q with
          | zero => omega
          | succ q' => simp [L]
        rw [← hLq, heq]
      have hend13 : walkEnd x (l₁ ++ l₃) = walkEnd x l := by
        rw [hdecomp, walkEnd_append, walkEnd_append, walkEnd_append, hend1, hend2]
      have hwt : walkWeight F x l = walkWeight F x (l₁ ++ l₃) + walkWeight F (L[p]) l₂ := by
        rw [hdecomp, walkWeight_append, walkWeight_append, walkWeight_append, hend1, hend2]
        ring
      have hcyc : walkWeight F (L[p]) l₂ ≤ 0 :=
        closed_walk_nonpos F hdiag hperm l₂.length (L[p]) l₂ rfl hend2
      have hshorter : (l₁ ++ l₃).length < k := by
        simp [hl₁_len, hl₃_len]; simp [L] at hq; omega
      obtain ⟨l', hl'len, hl'end, hl'wt⟩ := ih (l₁ ++ l₃).length hshorter x (l₁ ++ l₃) rfl
      refine ⟨l', hl'len, hl'end.trans hend13, ?_⟩
      linarith

private noncomputable def dp {m : ℕ} (hm : 0 < m) (F : Fin m → Fin m → ℝ) : ℕ → Fin m → ℝ
  | 0, _ => 0
  | k + 1, j => max (dp hm F k j)
      ((univ : Finset (Fin m)).sup' ⟨⟨0, hm⟩, mem_univ _⟩ fun i => dp hm F k i + F i j)

private lemma dp_eq_walk {m : ℕ} (hm : 0 < m) (F : Fin m → Fin m → ℝ) :
    ∀ k : ℕ, ∀ j : Fin m,
      ∃ (x : Fin m) (l : List (Fin m)),
        l.length ≤ k ∧ walkEnd x l = j ∧ walkWeight F x l = dp hm F k j := by
  intro k
  induction k with
  | zero =>
    intro j
    exact ⟨j, [], le_refl 0, rfl, rfl⟩
  | succ k ih =>
    intro j
    dsimp only [dp]
    set S := (univ : Finset (Fin m)).sup' ⟨⟨0, hm⟩, mem_univ _⟩ fun i => dp hm F k i + F i j
    rcases le_total (dp hm F k j) S with hle | hle
    · rw [max_eq_right hle]
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hm⟩, mem_univ _⟩
        (fun i => dp hm F k i + F i j)
      obtain ⟨x, l, hlen, hend, hwt⟩ := ih i
      refine ⟨x, l ++ [j], by simp; omega, ?_, ?_⟩
      · rw [walkEnd_append, hend]; rfl
      · rw [walkWeight_append, hend, hwt]; simp only [walkWeight, add_zero, S, hi]
    · rw [max_eq_left hle]
      obtain ⟨x, l, hlen, hend, hwt⟩ := ih j
      exact ⟨x, l, by omega, hend, hwt⟩

private lemma walk_le_dp {m : ℕ} (hm : 0 < m) (F : Fin m → Fin m → ℝ) :
    ∀ k : ℕ, ∀ (x : Fin m) (l : List (Fin m)),
      l.length ≤ k → walkWeight F x l ≤ dp hm F k (walkEnd x l) := by
  intro k
  induction k with
  | zero =>
    intro x l hlen
    cases l with
    | nil => simp [walkWeight, dp]
    | cons _ _ => simp at hlen
  | succ k ih =>
    intro x l hlen
    cases l using List.reverseRecOn with
    | nil =>
      have h0 : (0 : ℝ) ≤ dp hm F k x := by
        simpa [walkWeight, walkEnd] using ih x [] (Nat.zero_le k)
      exact h0.trans (le_max_left _ _)
    | append_singleton l' y =>
      have hlen' : l'.length ≤ k := by simp at hlen; omega
      have hih := ih x l' hlen'
      rw [walkEnd_append, walkWeight_append]
      simp only [walkEnd, walkWeight, add_zero]
      have hsup : dp hm F k (walkEnd x l') + F (walkEnd x l') y ≤
          (univ : Finset (Fin m)).sup' ⟨⟨0, hm⟩, mem_univ _⟩ fun i => dp hm F k i + F i y :=
        Finset.le_sup' (f := fun i => dp hm F k i + F i y) (mem_univ (walkEnd x l'))
      exact (add_le_add_left hih _).trans (hsup.trans (le_max_right _ _))

lemma h1_core (m : ℕ) (a : Fin m) (F : Fin m → Fin m → ℝ)
    (hdiag : ∀ i, F i i = 0)
    (hperm : ∀ σ : Equiv.Perm (Fin m), (∑ i, F i (σ i)) ≤ 0) :
    ∃ u : Fin m → ℝ, u a = 0 ∧ ∀ i j, F i j ≤ u j - u i := by
  have hm : 0 < m := Fin.pos a
  let d := dp hm F (m - 1)
  have hstep : ∀ i j : Fin m, d i + F i j ≤ d j := by
    intro i j
    have hle_m : d i + F i j ≤ dp hm F m j := by
      have hm_eq : m = (m - 1) + 1 := by omega
      have hdp_eq : dp hm F m j = dp hm F ((m - 1) + 1) j :=
        congrArg (fun k => dp hm F k j) hm_eq
      rw [hdp_eq]
      dsimp only [dp]
      have hsup : d i + F i j ≤
          (univ : Finset (Fin m)).sup' ⟨⟨0, hm⟩, mem_univ _⟩ fun r => dp hm F (m - 1) r + F r j :=
        Finset.le_sup' (f := fun r => dp hm F (m - 1) r + F r j) (mem_univ i)
      exact hsup.trans (le_max_right _ _)
    obtain ⟨x, l, _, hend, hwt⟩ := dp_eq_walk hm F m j
    obtain ⟨l', hl'len, hl'end, hl'wt⟩ := exists_short_walk_ge F hdiag hperm l.length x l rfl
    have hle_prev : walkWeight F x l' ≤ d j := by
      have h := walk_le_dp hm F (m - 1) x l' (by omega)
      rwa [hl'end, hend] at h
    linarith
  refine ⟨fun j => d j - d a, sub_self _, fun i j => ?_⟩
  linarith [hstep i j]

end OMA.Proof_g_dmn_metric_regularity_R1_H2_R1_H2_R1_H2_R1_H1

theorem OMA.solution :
    OMA.R_g_dmn_metric_regularity_R1_H2_R1_H2_R1_H2_R1.H1 :=
  OMA.Proof_g_dmn_metric_regularity_R1_H2_R1_H2_R1_H2_R1_H1.h1_core
