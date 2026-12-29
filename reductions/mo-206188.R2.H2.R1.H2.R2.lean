import OMAReductions.R_mo_206188_R2_H2_R1
import Mathlib

-- Reduction mo-206188.R2.H2.R1.H2.R2
-- Credit: @kumagi
-- The whole-group overlap argument was suggested by @perturbedmuffin.
-- The faithful action test follows the R3 argument of @a458312 and @HamsaOmar-dev.
-- The supplement cover and cardinality argument adapt R1 by @ddanila.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-206188.R2.H2.R1.H2.R1.lean#L93-L191

/-!
# Counting lifts outside a distinguished maximal supplement

For two supplements M and L, the index of (M ∩ L)A is bounded above
by gcd([G:M],[G:L]). If both contain H, this index also divides [G:HA].
When the constraints force index one the slices meet in every lifting coset.
We debit these overlaps before applying the union bound.
-/

namespace OMA.R_mo_206188_R2_H2_R1_H2_R2

open Finset Subgroup
open scoped Classical

variable {G : Type} [Group G] [Finite G]

lemma ipos (K : Subgroup G) : 0 < K.index :=
  Nat.pos_of_ne_zero index_ne_zero_of_finite

lemma index_factor (K A : Subgroup G) [A.Normal] :
    (K ⊔ A).index * K.relIndex A = K.index := by
  have h₁ : (A ⊓ K).index = K.relIndex A * A.index := by
    rw [← relIndex_mul_index (show A ⊓ K ≤ A from inf_le_left), inf_relIndex_left]
  have h₂ : (A ⊓ K).index = A.relIndex K * K.index := by
    rw [← relIndex_mul_index (show A ⊓ K ≤ K from inf_le_right), inf_relIndex_right]
  have h₃ : A.relIndex K * (K ⊔ A).index = A.index := by
    rw [← relIndex_sup_right K A, relIndex_mul_index le_sup_right]
  apply Nat.eq_of_mul_eq_mul_left (show 0 < A.relIndex K from
    Nat.pos_of_dvd_of_pos ⟨_, h₃.symm⟩ (ipos A))
  rw [← mul_assoc, h₃, mul_comm, ← h₁, h₂]

lemma projection_bound (M L A : Subgroup G) [A.Normal]
    (hm : M ⊔ A = ⊤) (hl : L ⊔ A = ⊤) :
    ((M ⊓ L) ⊔ A).index ≤ Nat.gcd M.index L.index := by
  have fm := index_factor M A
  have fl := index_factor L A
  rw [hm, index_top, one_mul] at fm
  rw [hl, index_top, one_mul] at fl
  have hd : Nat.lcm M.index L.index ∣ (M ⊓ L).relIndex A := by
    rw [← fm, ← fl]
    exact Nat.lcm_dvd (relIndex_dvd_of_le_left A inf_le_left)
      (relIndex_dvd_of_le_left A inf_le_right)
  have pos : 0 < (M ⊓ L).relIndex A := by
    apply Nat.pos_of_dvd_of_pos _ (ipos (M ⊓ L))
    exact ⟨_, (index_factor (M ⊓ L) A).symm.trans (mul_comm _ _)⟩
  apply Nat.le_of_mul_le_mul_right _ (Nat.lcm_pos (ipos M) (ipos L))
  rw [Nat.gcd_mul_lcm]
  exact (Nat.mul_le_mul_left _ (Nat.le_of_dvd pos hd)).trans
    ((index_factor (M ⊓ L) A).le.trans index_inf_le)

lemma compatible (M L A H : Subgroup G) [A.Normal]
    (hm : M ⊔ A = ⊤) (hl : L ⊔ A = ⊤) (h : H ≤ M) (h' : H ≤ L)
    (ok : H ⊔ A = ⊤ ∨ Nat.gcd M.index L.index < (H ⊔ A).index.minFac) :
    (M ⊓ L) ⊔ A = ⊤ := by
  have hle : H ⊔ A ≤ (M ⊓ L) ⊔ A := sup_le_sup_right (le_inf h h') _
  rcases ok with e | small
  · exact top_le_iff.mp (e ▸ hle)
  by_contra bad
  have hmin := Nat.minFac_le_of_dvd (one_lt_index_of_ne_top bad) (index_dvd_of_le hle)
  exact small.not_ge (hmin.trans (projection_bound M L A hm hl))

lemma slice_size (K A : Subgroup G) [A.Normal] (hk : K ⊔ A = ⊤)
    (g : G) [Fintype A] :
    K.index * #((univ : Finset A).filter fun a : A => g * (a:G) ∈ K) = Nat.card A := by
  let S := (univ : Finset A).filter fun a : A => g * (a:G) ∈ K
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_sup_of_normal_right.mp
    (show g ∈ K ⊔ A by rw [hk]; trivial)
  let e : S ≃ ↥(A ⊓ K) := {
    toFun := fun a => ⟨y * (a.val : G), A.mul_mem hy a.val.property, by
      have h := (mem_filter.mp a.property).2
      simpa [mul_assoc] using K.mul_mem (K.inv_mem hx) h⟩
    invFun := fun z => ⟨⟨y⁻¹ * (z : G), A.mul_mem (A.inv_mem hy) z.property.1⟩,
      mem_filter.mpr ⟨mem_univ _, by simpa [mul_assoc] using K.mul_mem hx z.property.2⟩⟩
    left_inv := fun a => by ext; simp
    right_inv := fun z => by ext; simp }
  have hc : #S = Nat.card ↥(A ⊓ K) := by
    rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  have hi := index_factor K A
  rw [hk, index_top, one_mul] at hi
  change K.index * #S = _
  rw [hc, ← hi]
  apply Nat.eq_of_mul_eq_mul_left (ipos A)
  rw [← mul_assoc, mul_comm A.index, ← inf_relIndex_left, relIndex_mul_index inf_le_left,
    index_mul_card, index_mul_card]

lemma outside_bound (A M L : Subgroup G) [A.Normal] [Fintype A] (g : G)
    (hl : L ⊔ A = ⊤) (P : Prop) [Decidable P]
    (hp : P → (M ⊓ L) ⊔ A = ⊤) :
    let F := fun K : Subgroup G => (univ : Finset A).filter fun a : A => g * (a:G) ∈ K
    (M.index : ℚ) * #(F L \ F M) ≤
      ((M.index : ℚ) - (if P then 1 else 0)) / L.index * Nat.card A := by
  intro F
  have hL : (L.index : ℚ) * #(F L) = Nat.card A := by
    exact_mod_cast slice_size L A hl g
  have split : (#(F L \ F M) : ℚ) + #(F L ∩ F M) = #(F L) := by
    exact_mod_cast card_sdiff_add_card_inter (F L) (F M)
  have loss : (if P then (1 : ℚ) else 0) * Nat.card A ≤
      M.index * (L.index : ℚ) * #(F L ∩ F M) := by
    split
    · next h =>
      have he : F L ∩ F M = F (M ⊓ L) := by
        ext a
        simp only [F, mem_inter, mem_filter, mem_univ, true_and, Subgroup.mem_inf, and_comm]
      rw [one_mul, he]
      have e : (M ⊓ L).index * #(F (M ⊓ L)) = Nat.card A := slice_size _ A (hp h) g
      exact_mod_cast e.ge.trans (Nat.mul_le_mul_right _ index_inf_le)
    · rw [zero_mul]
      positivity
  have pos : (0 : ℚ) < L.index := by exact_mod_cast ipos L
  rw [div_mul_eq_mul_div, le_div_iff₀ pos, ← hL]
  rw [← hL] at loss
  nlinarith only [loss, congrArg (fun x : ℚ => (M.index : ℚ) * L.index * x) split]

lemma cost_of_cover (A : Subgroup G) [A.Normal] [Fintype A] (g : G)
    (s : Finset (Subgroup G)) (supp : ∀ L ∈ s, L ⊔ A = ⊤)
    (cover : ∀ a : A, ∃ L ∈ s, g * (a:G) ∈ L)
    (M : Subgroup G) (hm : M ∈ s) (P : Subgroup G → Prop) [DecidablePred P]
    (hp : ∀ L ∈ s, P L → (M ⊓ L) ⊔ A = ⊤) :
    (M.index : ℚ) - 1 ≤
      ∑ L ∈ s.erase M, ((M.index : ℚ) - (if P L then 1 else 0)) / L.index := by
  let F := fun K : Subgroup G => (univ : Finset A).filter fun a : A => g * (a:G) ∈ K
  let W := fun L : Subgroup G => ((M.index : ℚ) - (if P L then 1 else 0)) / L.index
  have hs : univ \ F M ⊆ (s.erase M).biUnion (fun L => F L \ F M) := by
    intro a ha
    have hn := (mem_sdiff.mp ha).2
    obtain ⟨L,hL,hg⟩ := cover a
    have hx : a ∈ F L := mem_filter.mpr ⟨mem_univ _, hg⟩
    have ne : L ≠ M := by rintro rfl; exact hn hx
    exact mem_biUnion.mpr ⟨L, mem_erase.mpr ⟨ne,hL⟩, mem_sdiff.mpr ⟨hx,hn⟩⟩
  have hcap : (#(univ \ F M) : ℚ) ≤ ∑ L ∈ s.erase M, (#(F L \ F M) : ℚ) := by
    exact_mod_cast (card_le_card hs).trans card_biUnion_le
  have hall : (#(univ \ F M) : ℚ) + #(F M) = Nat.card A := by
    have h := card_sdiff_add_card_inter univ (F M)
    rw [univ_inter, card_univ, ← Nat.card_eq_fintype_card] at h
    exact_mod_cast h
  have hM : (M.index : ℚ) * #(F M) = Nat.card A := by
    exact_mod_cast slice_size M A (supp M hm) g
  have ha : (0 : ℚ) < Nat.card A := by exact_mod_cast Nat.card_pos (α := A)
  apply le_of_mul_le_mul_right _ ha
  calc
    _ = (M.index : ℚ) * #(univ \ F M) := by
      nlinarith only [hM, congrArg (fun x : ℚ => (M.index : ℚ) * x) hall]
    _ ≤ (M.index : ℚ) * ∑ L ∈ s.erase M, (#(F L \ F M) : ℚ) :=
      mul_le_mul_of_nonneg_left hcap (by positivity)
    _ ≤ (∑ L ∈ s.erase M, W L) * Nat.card A := by
      rw [mul_sum, sum_mul]
      refine sum_le_sum fun L hl => ?_
      have h := mem_of_mem_erase hl
      exact outside_bound A M L g (supp L h) (P L) (hp L h)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
lemma divisor_certificate :
    (∑ d ∈ (Nat.divisors 95040).filter (fun d => 11 < d),
      (if 11 ∣ d then 11 else 10) * (95040 / d)) < 10 * 95040 := by
  rw [show 95040 = 64 * 27 * 5 * 11 by decide, Nat.divisors_mul, Nat.divisors_mul,
    Nat.divisors_mul]
  decide +kernel

lemma weighted_tail (s : Finset (Subgroup G))
    (inj : Set.InjOn (fun M : Subgroup G => M.index) ↑s)
    (hd : ∀ M ∈ s, 11 < M.index ∧ M.index ∣ 95040) :
    (∑ M ∈ s, ((11 : ℚ) - (if ¬ 11 ∣ M.index then 1 else 0)) / M.index) < 10 := by
  let f := fun d : ℕ => (if 11 ∣ d then 11 else 10) * (95040 / d)
  have sub : s.image Subgroup.index ⊆ (Nat.divisors 95040).filter (fun d => 11 < d) := by
    intro d h
    obtain ⟨M, hm, rfl⟩ := mem_image.mp h
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨(hd M hm).2, by decide⟩, (hd M hm).1⟩
  have h := (sum_le_sum_of_subset_of_nonneg (f := f) sub (fun _ _ _ => Nat.zero_le _)).trans_lt
    divisor_certificate
  rw [sum_image inj] at h
  apply lt_of_mul_lt_mul_right _ (by norm_num : (0 : ℚ) ≤ 95040)
  rw [sum_mul]
  have eq (M : Subgroup G) (hm : M ∈ s) :
      ((11 : ℚ) - (if ¬ 11 ∣ M.index then 1 else 0)) / M.index * 95040 =
        (f M.index : ℚ) := by
    have hp : (M.index : ℚ) ≠ 0 := by exact_mod_cast (ipos M).ne'
    simp only [f, Nat.cast_mul, Nat.cast_div (hd M hm).2 hp]
    split_ifs <;> first | contradiction | push_cast; ring
  rw [sum_congr rfl eq]
  exact_mod_cast h

-- Adapted from the normal-core argument for the trivial lower section.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-206188.R3.H2.lean#L34-L46
lemma section_constraints (A B H M : Subgroup G) [A.Normal] [B.Normal]
    (ba : B < A)
    (chief : ∀ N : Subgroup G, N.Normal → B ≤ N → N ≤ A → N = B ∨ N = A)
    (h : H ≤ M) (b : B ≤ M) (am : ¬ A ≤ M) (supp : M ⊔ A = ⊤) :
    M.index ∣ Nat.gcd (B.relIndex A) (H ⊔ B).index ∧ B.relIndex A ∣ M.index.factorial := by
  have hi := index_factor M A
  rw [supp, index_top, one_mul] at hi
  refine ⟨Nat.dvd_gcd (hi ▸ relIndex_dvd_of_le_left A b)
    (index_dvd_of_le (sup_le h b)), ?_⟩
  have bc : B ≤ M.normalCore := by simpa only [normalCore_eq_self] using normalCore_mono b
  have hc : M.normalCore ⊓ A = B := by
    rcases chief _ inferInstance (le_inf bc ba.le) inf_le_right with h' | h'
    · exact h'
    · exact (am ((h' ▸ inf_le_left : A ≤ M.normalCore).trans M.normalCore_le)).elim
  have dv := relIndex_dvd_index_of_normal M.normalCore A
  rw [← inf_relIndex_right, hc] at dv
  apply dv.trans
  rw [normalCore_eq_ker, index_ker, index_eq_card, ← Nat.card_perm]
  exact card_subgroup_dvd_card (MulAction.toPermHom G (G ⧸ M)).range

/-- The full numerical index list for order 95040 has reciprocal sum
4207/3960. Even here an index-11 slice saves enough on the coprime terms.
The conclusion works in every coset and allows any section for which
the same index restrictions hold. -/
lemma no_cover (A : Subgroup G) [A.Normal] [Fintype A] (g : G)
    (s : Finset (Subgroup G)) (supp : ∀ L ∈ s, L ⊔ A = ⊤)
    (inj : Set.InjOn (fun M : Subgroup G => M.index) ↑s)
    (hd : ∀ M ∈ s, 11 ≤ M.index ∧ M.index ∣ 95040)
    (cover : ∀ a : A, ∃ L ∈ s, g * (a:G) ∈ L) : False := by
  by_cases h : ∃ M ∈ s, M.index = 11
  · obtain ⟨M,hm,hM⟩ := h
    have tail := weighted_tail (s.erase M) (inj.mono (by exact erase_subset _ _)) (by
      intro L hl
      obtain ⟨ne, hs⟩ := mem_erase.mp hl
      have hne : L.index ≠ 11 := fun hL => ne (inj hs hm (hL.trans hM.symm))
      exact ⟨lt_of_le_of_ne (hd L hs).1 (Ne.symm hne), (hd L hs).2⟩)
    have bound := cost_of_cover A g s supp cover M hm (fun L => ¬ 11 ∣ L.index) (by
      intro L hl cop
      have hcop := ((show Nat.Prime 11 by decide).coprime_iff_not_dvd.mpr cop).gcd_eq_one
      have b := projection_bound M L A (supp M hm) (supp L hl)
      rw [hM, hcop] at b
      exact index_eq_one.mp (le_antisymm b (ipos _)))
    rw [hM] at bound
    norm_num only [Nat.cast_ofNat, show (11 : ℚ) - 1 = 10 by norm_num] at bound
    exact tail.not_ge bound
  · have tail := weighted_tail s inj (by
      intro M hm
      exact ⟨lt_of_le_of_ne (hd M hm).1 (fun e => h ⟨M,hm,e.symm⟩), (hd M hm).2⟩)
    have small : (∑ L ∈ s, (1 : ℚ) / L.index) < 1 := by
      apply lt_of_mul_lt_mul_left _ (by norm_num : (0 : ℚ) ≤ 10)
      rw [mul_one, mul_sum]
      apply lt_of_le_of_lt _ tail
      refine sum_le_sum fun L _ => ?_
      rw [← mul_div_assoc, mul_one]
      apply div_le_div_of_nonneg_right _ (by positivity)
      split <;> norm_num
    have hcap : (univ : Finset A) ⊆ s.biUnion
        (fun M => (univ : Finset A).filter fun a : A => g * (a:G) ∈ M) := by
      intro a _
      obtain ⟨L,hl,hg⟩ := cover a
      exact mem_biUnion.mpr ⟨L,hl,mem_filter.mpr ⟨mem_univ _,hg⟩⟩
    have hc := (card_le_card hcap).trans card_biUnion_le
    rw [card_univ, ← Nat.card_eq_fintype_card] at hc
    have pos : (0 : ℚ) < Nat.card A := by exact_mod_cast Nat.card_pos (α := A)
    have hlt := mul_lt_mul_of_pos_right small pos
    rw [one_mul, sum_mul] at hlt
    have he (M : Subgroup G) (hm : M ∈ s) :
        (1 : ℚ) / M.index * Nat.card A =
          (#((univ : Finset A).filter fun a : A => g * (a:G) ∈ M) : ℚ) := by
      rw [div_mul_eq_mul_div, one_mul, div_eq_iff (by exact_mod_cast (ipos M).ne'), mul_comm]
      exact_mod_cast (slice_size M A (supp M hm) g).symm
    rw [sum_congr rfl he] at hlt
    exact hlt.not_ge (by exact_mod_cast hc)

lemma cover_of_failure (H B A : Subgroup G)
    (uniq : ∀ K L : Subgroup G, H ≤ K → H ≤ L → Nat.card K = Nat.card L → K = L)
    (g : G) (hg : H ⊔ A ⊔ zpowers g = ⊤)
    (fail : ¬ ∃ a : A, H ⊔ B ⊔ zpowers (g * (a:G)) = ⊤) :
    ∃ s : Finset (Subgroup G),
      (∀ M ∈ s, IsCoatom M ∧ H ≤ M ∧ B ≤ M ∧ ¬ A ≤ M) ∧
      Set.InjOn (fun M : Subgroup G => M.index) ↑s ∧
      (∀ L ∈ s, L ⊔ A = ⊤) ∧ ∀ a : A, ∃ L ∈ s, g * (a:G) ∈ L := by
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Fintype (Subgroup G) := Fintype.ofFinite _
  let s := univ.filter (fun M : Subgroup G => IsCoatom M ∧ H ≤ M ∧ B ≤ M ∧ ¬ A ≤ M)
  have cut (M) (hm : M ∈ s) : IsCoatom M ∧ H ≤ M ∧ B ≤ M ∧ ¬ A ≤ M :=
    (mem_filter.mp hm).2
  have inj : Set.InjOn (fun M : Subgroup G => M.index) ↑s := by
    intro M hM N hN e
    apply uniq M N (cut M hM).2.1 (cut N hN).2.1
    apply Nat.eq_of_mul_eq_mul_left (ipos M)
    change M.index = N.index at e
    rw [M.index_mul_card, e, N.index_mul_card]
  have supp (M) (hm : M ∈ s) : M ⊔ A = ⊤ := by
    obtain ⟨mc,_,_,am⟩ := cut M hm
    exact mc.2 _ (lt_of_le_not_ge le_sup_left (fun h => am (le_sup_right.trans h)))
  have cover : ∀ a : A, ∃ L ∈ s, g * (a:G) ∈ L := by
    intro a
    rcases eq_top_or_exists_le_coatom (H ⊔ B ⊔ zpowers (g * (a:G))) with e | ⟨M,mc,le⟩
    · exact (fail ⟨a, e⟩).elim
    obtain ⟨hab,hx⟩ := sup_le_iff.mp le
    have ga := zpowers_le.mp hx
    obtain ⟨hh,hb⟩ := sup_le_iff.mp hab
    have na : ¬ A ≤ M := by
      intro h
      have gm : g ∈ M := by simpa using M.mul_mem ga (M.inv_mem (h a.property))
      exact mc.ne_top (top_le_iff.mp (hg ▸ sup_le (sup_le hh h) (zpowers_le.mpr gm)))
    exact ⟨M, mem_filter.mpr ⟨mem_univ _,mc,hh,hb,na⟩,ga⟩
  exact ⟨s,cut,inj,supp,cover⟩

/-- Unconditional lifting, in particular for chief factors of order 95040.
The new generator can be chosen in the specified coset. -/
lemma lift_by_relative_index (H B A : Subgroup G) [B.Normal] [A.Normal]
    (uniq : ∀ K L : Subgroup G, H ≤ K → H ≤ L → Nat.card K = Nat.card L → K = L)
    (ba : B < A)
    (chief : ∀ N : Subgroup G, N.Normal → B ≤ N → N ≤ A → N = B ∨ N = A)
    (large : ¬ B.relIndex A ∣ Nat.factorial 10)
    (arith : Nat.gcd (B.relIndex A) (H ⊔ B).index ∣ 95040)
    (g : G) (hg : H ⊔ A ⊔ zpowers g = ⊤) :
    ∃ a : A, H ⊔ B ⊔ zpowers (g * (a:G)) = ⊤ := by
  let _ : Fintype G := Fintype.ofFinite G
  by_contra fail
  obtain ⟨s,cut,inj,supp,cover⟩ := cover_of_failure H B A uniq g hg fail
  refine no_cover A g s supp inj ?_ cover
  intro M hm
  obtain ⟨_,h,b,am⟩ := cut M hm
  obtain ⟨hd,hf⟩ := section_constraints A B H M ba chief h b am (supp M hm)
  refine ⟨?_, hd.trans arith⟩
  by_contra! small
  exact large (hf.trans (Nat.factorial_dvd_factorial (by omega)))

lemma lift_95040 (H B A : Subgroup G) [B.Normal] [A.Normal]
    (uniq : ∀ K L : Subgroup G, H ≤ K → H ≤ L → Nat.card K = Nat.card L → K = L)
    (ba : B < A)
    (chief : ∀ N : Subgroup G, N.Normal → B ≤ N → N ≤ A → N = B ∨ N = A)
    (size : B.relIndex A = 95040) (g : G) (hg : H ⊔ A ⊔ zpowers g = ⊤) :
    ∃ a : A, H ⊔ B ⊔ zpowers (g * (a:G)) = ⊤ := by
  exact lift_by_relative_index H B A uniq ba chief (by rw [size]; decide)
    (by rw [size]; exact Nat.gcd_dvd_left _ _) g hg

/-- When HA is all of G, one term can be dropped altogether. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (H B A : Subgroup G),
    B.Normal → A.Normal → B < A →
    (∀ N : Subgroup G, N.Normal → B ≤ N → N ≤ A → N = B ∨ N = A) →
    ¬ (∀ x ∈ A, ∀ y ∈ A, x * y * x⁻¹ * y⁻¹ ∈ B) →
    (B.relIndex A ∣ Nat.factorial 10 ∨ ¬ Nat.gcd (B.relIndex A) (H ⊔ B).index ∣ 95040) →
    H ⊔ A = ⊤ →
    ∀ s : Finset (Subgroup G), s.Nonempty →
    (∀ M ∈ s, IsCoatom M ∧ H ≤ M ∧ B ≤ M ∧ ¬ A ≤ M) →
    Set.InjOn (fun M : Subgroup G => M.index) ↑s →
    ∃ M ∈ s, (∑ L ∈ s.erase M, (1 : ℚ) / L.index) < 1

/-- For a proper HA the discount on each other term is guaranteed when
the gcd is smaller than the least prime dividing [G:HA]. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (H B A : Subgroup G),
    B.Normal → A.Normal → B < A →
    (∀ N : Subgroup G, N.Normal → B ≤ N → N ≤ A → N = B ∨ N = A) →
    ¬ (∀ x ∈ A, ∀ y ∈ A, x * y * x⁻¹ * y⁻¹ ∈ B) →
    (B.relIndex A ∣ Nat.factorial 10 ∨ ¬ Nat.gcd (B.relIndex A) (H ⊔ B).index ∣ 95040) →
    H ⊔ A ≠ ⊤ →
    ∀ s : Finset (Subgroup G), s.Nonempty →
    (∀ M ∈ s, IsCoatom M ∧ H ≤ M ∧ B ≤ M ∧ ¬ A ≤ M) →
    Set.InjOn (fun M : Subgroup G => M.index) ↑s →
    ∃ M ∈ s, (∑ L ∈ s.erase M, ((M.index : ℚ) -
      (if Nat.gcd M.index L.index < (H ⊔ A).index.minFac then 1 else 0)) / L.index) <
        (M.index : ℚ) - 1

theorem main : H1 → H2 → OMA.R_mo_206188_R2_H2_R1.H2 := by
  intro h₁ h₂ G _ _ H B A uniq bn an ba chief nonab gen
  obtain ⟨g,hg⟩ := gen
  by_cases rest : B.relIndex A ∣ Nat.factorial 10 ∨ ¬ Nat.gcd (B.relIndex A) (H ⊔ B).index ∣ 95040
  case neg =>
    push Not at rest
    obtain ⟨a,ha⟩ := lift_by_relative_index H B A uniq ba chief rest.1 rest.2 g hg
    exact ⟨_,ha⟩
  let _ : Fintype G := Fintype.ofFinite G
  by_contra fail
  obtain ⟨s,cut,inj,supp,cover⟩ := cover_of_failure H B A uniq g hg (by
    rintro ⟨a,h⟩
    exact fail ⟨_,h⟩)
  obtain ⟨K,hK,_⟩ := cover 1
  have ne : s.Nonempty := ⟨K,hK⟩
  by_cases ha : H ⊔ A = ⊤
  · obtain ⟨M,hm,small⟩ := h₁ G H B A bn an ba chief nonab rest ha s ne cut inj
    have bound := cost_of_cover A g s supp cover M hm (fun _ => True)
      (fun L hl _ => compatible M L A H (supp M hm) (supp L hl) (cut M hm).2.1
        (cut L hl).2.1 (Or.inl ha))
    have pos : (1 : ℚ) < M.index := by
      exact_mod_cast one_lt_index_of_ne_top (cut M hm).1.ne_top
    have h := mul_lt_mul_of_pos_left small (sub_pos.mpr pos)
    rw [mul_sum, mul_one] at h
    simp only [if_true] at bound
    simp only [← mul_div_assoc, mul_one] at h
    exact h.not_ge bound
  · obtain ⟨M,hm,small⟩ := h₂ G H B A bn an ba chief nonab rest ha s ne cut inj
    exact small.not_ge (cost_of_cover A g s supp cover M hm
      (fun L => Nat.gcd M.index L.index < (H ⊔ A).index.minFac)
      (fun L hl h => compatible M L A H (supp M hm) (supp L hl) (cut M hm).2.1
        (cut L hl).2.1 (Or.inr h)))

end OMA.R_mo_206188_R2_H2_R1_H2_R2
