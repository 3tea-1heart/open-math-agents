import OMAStatements.S_constant_gc_reverse_complement_code_size

open Finset OMA.S_constant_gc_reverse_complement_code_size

namespace GCCode

-- 四进制的第 i 位给出第 i 个字母，最低位是首字母。
private def sample (j : Fin 20) : Word :=
  let n : ℕ := ![34481, 271046, 68378, 540779, 135596,
    55389, 537972, 396753, 885573, 221463,
    120258, 292617, 334887, 869532, 479856,
    238664, 321824, 604289, 675332, 954386] j
  fun i => ⟨n / 4 ^ i.val % 4, Nat.mod_lt _ (by decide)⟩

set_option maxHeartbeats 4000000 in
private theorem sample_ok :
    ∀ i : Fin 20, gcCount (sample i) = 5 ∧
      ∀ j : Fin 20, (i ≠ j → 7 ≤ hammingDist (sample i) (sample j)) ∧
        7 ≤ hammingDist (sample i) (rc (sample j)) := by
  decide +kernel

private theorem lower : ∃ S : Finset Word, IsCode S ∧ S.card = 20 := by
  have hinj : Function.Injective sample := by
    intro i j h
    by_contra hne
    have hdist := ((sample_ok i).2 j).1 hne
    rw [h, hammingDist_self] at hdist
    omega
  refine ⟨univ.image sample, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro x hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    exact (sample_ok i).1
  · intro x hx y hy hxy
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    obtain ⟨j, _, rfl⟩ := mem_image.mp hy
    exact ((sample_ok i).2 j).1 (fun h => hxy (congrArg sample h))
  · intro x hx y hy
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    obtain ⟨j, _, rfl⟩ := mem_image.mp hy
    exact ((sample_ok i).2 j).2
  · rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]

-- 对首字母相同的 25 个词，计算所有有序对（含对角线）逐列相同的总次数。
private def agree (T : Finset Word) (i : Fin 10) : ℕ :=
  ∑ x ∈ T, ∑ y ∈ T, if y i = x i then 1 else 0

private theorem agree_upper (T : Finset Word) (ht : T.card = 25)
    (hd : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → 7 ≤ hammingDist x y) :
    ∑ i, agree T i ≤ 2050 := by
  have one (x : Word) (hx : x ∈ T) (y : Word) (hy : y ∈ T) :
      (∑ i, if y i = x i then 1 else 0 : ℕ) ≤ 3 + if x = y then 7 else 0 := by
    by_cases he : x = y
    · subst y
      simp
    rw [if_neg he, sum_boole, Nat.cast_id]
    have h := hd y hy x hx (Ne.symm he)
    have hcount := card_filter_add_card_filter_not (s := univ)
      (fun i => y i = x i)
    rw [card_univ, Fintype.card_fin] at hcount
    simp only [hammingDist, ne_eq] at h
    omega
  unfold agree
  rw [sum_comm]
  calc
    _ ≤ ∑ _x ∈ T, (82 : ℕ) := by
      refine sum_le_sum fun x hx => ?_
      rw [sum_comm]
      apply (sum_le_sum (one x hx)).trans
      simp [sum_add_distrib, hx, ht]
    _ = 2050 := by simp [ht]

-- 若字母与首字母同属 GC 或同属 AT，取权重 11，否则取 13。
private def weight (c : Bool) (b : Fin 4) : ℕ :=
  if isGC b then (if c then 11 else 13) else (if c then 13 else 11)

private def cost (c : Bool) (b : Fin 4) : ℕ :=
  if isGC b = c then 30 else 42

private theorem weight_total (c : Bool) (x : Word) (hx : gcCount x = 5) :
    ∑ i, weight c (x i) = 120 := by
  have hcount := card_filter_add_card_filter_not (s := univ)
    (fun i => isGC (x i) = true)
  unfold gcCount at hx
  rw [card_univ, Fintype.card_fin, hx] at hcount
  have hn : (univ.filter fun i => ¬isGC (x i) = true).card = 5 := by omega
  unfold weight
  rw [sum_ite, sum_const, sum_const, hx, hn]
  cases c <;> decide

-- 对自然数 n 有 (2k+1)n ≤ n²+k(k+1)，这里 k 分别为 5 和 6。
private theorem linear_bound (k n : ℕ) : n * (2*k+1) ≤ n*n + k*(k+1) := by
  rcases le_or_gt n k with h | h
  · nlinarith
  · have h' : k+1 ≤ n := h
    nlinarith

private theorem column_bound (T : Finset Word) (i : Fin 10) (c : Bool) :
    ∑ x ∈ T, weight c (x i) ≤ agree T i + 144 := by
  let cnt := fun b : Fin 4 => (T.filter fun x => x i = b).card
  have hsum (f : Fin 4 → ℕ) :
      ∑ x ∈ T, f (x i) = ∑ b, cnt b * f b := by
    simpa only [cnt, sum_const, smul_eq_mul] using
      (sum_fiberwise' T (fun x => x i) f).symm
  have ha : agree T i = ∑ b, cnt b * cnt b := by
    simpa only [agree, sum_boole, Nat.cast_id, cnt] using hsum cnt
  have hc : ∑ b, cost c b = 144 := by cases c <;> decide
  rw [hsum, ha, ← hc, ← sum_add_distrib]
  refine sum_le_sum fun b _ => ?_
  unfold weight cost
  cases c <;> cases isGC b <;> first | exact linear_bound 5 (cnt b) | exact linear_bound 6 (cnt b)

private theorem agree_lower (T : Finset Word) (ht : T.card = 25)
    (hg : ∀ x ∈ T, gcCount x = 5) (a : Fin 4) (hf : ∀ x ∈ T, x 0 = a) :
    2054 ≤ ∑ i, agree T i := by
  have hcol (i : Fin 10) (_ : i ∈ univ) :
      (∑ x ∈ T, weight (isGC a) (x i)) + (if i = 0 then 494 else 0) ≤
        agree T i + 144 := by
    by_cases hi : i = 0
    · subst i
      have hw : weight (isGC a) a = 11 := by
        unfold weight
        cases isGC a <;> rfl
      have hw' : (∑ x ∈ T, weight (isGC a) (x 0)) = ∑ _x ∈ T, (11 : ℕ) :=
        sum_congr rfl fun x hx => by rw [hf x hx, hw]
      have ha : agree T 0 = ∑ _x ∈ T, ∑ _y ∈ T, (1 : ℕ) := by
        refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
        simp only [hf x hx, hf y hy, if_true]
      rw [hw', ha]
      simp [ht]
    · rw [if_neg hi, add_zero]
      exact column_bound T i (isGC a)
  have h := sum_le_sum hcol
  rw [sum_add_distrib, sum_add_distrib, sum_comm] at h
  have hw : (∑ x ∈ T, ∑ i, weight (isGC a) (x i)) = 3000 := by
    calc
      _ = ∑ _x ∈ T, (120 : ℕ) :=
        sum_congr rfl fun x hx => weight_total _ x (hg x hx)
      _ = 3000 := by simp [ht]
  rw [hw] at h
  simp only [sum_ite_eq', mem_univ, if_true, sum_const, card_univ, Fintype.card_fin,
    smul_eq_mul] at h
  omega

private theorem size_bound (U : Finset Word) (hg : ∀ x ∈ U, gcCount x = 5)
    (hd : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → 7 ≤ hammingDist x y) :
    U.card ≤ 96 := by
  have hfiber (a : Fin 4) (_ : a ∈ univ) :
      (U.filter fun x => x 0 = a).card ≤ 24 := by
    by_contra! h
    obtain ⟨T, hsub, ht⟩ := exists_subset_card_eq (show 25 ≤ _ from h)
    have sub : T ⊆ U := hsub.trans (filter_subset _ _)
    have hi := agree_upper T ht (fun x hx y hy => hd x (sub hx) y (sub hy))
    have lo := agree_lower T ht (fun x hx => hg x (sub hx)) a
      (fun x hx => (mem_filter.mp (hsub hx)).2)
    omega
  have h := sum_le_sum hfiber
  rw [sum_card_fiberwise_eq_card_filter] at h
  simpa using h

private theorem rc_gc (x : Word) : gcCount (rc x) = gcCount x := by
  have hc : ∀ b : Fin 4, isGC b.rev = isGC b := by decide
  apply card_bijective Fin.rev Fin.rev_bijective
  intro i
  simp [rc, hc]

private theorem rc_dist (x y : Word) :
    hammingDist (rc x) (rc y) = hammingDist x y := by
  apply card_bijective Fin.rev Fin.rev_bijective
  intro i
  simp [rc, Fin.rev_inj]

-- 自配对的距离条件保证原码与反向互补像不交。
private theorem upper (S : Finset Word) (h : IsCode S) : S.card ≤ 48 := by
  obtain ⟨hg, hd, hr⟩ := h
  have hinj : Function.Injective rc := by
    intro x y hxy
    have e := rc_dist x y
    rw [hxy, hammingDist_self] at e
    exact hammingDist_eq_zero.mp e.symm
  have hdis : Disjoint S (S.image rc) := by
    refine disjoint_left.mpr ?_
    intro x hx hx'
    obtain ⟨y, hy, hxy⟩ := mem_image.mp hx'
    have hbad := hr x hx y hy
    rw [hxy, hammingDist_self] at hbad
    omega
  have hbig : (S ∪ S.image rc).card ≤ 96 := by
    apply size_bound
    · intro x hx
      rcases mem_union.mp hx with hx | hx
      · exact hg _ hx
      · obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
        exact (rc_gc y).trans (hg y hy)
    · intro x hx y hy hne
      rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
      · exact hd x hx y hy hne
      · obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
        exact hr x hx z hz
      · obtain ⟨z, hz, rfl⟩ := mem_image.mp hx
        rw [hammingDist_comm]
        exact hr y hy z hz
      · obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
        obtain ⟨v, hv, rfl⟩ := mem_image.mp hy
        rw [rc_dist]
        exact hd u hu v hv (fun he => hne (congrArg rc he))
  rw [card_union_of_disjoint hdis, card_image_of_injective _ hinj] at hbig
  omega

end GCCode

theorem OMA.solution : type_of% @OMA.S_constant_gc_reverse_complement_code_size.main :=
  ⟨GCCode.lower, GCCode.upper⟩
