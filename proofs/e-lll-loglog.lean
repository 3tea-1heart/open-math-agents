import OMAStatements.S_e_lll_loglog
import Mathlib

open OMA.S_e_lll_loglog

namespace OMA.Loglog

noncomputable section

variable {n m : ℕ} (I : VarLLL n m)

private abbrev Assignment := (j : Fin m) → Fin (I.dom j)

-- 声明允许 R 依赖整个实例。把变量名与取值的有限表编码为这个长度。
private def lookup (table : List (ℕ × ℕ)) (name : ℕ) : ℕ := by
  classical
  exact if h : ∃ z, (name, z) ∈ table then h.choose else 0

private def readValue (r name : ℕ) : ℕ :=
  lookup ((Encodable.decode r).getD []) name

private theorem encode_assignment (v : Assignment I) :
    ∃ r : ℕ, ∀ j, readValue r (I.vname j) = (v j).val := by
  let table := List.ofFn fun j : Fin m => (I.vname j, (v j).val)
  refine ⟨Encodable.encode table, fun j => ?_⟩
  have h : ∃ z, (I.vname j, z) ∈ table :=
    ⟨(v j).val, List.mem_ofFn.mpr ⟨j, rfl⟩⟩
  rw [readValue, Encodable.encodek, Option.getD_some, lookup, dif_pos h]
  obtain ⟨k, hk⟩ := List.mem_ofFn.mp h.choose_spec
  have he : I.vname k = I.vname j := congrArg Prod.fst hk
  have hz : (v k).val = h.choose := congrArg Prod.snd hk
  exact hz.symm.trans (congrArg (fun a => (v a).val) (I.vname_inj he))

private def output (view : LocalView) : List ℕ :=
  match view.info view.center with
  | some a => a.scopeNames.map (readValue a.randBits.length)
  | none => []

private theorem center_info (G : SimpleGraph (Fin n)) (id : Fin n → ℕ)
    (hid : Function.Injective id) (init : Fin n → LocalInfo) (T : ℕ) (i : Fin n) :
    (ballView G id init T i).info (ballView G id init T i).center = some (init i) := by
  simp only [ballView]
  split
  next h => rw [hid h.choose_spec.1]
  next h => exact (h ⟨i, rfl, by simp⟩).elim

private theorem output_correct (id : Fin n → ℕ) (hid : Function.Injective id)
    (d T : ℕ) (v : Assignment I) (r : ℕ)
    (hr : ∀ j, readValue r (I.vname j) = (v j).val)
    (ρ : Fin n → Fin r → Bool) (i : Fin n) :
    output (ballView (depGraph I) id
      (initInfo I id d (fun j => List.ofFn (ρ j))) T i) =
      (I.vars i).map (fun j => (v j).val) := by
  unfold output
  rw [center_info _ _ hid]
  simp only [initInfo, List.length_ofFn, List.map_map]
  exact List.map_congr_left fun j _ => hr j

private theorem count_all {r : ℕ} (good : (Fin n → Fin r → Bool) → Prop)
    [DecidablePred good] (h : ∀ ρ, good ρ) :
    (1 - 1 / (n : ℝ)) * (2 : ℝ) ^ (n * r) ≤
      ((Finset.univ.filter good).card : ℝ) := by
  rw [Finset.filter_true_of_mem (fun x _ => h x), Finset.card_univ]
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, ← pow_mul,
    Nat.mul_comm r n, Nat.cast_pow, Nat.cast_ofNat]
  exact mul_le_of_le_one_left (by positivity) (sub_le_self _ (by positivity))

private def weight (v : Assignment I) : ℝ := ∏ j, I.law j (v j)

private theorem weight_nonneg (v : Assignment I) : 0 ≤ weight I v :=
  Finset.prod_nonneg fun j _ => I.law_nonneg j (v j)

private theorem sum_weight : ∑ v, weight I v = 1 := by
  unfold weight
  rw [← Fintype.prod_sum I.law]
  simp [I.law_sum]

open scoped Classical

private def safe (s : Finset (Fin n)) (v : Assignment I) : Prop :=
  ∀ i ∈ s, badFor I i v = false

private def kept (s : Finset (Fin n)) (v : Assignment I) : ℝ :=
  if safe I s v then weight I v else 0

private def mass (s : Finset (Fin n)) : ℝ := ∑ v, kept I s v

private def loss (s : Finset (Fin n)) (i : Fin n) : ℝ :=
  ∑ v, if badFor I i v then kept I s v else 0

private theorem kept_nonneg (s : Finset (Fin n)) (v : Assignment I) :
    0 ≤ kept I s v := by
  unfold kept
  split
  · exact weight_nonneg I v
  · exact le_rfl

private theorem mass_nonneg (s : Finset (Fin n)) : 0 ≤ mass I s :=
  Finset.sum_nonneg fun v _ => kept_nonneg I s v

private theorem loss_nonneg (s : Finset (Fin n)) (i : Fin n) : 0 ≤ loss I s i := by
  apply Finset.sum_nonneg
  intro v _
  split
  · exact kept_nonneg I s v
  · exact le_rfl

private theorem loss_anti {s t : Finset (Fin n)} (hst : s ⊆ t) (i : Fin n) :
    loss I t i ≤ loss I s i := by
  apply Finset.sum_le_sum
  intro v _
  split
  · by_cases ht : safe I t v
    · have hs : safe I s v := fun j hj => ht j (hst hj)
      simp [kept, ht, hs]
    · rw [show kept I t v = 0 by simp [kept, ht]]
      exact kept_nonneg I s v
  · exact le_rfl

-- 交换两个独立样本在事件 i 的作用域以外的坐标，保持联合权重不变。
private def mix (i : Fin n) (v w : Assignment I) : Assignment I :=
  fun j => if j ∈ I.vars i then v j else w j

private theorem mix_twice (i : Fin n) (v w : Assignment I) :
    mix I i (mix I i v w) (mix I i w v) = v := by
  funext j
  by_cases hj : j ∈ I.vars i <;> simp [mix, hj]

private def exchange (i : Fin n) :
    (Assignment I × Assignment I) ≃ (Assignment I × Assignment I) where
  toFun p := (mix I i p.1 p.2, mix I i p.2 p.1)
  invFun p := (mix I i p.1 p.2, mix I i p.2 p.1)
  left_inv _ := Prod.ext (mix_twice I i _ _) (mix_twice I i _ _)
  right_inv _ := Prod.ext (mix_twice I i _ _) (mix_twice I i _ _)

private theorem mix_weight (i : Fin n) (v w : Assignment I) :
    weight I v * weight I w = weight I (mix I i v w) * weight I (mix I i w v) := by
  unfold weight
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases hj : j ∈ I.vars i <;> simp [mix, hj, mul_comm]

private theorem bad_mix (i : Fin n) (v w : Assignment I) :
    badFor I i (mix I i v w) = badFor I i v := by
  unfold badFor
  apply congrArg (I.bad i)
  exact List.map_congr_left fun j hj => by simp [mix, hj]

private theorem safe_mix (s : Finset (Fin n)) (i : Fin n)
    (h : ∀ k ∈ s, ∀ j ∈ I.vars k, j ∉ I.vars i) (v w : Assignment I) :
    safe I s (mix I i v w) ↔ safe I s w := by
  have he (k : Fin n) (hk : k ∈ s) :
      badFor I k (mix I i v w) = badFor I k w := by
    unfold badFor
    apply congrArg (I.bad k)
    exact List.map_congr_left fun j hj => by simp [mix, h k hk j hj]
  exact ⟨fun hs k hk => (he k hk).symm.trans (hs k hk),
         fun hs k hk => (he k hk).trans (hs k hk)⟩

private theorem independent_loss (s : Finset (Fin n)) (i : Fin n)
    (h : ∀ k ∈ s, ∀ j ∈ I.vars k, j ∉ I.vars i) :
    badProb I i * mass I s = loss I s i := by
  calc
    _ = loss I s i * ∑ w, weight I w := by
      change (∑ v, if badFor I i v then weight I v else 0) * (∑ w, kept I s w) =
        (∑ v, if badFor I i v then kept I s v else 0) * ∑ w, weight I w
      rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Fintype.sum_prod_type',
        ← Fintype.sum_prod_type']
      apply Fintype.sum_equiv (exchange I i)
      rintro ⟨v, w⟩
      change (if badFor I i v then weight I v else 0) * kept I s w =
        (if badFor I i (mix I i v w) then kept I s (mix I i v w) else 0) *
          weight I (mix I i w v)
      rw [bad_mix]
      simp only [kept, safe_mix I s i h]
      by_cases hb : badFor I i v = true <;> by_cases hs : safe I s w <;>
        simp [hb, hs, mix_weight I i v w]
    _ = _ := by rw [sum_weight, mul_one]

private theorem mass_split (s : Finset (Fin n)) (i : Fin n) :
    mass I s = mass I (insert i s) + loss I s i := by
  unfold mass loss
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  have he : safe I (insert i s) v ↔ badFor I i v = false ∧ safe I s v := by
    simp [safe]
  cases hb : badFor I i v <;> simp [kept, he, hb]

private theorem union_bound (s t : Finset (Fin n)) :
    mass I s ≤ mass I (s ∪ t) + ∑ j ∈ t, loss I s j := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    have hu : s ∪ insert i t = insert i (s ∪ t) := by
      ext j
      simp only [Finset.mem_union, Finset.mem_insert]
      tauto
    rw [hu, Finset.sum_insert hi]
    have hl := loss_anti I (show s ⊆ s ∪ t from Finset.subset_union_left) i
    linarith only [ih, hl, mass_split I (s ∪ t) i]

-- 归纳步中，相邻事件至多删去非邻居约束所保留的概率质量的一半。
private theorem half_mass {d : ℕ} (hd : 2 ≤ d) (s t : Finset (Fin n)) (ht : t.card ≤ d)
    (h : ∀ j ∈ t, 2 * (d : ℝ) * loss I s j ≤ mass I s) :
    mass I s ≤ 2 * mass I (s ∪ t) := by
  have hsum : 2 * (d : ℝ) * (∑ j ∈ t, loss I s j) ≤ (d : ℝ) * mass I s := by
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ _j ∈ t, mass I s := Finset.sum_le_sum h
      _ = (t.card : ℝ) * mass I s := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast ht) (mass_nonneg I s)
  have hd' : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have htwo : 2 * (∑ j ∈ t, loss I s j) ≤ mass I s := by
    apply (mul_le_mul_iff_right₀ hd').mp
    linarith only [hsum]
  linarith only [union_bound I s t, htwo]

-- 对所有条件事件集强归纳。直接比较未归一化的概率，以免除以零。
private theorem loss_bound {d : ℕ} (hd : 2 ≤ d) (hdeg : HasMaxDegLE I d)
    (hp : ∀ i, badProb I i * (d : ℝ) ^ 2 < (1 : ℝ) / 2)
    (s : Finset (Fin n)) :
    ∀ i ∉ s, 2 * (d : ℝ) * loss I s i ≤ mass I s := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro i hi
    let near := s.filter (fun j => (depGraph I).Adj i j)
    let far := s.filter (fun j => ¬(depGraph I).Adj i j)
    have hf : far ⊆ s := Finset.filter_subset _ _
    have hnear : near.card ≤ d := by
      apply le_trans _ (hdeg i)
      apply Finset.card_le_card
      intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
    have hdisj : ∀ k ∈ far, ∀ j ∈ I.vars k, j ∉ I.vars i := by
      intro k hk j hj hji
      obtain ⟨hks, hn⟩ := Finset.mem_filter.mp hk
      exact hn ⟨fun he => hi (he.symm ▸ hks), j, hji, hj⟩
    have hu : far ∪ near = s := by
      ext j
      simp only [far, near, Finset.mem_union, Finset.mem_filter]
      tauto
    have hhalf : mass I far ≤ 2 * mass I s := by
      rw [← hu]
      apply half_mass I hd far near hnear
      intro j hj
      obtain ⟨hjs, hja⟩ := Finset.mem_filter.mp hj
      have hjf : j ∉ far := fun h => (Finset.mem_filter.mp h).2 hja
      exact ih far ((Finset.ssubset_iff_of_subset hf).mpr ⟨j, hjs, hjf⟩) j hjf
    have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have hsmall : 4 * (d : ℝ) * badProb I i ≤ 1 := by
      apply (mul_le_mul_iff_left₀ (show 0 < (d : ℝ) by linarith)).mp
      linarith only [hp i, hd']
    calc
      _ ≤ 2 * (d : ℝ) * loss I far i :=
        mul_le_mul_of_nonneg_left (loss_anti I hf i) (by positivity)
      _ = (4 * (d : ℝ) * badProb I i) * mass I far / 2 := by
        rw [← independent_loss I far i hdisj]
        ring
      _ ≤ mass I s := by
        linarith only [hhalf, mul_le_mul_of_nonneg_right hsmall (mass_nonneg I far)]

private theorem mass_pos {d : ℕ} (hd : 2 ≤ d) (hdeg : HasMaxDegLE I d)
    (hp : ∀ i, badProb I i * (d : ℝ) ^ 2 < (1 : ℝ) / 2)
    (s : Finset (Fin n)) : 0 < mass I s := by
  induction s using Finset.induction_on with
  | empty =>
    have he : mass I ∅ = 1 := by
      simpa [mass, kept, safe] using sum_weight I
    exact he.symm ▸ zero_lt_one
  | @insert i s hi ih =>
    have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have hl := loss_bound I hd hdeg hp s i hi
    have hmul := mul_le_mul_of_nonneg_right hd' (loss_nonneg I s i)
    linarith only [ih, hl, hmul, mass_split I s i]

private theorem satisfying_assignment {d : ℕ} (hd : 2 ≤ d) (hdeg : HasMaxDegLE I d)
    (hp : ∀ i, badProb I i * (d : ℝ) ^ 2 < (1 : ℝ) / 2) :
    ∃ v : Assignment I, ∀ i, badFor I i v = false := by
  have h := mass_pos I hd hdeg hp Finset.univ
  by_contra hn
  have hz : mass I Finset.univ = 0 := by
    apply Finset.sum_eq_zero
    intro v _
    have hv : ¬safe I Finset.univ v := fun hs => hn ⟨v, fun i => hs i (Finset.mem_univ _)⟩
    exact if_neg hv
  exact h.ne' hz

end

end OMA.Loglog

open OMA.Loglog

theorem OMA.solution : type_of% @OMA.S_e_lll_loglog.main := by
  refine ⟨2, le_rfl, fun d hd => ⟨1, output, le_rfl, ?_⟩⟩
  intro n m I id _hn hid _hb hdeg hp
  obtain ⟨v, hv⟩ := satisfying_assignment I hd hdeg hp
  obtain ⟨r, hr⟩ := encode_assignment I v
  refine ⟨r, ?_⟩
  intro T good
  refine @count_all n r good (Classical.decPred good) ?_
  intro ρ
  exact ⟨v, fun i => ⟨hv i, output_correct I id hid d T v r hr ρ i⟩⟩
